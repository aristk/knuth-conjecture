import KnuthConjecture.Network.SevenTable
import KnuthConjecture.Network.SmallSupport
import KnuthConjecture.Network.SixReduction
import KnuthConjecture.Network.ReadProducts

set_option autoImplicit false

/-! # Equality in rank five with seven signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {σ : State145}

/-- The two triangles and the singleton on five independent reads.
    The signs of the two products cancel the bias. -/
def SevenShape (σ : State145) (B : List Nat) : Prop :=
  ∃ u v i j k l t, σ.Re.Perm (u :: v :: B) ∧ B.Perm [i,j,k,l,t] ∧
    Relates σ [u,i,j] ∧ Relates σ [v,k,l] ∧
    (bias σ + signZ (parityOver [u,i,j] (signBit σ σ.x0)) +
      signZ (parityOver [v,k,l] (signBit σ σ.x0))) % 3 = 0

namespace Seven

variable {B A C : List Nat} {u v : Nat}

private theorem remaining (hi : Inst37 σ)
    (hn : B.Nodup) (hs : ∀ i ∈ B, i ∈ σ.Re) (hl : σ.Re.length = B.length + 2) :
    ∃ u v, σ.Re.Perm (u :: v :: B) := by
  have pick (L : List Nat) (h : L.length < σ.Re.length) : ∃ i ∈ σ.Re, i ∉ L := by
    apply Classical.byContradiction
    intro ht
    have := nodup_length_le145 _ L hi.normal.Renodup
      (fun i he => Classical.byContradiction fun e => ht ⟨i, he, e⟩)
    omega
  obtain ⟨v, hv, hv'⟩ := pick B (by omega)
  obtain ⟨u, hu, hu'⟩ := pick (v :: B) (by rw [List.length_cons];omega)
  refine ⟨u, v, (perm_of_nodup_subset145 _ _ (List.nodup_cons.mpr
    ⟨hu', List.nodup_cons.mpr ⟨hv', hn⟩⟩) ?_ (by simp [hl])).symm⟩
  intro i he
  simp only [List.mem_cons] at he
  rcases he with rfl | rfl | he
  · exact hu
  · exact hv
  exact hs i he

private theorem filtered (hn : B.Nodup) (ha : A.Nodup) (hs : ∀ i ∈ A, i ∈ B) :
    A.Perm (B.filter (fun i => decide (i ∈ A))) :=
  perm_of_nodup_subset145 _ _ ha
    (fun i hi => List.mem_filter.mpr ⟨hs i hi, decide_eq_true hi⟩)
    (nodup_length_le145 _ _ (hn.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2))

private theorem arrange (hn : B.Nodup) (ha : Relates σ (u :: A)) (hc : Relates σ (v :: C))
    (sa : ∀ i ∈ A, i ∈ B) (sc : ∀ i ∈ C, i ∈ B) :
    ∃ (T : List Nat) (k d r : Nat), B.Perm T ∧ A.length = k + d ∧ C.length = k + r ∧
      k + d + r ≤ B.length ∧ Relates σ (u :: T.take (k+d)) ∧
      Relates σ (v :: (T.take k ++ (T.drop (k+d)).take r)) := by
  let p := fun i => decide (i ∈ A)
  let c := fun i => decide (i ∈ C)
  let S := B.filter p
  let J := B.filter (fun i => !p i)
  let P := S.filter c
  let D := S.filter (fun i => !c i)
  let R := J.filter c
  let F := J.filter (fun i => !c i)
  have he : (S ++ J).Perm B := List.filter_append_perm p B
  have hd : (P ++ D).Perm S := List.filter_append_perm c S
  have ht := (hd.append (List.filter_append_perm c J)).trans he
  have a : A.Perm (P ++ D) := (filtered hn (List.nodup_cons.mp ha.nd).2 sa).trans hd.symm
  have b : C.Perm (P ++ R) := by
    have bh := (filtered hn (List.nodup_cons.mp hc.nd).2 sc).trans (he.filter c).symm
    rw [List.filter_append] at bh
    exact bh
  have el : ((P ++ D) ++ (R ++ F)).length = B.length := ht.length_eq
  refine ⟨_, P.length, D.length, R.length, ht.symm, by simpa using a.length_eq,
    by simpa using b.length_eq, by simp only [List.length_append] at el; omega, ?_⟩
  change Relates σ (u :: ((P ++ D) ++ (R ++ F)).take (P.length + D.length)) ∧
    Relates σ (v :: (((P ++ D) ++ (R ++ F)).take P.length ++
      (((P ++ D) ++ (R ++ F)).drop (P.length + D.length)).take R.length))
  rw [← List.length_append, List.take_left, List.drop_left, List.take_left, List.append_assoc,
    List.take_left]
  exact ⟨ha.perm (a.cons _), hc.perm (b.cons _)⟩

private theorem table_few {L T : List Nat} {b c : Bool} {f : Nat → Nat}
    (hc : Oriented σ b c) (hi : Inst11 σ) (hp : L.Perm (σ.Re.map f))
    (hr : ∀ i, i < 2048 → ∃ x, σ.Dom x ∧ ∀ j ∈ σ.Re, oriented σ b x j = (f j).testBit i)
    (ht : T.map f = five) (hs : ∀ j ∈ T, j ∈ σ.Re)
    (hinj : ∀ x, σ.Dom x → ∀ y, σ.Dom y →
      (∀ j ∈ T, oriented σ b x j = oriented σ b y j) → x = y)
    (hlen : (accepting L c).length ≤ 10) : Few σ 10 := by
  have ex (i) : ∃ x, σ.Dom x ∧ (i < 2048 → ∀ j ∈ σ.Re, oriented σ b x j = (f j).testBit i) := by
    by_cases h : i < 2048
    · obtain ⟨x, hx, he⟩ := hr i h
      exact ⟨x, hx, fun _ => he⟩
    exact ⟨_, base σ, fun e => (h e).elim⟩
  let row i := Classical.choose (ex i)
  refine ⟨(accepting L c).map row, by rwa [List.length_map], fun x hx hv => ?_⟩
  obtain ⟨i, hi', he⟩ := rows (T.map (oriented σ b x)) (by
    rw [List.length_map, ← List.length_map f (as := T), ht]; rfl)
  have hi'' : i < 2048 := by have := List.mem_range.mp hi'; omega
  rw [← ht, List.map_map, List.map_inj_left] at he
  obtain ⟨hd, hv'⟩ := Classical.choose_spec (ex i)
  have hr' (j) (hj : j ∈ σ.Re) : oriented σ b (row i) j = (f j).testBit i := hv' hi'' j hj
  have eq : row i = x := hinj _ hd _ hx (fun j hj => (hr' j (hs j hj)).trans (he j hj))
  refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi', ?_⟩, eq⟩
  rw [← eq, hc.target hi] at hv
  rw [indicator_bit _ _ _ hi'', total, sum_map_perm_int145 _ hp, List.map_map]
  rw [List.map_congr_left (show ∀ j ∈ σ.Re, signZ (oriented σ b (row i) j) =
    signZ ((f j).testBit i) from fun j hj => congrArg signZ (hr' j hj))] at hv
  exact hv

private theorem five_names (T : List Nat) (hl : T.length = 5) : ∃ i j k l t, T = [i,j,k,l,t] := by
  match T with
  | [i,j,k,l,t] => exact ⟨_, _, _, _, _, rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at hl

theorem product_phase (σ : State145) (i j k : Nat) (b : Bool) :
    parityOver [i,j,k] (oriented σ b σ.x0) =
      xor b (parityOver [i,j,k] (signBit σ σ.x0)) := by
  simp only [parityOver, List.foldr_cons, List.foldr_nil, oriented, Bool.xor_false]
  generalize signBit σ σ.x0 i = s, signBit σ σ.x0 j = t, signBit σ σ.x0 k = u
  revert b s t u
  decide

private theorem balance {p q b c : Bool} (hc : Oriented σ b c)
    (h : if c then xor b p = false ∧ xor b q = false else xor b p ≠ xor b q) :
    (bias σ + signZ p + signZ q) % 3 = 0 := by
  cases b <;> cases c <;> cases p <;> cases q <;> simp [Oriented, signZ] at h hc ⊢ <;> omega

/-- Two characters outside a basis, sorted by intersection of their supports. -/
theorem products {n : Net} {a : Nat → Nat} (hi : Inst37 σ)
    (hm : σ.Re.length = σ.Fp.length + 2) (ha : Reads σ n a) (hs : Spans σ n a)
    (hn : (n.X.map a).Nodup) (len : (n.X.map a).length = σ.Fp.length)
    (X : List Nat) (lx : X.length = σ.Fp.length) (b : Bool) :
    ∃ (T : List Nat) (u v k d r : Nat) (p q : Bool) (f : Nat → Nat),
      σ.Re.Perm (u :: v :: n.X.map a) ∧ (n.X.map a).Perm T ∧
      2 ≤ k+d ∧ 2 ≤ k+r ∧ k+d+r ≤ (n.X.map a).length ∧
      Relates σ (u :: T.take (k+d)) ∧ Relates σ (v :: (T.take k ++ (T.drop (k+d)).take r)) ∧
      p = parityOver (u :: T.take (k+d)) (oriented σ b σ.x0) ∧
      q = parityOver (v :: (T.take k ++ (T.drop (k+d)).take r)) (oriented σ b σ.x0) ∧
      T.map f = X ∧
      (u :: v :: T).map f = neg p (codeXor (X.take (k+d))) ::
        neg q (codeXor (X.take k ++ (X.drop (k+d)).take r)) :: X ∧
      ∀ i, i < 2048 → ∃ x, σ.Dom x ∧ ∀ j ∈ σ.Re, oriented σ b x j = (f j).testBit i := by
  let B := n.X.map a
  have sub (j) (hj : j ∈ B) : j ∈ σ.Re := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  have free : FreeOn σ B := freeOn_of_ann
    (by simpa only [B, List.map_map, Function.comp_def, Spans] using hs) len
  have hz (z) (h : Shift σ z) (hf : ∀ i ∈ B, z i = false) : z = fun _ => false :=
    ha.invisible_iff.mp ((ha.separates_iff (inst11_of_inst37 hi)).mpr hs) z
      ⟨h, fun q hq => hf _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
  obtain ⟨u, v, hp⟩ := remaining hi hn sub (by rw [len,hm])
  obtain ⟨hu, hrest⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hi.normal.Renodup)
  obtain ⟨A, hA, sa⟩ := free.expansion hn sub hz (hp.mem_iff.mpr List.mem_cons_self)
    (fun h => hu (List.mem_cons_of_mem _ h))
  obtain ⟨C, hC, sc⟩ := free.expansion hn sub hz
    (hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)) (List.nodup_cons.mp hrest).1
  have la := hA.three_le hi (by simp)
  have lc := hC.three_le hi (by simp)
  rw [List.length_cons] at la lc
  obtain ⟨T, k, d, r, hT, lA, lC, l, hu', hv'⟩ := arrange hn hA hC sa sc
  let p := parityOver (u :: T.take (k+d)) (oriented σ b σ.x0)
  let q := parityOver (v :: (T.take k ++ (T.drop (k+d)).take r)) (oriented σ b σ.x0)
  let U := neg p (codeXor (X.take (k+d)))
  let V := neg q (codeXor (X.take k ++ (X.drop (k+d)).take r))
  have perm := hp.trans ((hT.cons _).cons _)
  obtain ⟨f, he⟩ := Restriction.index_list (perm.nodup_iff.mp hi.normal.Renodup)
    (V := U :: V :: X) (by simp [← perm.length_eq,hm,lx])
  simp only [List.map_cons, List.cons.injEq] at he
  obtain ⟨fu, fv, ft⟩ := he
  have hr (i) (hi' : i < 2048) : ∃ x, σ.Dom x ∧ ∀ j ∈ σ.Re,
      oriented σ b x j = (f j).testBit i := by
    obtain ⟨x, hx, ex⟩ := free.oriented b (fun j => (f j).testBit i)
    have eq (j) (hj : j ∈ T) := ex j (hT.mem_iff.mpr hj)
    refine ⟨x, hx, fun j hj => ?_⟩
    simp only [perm.mem_iff, List.mem_cons] at hj
    rcases hj with rfl | rfl | hj
    · rw [hu'.value b hx, fu, neg_bit _ _ _ hi', ← ft,
        ← List.map_take, codeXor_bit]
      exact congrArg (xor p) (par_congr (fun t ht => eq t (List.mem_of_mem_take ht)))
    · rw [hv'.value b hx, fv, neg_bit _ _ _ hi', ← ft,
        ← List.map_take, ← List.map_drop, ← List.map_take, ← List.map_append, codeXor_bit]
      apply congrArg (xor q)
      apply par_congr
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact eq t (List.mem_of_mem_take h)
      exact eq t (List.mem_of_mem_drop (List.mem_of_mem_take h))
    exact eq j hj
  exact ⟨T,u,v,k,d,r,p,q,f,hp,hT,by omega,by omega,l,hu',hv',rfl,rfl,ft,
    by rw [List.map_cons,List.map_cons,fu,fv,ft],hr⟩

theorem classify {n : Net} {a : Nat → Nat} (hi : Inst37 σ) (hm : σ.Re.length = 7)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (ha : Reads σ n a) (hs : Spans σ n a) (hl : n.X.length = 5)
    (hd : σ.Fp.length = 5) (hv : n.price ≤ 10) :
    SevenShape σ (n.X.map a) ∧ ¬TriangleFree σ ∧ Few σ 10 := by
  let B := n.X.map a
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11, hi.noAux, hd, hm]; decide)
  have hn := ha.nd ho nc
  have sub (j) (hj : j ∈ B) : j ∈ σ.Re := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  have len : B.length = 5 := by simp [B, hl]
  obtain ⟨b, c, hc⟩ := orientation σ
  let X := [0,1,2,3,4].map column
  obtain ⟨T,u,v,k,d,r,p,q,f,hp,hT,la,lc,l,hu',hv',ep,eq',ft,fe,hr⟩ :=
    products hi (by omega) ha hs hn (len.trans hd.symm) X (by rw [hd];rfl) b
  have hw : (signs k d r p q).Perm (σ.Re.map f) :=
    by have hp' := ((hp.trans ((hT.cons _).cons _)).map f).symm;rw [fe] at hp';exact hp'
  obtain ⟨e, he⟩ := hc.table (inst11_of_inst37 hi) f hw hr
  have := ho.run.surplus hb
  obtain ⟨g, G, w, o, h, hlen, hw'⟩ := ho.active hb nc (by omega) (by omega)
  have disp : Displays e w n.X (f ∘ a) := by
    intro i hi'
    rw [hw' _ hi']
    exact (he _ (real_of_mem hi (ha _ hi').1)).same (ha _ hi').2
  have xp : X.Perm (n.X.map (f ∘ a)) := by
    rw [← List.map_map, ← ft]
    exact (hT.map f).symm
  have ok := adequate e 5 h disp (by unfold Net.price at hv; omega) xp
  obtain ⟨hk, hd', hr', hphase⟩ := checked k d r p q c (by omega) (by omega)
    (by rw [List.length_map, hl] at l; exact l) ok
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, j, k', l', t, eq⟩ := five_names T (hT.length_eq.symm.trans len)
    refine ⟨u, v, i, j, k', l', t, hp, eq ▸ hT, ?_, ?_, ?_⟩
    · rw [eq, hk, hd'] at hu'
      exact hu'
    · rw [eq, hk, hd', hr'] at hv'
      exact hv'
    apply balance hc
    rw [ep,eq'] at hphase
    rw [eq, hk, hd', hr'] at hphase
    rw [← product_phase, ← product_phase]
    exact hphase
  · intro ht
    have := hu'.four_le hi ht (by simp)
    rw [List.length_cons,List.length_take] at this
    omega
  apply table_few hc (inst11_of_inst37 hi) hw hr ft (fun j hj => sub j (hT.mem_iff.mpr hj))
  · intro x hx y hy he
    apply (ha.separates_iff (inst11_of_inst37 hi)).mpr hs x hx y hy
    intro i hi'
    apply (ha i hi').2.agree hx hy
    have h := he _ (hT.mem_iff.mp (List.mem_map.mpr ⟨i, hi', rfl⟩))
    simpa [oriented, signBit, xorDir, coord] using h
  change (accepting (signs k d r p q) c).length ≤ 10
  rw [hk, hd', hr']
  exact few _ _ _ hphase

end Seven

theorem seven_equality (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 7)
    {t : Net} (h : Fit σ t) (bad : t.price ≤ 10) : ¬TriangleFree σ ∧ Few σ 10 := by
  have pe : phi11 σ = 16 := by rw [phi11, hi.noAux, hd, hm]; rfl
  obtain ⟨n, ho, hb, hv⟩ := h.best (nonconstant hi (by omega))
  obtain ⟨a, ha⟩ := ho.src.reads
  have := (ho.toOpt.fit h.inst).two_inputs hi (by omega)
  have hs := ha.span ho.run hi (by omega) (.inl (by omega))
  have := hs.length
  have := ho.run.surplus hb
  exact (Seven.classify hi hm ho.toOpt hb ha hs (by omega) hd (by omega)).2

theorem seven_signs (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 7) :
    Sharp σ := by
  intro _ ht _ t h
  have pe : phi11 σ = 16 := by rw [phi11, hi.noAux, hd, hm]; rfl
  exact Int.le_of_not_gt (fun hn => (seven_equality hi hd hm h (by omega)).1 ht)

#print axioms seven_signs

end KnuthNet
