import KnuthConjecture.Network.SevenTable
import KnuthConjecture.Network.SixReduction
import KnuthConjecture.Network.ReadProducts

set_option autoImplicit false

/-! # The triangle-free rank-five case with seven signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {σ : State145}

namespace Seven

variable {B A C : List Nat} {u v : Nat}

private theorem remaining (hi : Inst37 σ) (hm : σ.Re.length = 7)
    (hn : B.Nodup) (hs : ∀ i ∈ B, i ∈ σ.Re) (hl : B.length = 5) :
    ∃ u v, σ.Re.Perm (u :: v :: B) := by
  have pick (L : List Nat) (h : L.length < 7) : ∃ i ∈ σ.Re, i ∉ L := by
    apply Classical.byContradiction
    intro ht
    have := nodup_length_le145 _ L hi.normal.Renodup
      (fun i he => Classical.byContradiction fun e => ht ⟨i, he, e⟩)
    omega
  obtain ⟨v, hv, hv'⟩ := pick B (by omega)
  obtain ⟨u, hu, hu'⟩ := pick (v :: B) (by simp [hl])
  refine ⟨u, v, (perm_of_nodup_subset145 _ _ (List.nodup_cons.mpr
    ⟨hu', List.nodup_cons.mpr ⟨hv', hn⟩⟩) ?_ (by simp [hm, hl])).symm⟩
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

theorem excluded {n : Net} {a : Nat → Nat} (hi : Inst37 σ) (hm : σ.Re.length = 7)
    (ht : TriangleFree σ) (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (ha : Reads σ n a) (hs : Spans σ n a) (hl : n.X.length = 5)
    (hd : σ.Fp.length = 5) (hv : n.price ≤ 10) : False := by
  let B := n.X.map a
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11, hi.noAux, hd, hm]; decide)
  have hn := ha.nd ho nc
  have sub (j) (hj : j ∈ B) : j ∈ σ.Re := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  have len : B.length = 5 := by simp [B, hl]
  have free : FreeOn σ B := freeOn_of_ann
    (by simpa only [B, List.map_map, Function.comp_def, Spans] using hs) (len.trans hd.symm)
  have hz (z) (h : Shift σ z) (hf : ∀ i ∈ B, z i = false) : z = fun _ => false :=
    ha.invisible_iff.mp ((ha.separates_iff (inst11_of_inst37 hi)).mpr hs) z
      ⟨h, fun q hq => hf _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
  obtain ⟨u, v, hp⟩ := remaining hi hm hn sub len
  obtain ⟨hu, hrest⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hi.normal.Renodup)
  obtain ⟨A, hA, sa⟩ := free.expansion hn sub hz (hp.mem_iff.mpr List.mem_cons_self)
    (fun h => hu (List.mem_cons_of_mem _ h))
  obtain ⟨C, hC, sc⟩ := free.expansion hn sub hz
    (hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)) (List.nodup_cons.mp hrest).1
  have la := hA.four_le hi ht (by simp)
  have lc := hC.four_le hi ht (by simp)
  rw [List.length_cons] at la lc
  obtain ⟨T, k, d, r, hT, lA, lC, l, hu', hv'⟩ := arrange hn hA hC sa sc
  obtain ⟨b, c, hc⟩ := orientation σ
  let X := [0,1,2,3,4].map column
  let p := parityOver (u :: T.take (k+d)) (oriented σ b σ.x0)
  let q := parityOver (v :: (T.take k ++ (T.drop (k+d)).take r)) (oriented σ b σ.x0)
  let U := neg p (codeXor (X.take (k+d)))
  let V := neg q (codeXor (X.take k ++ (X.drop (k+d)).take r))
  have perm := hp.trans ((hT.cons _).cons _)
  obtain ⟨f, he⟩ := Six.label_list (perm.nodup_iff.mp hi.normal.Renodup)
    (V := U :: V :: X) (by rw [← perm.length_eq, hm]; rfl)
  simp only [List.map_cons, List.cons.injEq] at he
  obtain ⟨fu, fv, ft⟩ := he
  have hw : (U :: V :: X).Perm (σ.Re.map f) := by
    apply List.Perm.trans _ (perm.map f).symm
    rw [List.map_cons, List.map_cons, fu, fv, ft]
  obtain ⟨e, he⟩ := hc.table (inst11_of_inst37 hi) f hw (by
    intro i hi'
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
    exact eq j hj)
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
  exact Bool.false_ne_true ((checked k d r p q c (by omega) (by omega) (by rw [List.length_map, hl] at l; exact l)).symm.trans ok)

end Seven

theorem seven_signs (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 7) :
    Sharp σ := by
  intro _ ht _ t h
  have pe : phi11 σ = 16 := by rw [phi11, hi.noAux, hd, hm]; rfl
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨n, ho, hb, hv⟩ := h.best (nonconstant hi (by omega))
  obtain ⟨a, ha⟩ := ho.src.reads
  have := (ho.toOpt.fit h.inst).two_inputs hi (by omega)
  have hs := ha.span ho.run hi (by omega) (.inl (by omega))
  have := hs.length
  have := ho.run.surplus hb
  exact Seven.excluded hi hm ht ho.toOpt hb ha hs (by omega) hd (by omega)

#print axioms seven_signs

end KnuthNet
