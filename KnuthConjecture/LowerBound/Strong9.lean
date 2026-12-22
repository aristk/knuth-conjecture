import KnuthConjecture.LowerBound.Nine

set_option autoImplicit false
open X11 ValidateWeightedGENormalization
namespace C9
variable {σ : State145} {m d e p q : Nat} {a b c : Bool}

theorem strongRoot9 {x y : Pin} {E : List Pin} {n : Nat} {z : S} {r : Point}
    (hi : Inst11 σ) (hr : σ.Dom r) (h : Peel σ true (x :: y :: E) n)
    (hs : Sum σ x.val y.val z) (he : ∀ u ∈ E, u.paths = 0)
    (hx : x.paths = 1) (hy : y.paths = 1) (ns : x.single = false ∧ y.single = false)
    (hw : x.gate = true ∨ y.gate = true) :
    Bid σ [z] (vals E) (n+1) 2 (fun v => z v = z r) := by
  have hw' : ∃ u ∈ [x,y], u.gate = true := by
    rcases hw with g | g
    · exact ⟨x,by simp,g⟩
    · exact ⟨y,by simp,g⟩
  rcases treeChoice (A := [x,y]) (E := E) hr (by simp) hi (allChoose n) h (Nat.le_refl _) .rfl
        (by simp [hx,hy]) he hw' with ⟨τ,k,bill,le,eq⟩ | ⟨neg,_⟩
  · have bound : debt [x,y] = 4 := by simp [debt, ns.1, ns.2]
    obtain ⟨ht,hf,m,hm,hu,hc⟩ := Bill.sum (A := []) bill hs
    refine ⟨τ,k-1,⟨ht,hf,m,by omega,hu,by omega⟩,by omega,?_⟩
    intro tight v hv
    have ep := eq (by omega) v hv
    simp only [Par,parCons,show ∀ w, parity [] w = false from fun _ => rfl,
      Bool.xor_false] at ep
    obtain ⟨a,ha⟩ := hs
    simp only [ha v (ht.dom v hv),ha r hr,ep]
  · contradiction

theorem Fork.nr9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'(f.dl)) (.gate p) (.gate q))
    (hp : 2 ≤ ports145 σ.c (.gate p)) (hq : 2 ≤ ports145 σ.c (.gate q))
    (nr : ¬ ∃ r, r < d ∧ paths11 σ.c r σ.c.length d = 1 ∧ ∃ w ∈ preds11 σ.c r, ports145 σ.c w = 1) :
    NoReversal11 σ.c d := by
  intro r hr one w hw eq
  by_cases lt : r < d
  · exact nr ⟨r,lt,one,w,hw,eq⟩
  by_cases re : r = d
  · subst r
    simp only [preds11,List.getElem?_eq_getElem hr,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases pd with ⟨l,r⟩ | ⟨r,l⟩ <;> rw [l,r] at hw <;> rcases hw with rfl | rfl <;> omega
  have zero : paths11 σ.c r σ.c.length d = 0 :=
    waysZero h.inst.pre.wf σ.c.length (w := .gate d) (show d < r by omega)
  omega

theorem Fork.schedule9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'(f.dl)) (.gate p) (.gate q)) :
    ∃ A J : List Nat, (A ++ d :: J).Perm (List.range σ.c.length) ∧
      (A ++ d :: J).Pairwise (Before σ.c) ∧ (d :: J).Pairwise (· > ·) ∧
      ∀ j ∈ J, j ≤ max p q ∧ j ≠ e := by
  have hw := h.inst.pre.wf
  have lp : p < d := pd.ok hw
  have lq : q < d := pd.swap.ok hw
  have dm := f.dm
  let select := fun j => decide ((j = d ∨ j ≤ max p q) ∧ j ≠ e)
  let R := (List.range σ.c.length).reverse
  let A := R.filter (fun j => !select j)
  let B := R.filter select
  have desc : R.Pairwise (· > ·) := List.pairwise_reverse.mpr List.pairwise_lt_range
  have ds : B.Pairwise (· > ·) := desc.filter _
  have pm : (A ++ B).Perm (List.range σ.c.length) :=
    (List.perm_append_comm.trans (List.filter_append_perm select R)).trans (List.reverse_perm _)
  have sb : ∀ j ∈ B, (j = d ∨ j ≤ max p q) ∧ j ≠ e := by
    intro j hj
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  have before : R.Pairwise (Before σ.c) := desc.imp (by
    intro i j lt
    exact ⟨by omega, fun hm => by have := predLower hw hm; omega⟩)
  have ord : (A ++ B).Pairwise (Before σ.c) := by
    refine List.pairwise_append.mpr ⟨before.filter _, before.filter _, ?_⟩
    intro i hi j hj
    have ni : ¬ ((i = d ∨ i ≤ max p q) ∧ i ≠ e) := by
      intro hh
      have t := (List.mem_filter.mp hi).2
      simp [select, hh] at t
      omega
    obtain ⟨le, _⟩ := sb j hj
    refine ⟨fun eq => ni (eq.symm ▸ sb j hj), fun hm => ni ⟨.inr ?_, ?_⟩⟩
    · rcases le with rfl | le
      · simp only [preds11,List.getElem?_eq_getElem f.dl,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases pd with ⟨l,r⟩ | ⟨r,l⟩ <;> rw [l,r] at hm <;> simp only [Wire.gate.injEq] at hm <;> omega
      · have := predLower hw hm
        omega
    · intro eq
      subst i
      have jl : j < σ.c.length := by have := f.hm; omega
      have := f.swap.sole jl (by simpa [preds11,List.getElem?_eq_getElem jl,eq_comm,Reads] using hm)
      omega
  have mem : d ∈ B := by simp [B,R,select,f.dl,f.ne]
  obtain ⟨J, eq⟩ : ∃ J, B = d :: J := by
    generalize B = K at mem ds sb ⊢
    cases K with
    | nil => contradiction
    | cons j J =>
      rcases List.mem_cons.mp mem with eq | hm
      · exact ⟨J, by rw [eq]⟩
      have := (List.pairwise_cons.mp ds).1 d hm
      have := (sb j (by simp)).1
      omega
  rw [eq] at pm ord ds sb
  refine ⟨A,J,pm,ord,ds,?_⟩
  intro j hj
  have := (List.pairwise_cons.mp ds).1 j hj
  have := sb j (.tail _ hj)
  omega

def Outside9 (f : Fork σ m d e a b c) (p q : Nat) :=
  (∃ j, Reads (σ.c[e]'(f.swap.dl)) (.gate j) ∧ p < j ∧ q < j ∧ 2 ≤ ports145 σ.c (.gate j)) ∨
  (∃ i, Reads (σ.c[e]'(f.swap.dl)) (.inp i) ∧ ports145 σ.c (.inp i) = 1)

def Exposed9 (f : Fork σ m d e a b c) (p q : Nat) (W : List S) :=
  (∃ j, Reads (σ.c[e]'(f.swap.dl)) (.gate j) ∧ p < j ∧ q < j ∧ 2 ≤ ports145 σ.c (.gate j)) ∨
  (∃ i, Reads (σ.c[e]'(f.swap.dl)) (.inp i) ∧ input11 i ∈ W)

theorem Fork.trim9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'(f.dl)) (.gate p) (.gate q))
    (outside : Outside9 f p q) {J : List Nat} {E : List Edge}
    (hj : ∀ j ∈ J, j < σ.c.length ∧ j ≠ e)
    (book : Book σ.c J (σ.S.filter (referencesInput σ.c))
      (((σ.c[d]'(f.dl)).lhs,1) :: ((σ.c[d]'(f.dl)).rhs,1) :: E)) :
    ∃ (I' : List Nat) (W F : List Edge), E.Perm (W ++ F) ∧
      (∀ i ∈ I', i ∈ σ.S) ∧ I'.Nodup ∧ I'.length + W.length = (σ.S.filter (referencesInput σ.c)).length ∧
      Book σ.c J I' (((σ.c[d]'(f.dl)).lhs,1) :: ((σ.c[d]'(f.dl)).rhs,1) :: F) ∧
      (∀ x ∈ W.map (value σ.c), Atom σ x) ∧ Exposed9 f p q (W.map (value σ.c)) := by
  let I := σ.S.filter (referencesInput σ.c)
  have nd : I.Nodup := h.inst.pre.Snodup.filter _
  have sub : ∀ i ∈ I, i ∈ σ.S := fun _ hi => (List.mem_filter.mp hi).1
  rcases outside with sh | ⟨i,read,one⟩
  · exact ⟨I,[],E,.rfl,sub,nd,rfl,book,by simp,.inl sh⟩
  have ref := referencesInput_of_wire σ.c _ (List.getElem_mem f.swap.dl) i read
  have hi : i ∈ I := List.mem_filter.mpr ⟨h.inst.pre.covers i ref,ref⟩
  have z : charge σ.c J (.inp i) = 0 := by
    have none : ∀ j ∈ J, Wire.inp i ∉ preds11 σ.c j := by
      intro j hmem hm
      obtain ⟨jl,ne⟩ := hj _ hmem
      apply ne
      apply only f.swap.dl jl read one
      simpa [preds11,List.getElem?_eq_getElem jl,eq_comm,Reads] using hm
    clear hj book
    induction J with
    | nil => rfl
    | cons j J ih =>
      change (preds11 σ.c j).count (.inp i) + charge σ.c J (.inp i) = _
      rw [List.count_eq_zero.mpr (none j (.head _)), ih (fun t ht => none t (.tail _ ht))]
  obtain ⟨W,F,perm,hw,hf⟩ := splitEdge E (.inp i)
  have cnt (w) := splitCount perm hw hf w
  have len : W.length = 1 := by
    have t := book (.inp i)
    change i ∈ σ.S.filter (referencesInput σ.c) at hi
    rcases pd with ⟨l,r⟩ | ⟨r,l⟩ <;> simpa [l,r,cnt,ref,h.inst.pre.covers i ref,sources,fan,z,one] using t
  refine ⟨I.erase i,W,F,perm,fun k hk => sub k (List.mem_of_mem_erase hk),nd.erase _,?_,?_,?_,.inr ⟨i,read,?_⟩⟩
  · change _ = I.length
    rw [List.length_erase_of_mem hi,len]
    have := List.length_pos_of_mem hi
    omega
  · intro w
    by_cases eq : w = .inp i
    · subst w
      have hn : Wire.inp i ∉ F.map Prod.fst := by
        intro hm
        obtain ⟨u, hu, eq⟩ := List.mem_map.mp hm
        exact hf u hu eq
      rcases pd with ⟨l,r⟩ | ⟨r,l⟩ <;>
        simp [l,r,z,sources,nd.not_mem_erase (a := i),List.count_eq_zero.mpr hn]
    · have src : w ∈ sources J (I.erase i) ↔ w ∈ sources J I := by
        cases w with
        | inp k => simpa [sources] using List.mem_erase_of_ne (l := I) (show k ≠ i by simpa using eq)
        | _ => simp [sources]
      simp only [src,List.map_cons,List.count_cons]
      simpa only [List.map_cons,List.count_cons,cnt,ite_eq_right eq] using book w
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    rw [value,hw _ hu]
    exact .inr ⟨i,sub i hi,sameSelf σ _⟩
  · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil W (show W ≠ [] by intro t; simp [t] at len)
    exact List.mem_map.mpr ⟨u,hu,by rw [value,hw _ hu]; rfl⟩

theorem Fork.cone9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'(f.dl)) (.gate p) (.gate q))
    (nr : NoReversal11 σ.c d) (outside : Outside9 f p q) :
    ∃ (x y : Pin) (E L : List Pin) (W : List S) (n m' : Nat),
      Flow σ true (x :: y :: E) n ∧ Sum σ x.val y.val (gv11 σ.c d) ∧
      (∀ t ∈ E, t.paths = 0) ∧ x.paths = 1 ∧ y.paths = 1 ∧
      (x.single = false ∧ y.single = false) ∧ (x.gate = true ∨ y.gate = true) ∧
      (∀ u ∈ L, Same σ u.val (gv11 σ.c d)) ∧ L.length = 1 ∧
      (∀ x ∈ W, Atom σ x) ∧ Exposed9 f p q W ∧
      (∃ T D, Tail σ (circuitOutput σ.c) T m' D ∧ T.Perm (vals L ++ (W ++ vals E)) ∧
        ∀ j, j ≠ d → (j = e ∨ max p q < j) → j < σ.c.length → j ∈ D) ∧
      n + 1 + m' + W.length ≤ vWeight37 σ := by
  have hw := h.inst.pre.wf
  have gl := f.dl
  have dm := f.dm
  have hm := f.hm
  obtain ⟨A, J, permJ, ord, desc, bound⟩ := f.schedule9 h pd
  have ha : ∀ j ∈ A, j < σ.c.length := fun j hj =>
    List.mem_range.mp (permJ.mem_iff.mp (List.mem_append_left _ hj))
  have init := fullBook h (by omega) permJ
  have ne : σ.c ≠ [] := fun eq => by simp [eq] at gl
  obtain ⟨B, book, hz, tail⟩ := tailX h A 0 ha ord init
    (by simp) (.done ⟨false, fun v _ => by
      rw [Bool.xor_false]
      exact circuitOutput_eq_getD_last σ.c ne v⟩)
  rw [Nat.zero_add] at tail
  obtain ⟨L, E, perm, hl, he⟩ := splitEdge B (.gate d)
  have before := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  obtain ⟨len, pop⟩ := book.pop hw gl before perm hl he
  have len' : L.length = ports145 σ.c (.gate d) := by
    simpa [fan, show d ≠ σ.c.length - 1 by omega] using len
  obtain ⟨gt, desc'⟩ := List.pairwise_cons.mp desc
  obtain ⟨I,W,F,split,hi,nd,sz,bk,atom,ex⟩ := f.trim9 h pd outside
    (fun j hj => ⟨by have := gt j hj; omega,(bound j hj).2⟩) (pop 1)
  have zero : ∀ u ∈ F, u.2 = 0 := fun u hu =>
    hz u (perm.mem_iff.mpr (List.mem_append_right _ (split.mem_iff.mpr (List.mem_append_right _ hu))))
  have flow := flowX h true (fun _ => nr) hi nd
    (fun j hj => by
      have := gt j hj
      exact ⟨linGate_of_prefix11 hw m f.first j (by omega) (by omega),by omega⟩)
    desc' bk (by
      intro r hr
      rw [waysPred hw gl (before r hr).1]
      change ways σ.c r σ.c.length σ.c[d].lhs * 1 +
        (ways σ.c r σ.c.length σ.c[d].rhs * 1 + load σ.c r F) = _
      rw [loadZero (fun u hu => Or.inr (zero u hu)), Nat.add_zero, Nat.mul_one, Nat.mul_one])
  refine ⟨_, _, F.map (tag σ.c), L.map (tag σ.c), _, _, _, flow, sumTag h gl (f.lin h) 1,
    ?_, rfl, rfl, notSingle gl nr (paths_self11 σ.c d) 1, ?_, ?_,
    by rw [List.length_map, len',f.pd], atom,ex,⟨_, _, tail, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact zero u hu
  · rcases pd.read with e | e
    · left; rw [e]; rfl
    · right; rw [e]; rfl
  · exact fun u hu => (groupTag (σ := σ) hl len' u hu).1
  · have pm := (perm.trans (split.append_left L)).map (value σ.c)
    rw [List.map_append,List.map_append] at pm
    simp only [vals,List.map_map]
    exact pm
  · intro j jd lt hj
    have mem := permJ.mem_iff.mpr (List.mem_range.mpr hj)
    rcases List.mem_append.mp mem with t | t
    · simpa using t
    rcases List.mem_cons.mp t with t | t
    · contradiction
    · have := bound j t; omega
  · have size := permJ.length_eq
    rw [List.length_append, List.length_cons, List.length_range] at size
    unfold vWeight37 reads145
    rw [List.length_map]
    omega

theorem supply9 {τ : State145} {U W : List S} {k : Nat}
    (hu : Supply τ U k) (ha : ∀ x ∈ W, Atom τ x) :
    Supply τ (W ++ U) (k + mass τ W) := by
  induction W with
  | nil => simpa [mass] using hu
  | cons x W ih =>
    obtain ⟨l,le,V,net,inc⟩ := ih (fun y hy => ha y (.tail _ hy))
    have me : mass τ (x :: W) = wt τ x + mass τ W := rfl
    rw [me]
    by_cases fix : Fixed τ x
    · refine ⟨l,by omega,V,net,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl fix
      · exact inc y hy
    · have eq : wt τ x = 1 := by simp [wt,fix]
      refine ⟨l+1,by omega,x :: V,.atom (L := [x]) net (ha _ (.head _)) ?_ .rfl,?_⟩
      · intro y hy
        rw [List.mem_singleton.mp hy]
        exact sameSelf _ _
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr (.head _)
        · exact (inc y hy).imp_right (.tail _)

theorem live9 {τ : State145} (ht : Sub σ τ) {W : List S} (full : mass τ W = W.length) :
    ∀ x ∈ W, ¬ Fixed τ x := by
  intro x hx fix
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have pm : (l ++ x :: r).Perm (x :: (l ++ r)) := List.perm_middle
  have eq := (pm.map (wt τ)).sum_nat
  change mass τ (l ++ x :: r) = wt τ x + mass τ (l ++ r) at eq
  have := (massRP ht (l ++ r)).2
  rw [show wt τ x = 0 by simp [wt,fix],full] at eq
  simp only [List.length_append,List.length_cons] at eq this
  omega

theorem Fork.strong9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'(f.dl)) (.gate p) (.gate q))
    (hp : 2 ≤ ports145 σ.c (.gate p)) (hq : 2 ≤ ports145 σ.c (.gate q))
    (nr : ¬ ∃ r, r < d ∧ paths11 σ.c r σ.c.length d = 1 ∧ ∃ w ∈ preds11 σ.c r, ports145 σ.c w = 1)
    (outside : (∃ j, Reads (σ.c[e]'(f.swap.dl)) (.gate j) ∧ p < j ∧ q < j ∧ 2 ≤ ports145 σ.c (.gate j)) ∨
      (∃ i, Reads (σ.c[e]'(f.swap.dl)) (.inp i) ∧ ports145 σ.c (.inp i) = 1)) : False := by
  have nf : ¬ Fixed σ (gv11 σ.c d) := fun ⟨t,ht⟩ => h.nonconstant f.dl t ht
  obtain ⟨r,hr,er⟩ : ∃ r, σ.Dom r ∧ gv11 σ.c d r = a := by
    apply Classical.byContradiction
    intro no
    apply nf
    refine ⟨!a,fun v hv => ?_⟩
    have ne : gv11 σ.c d v ≠ a := fun e => no ⟨v,hv,e⟩
    cases a <;> cases eq : gv11 σ.c d v <;> simp_all
  obtain ⟨x,u,E,L,W,n,m',flow,hs,he,hx,hu,ns,gate,hl,len,atom,ex,⟨T,D,tail,perm,inside⟩,hw⟩ :=
    f.cone9 h pd (f.nr9 h pd hp hq nr) outside
  obtain ⟨τ,k,⟨ht,hf,j,hj,hc,hd⟩,le,pref⟩ :=
    strongRoot9 h.inst hr flow.peel hs he hx hu ns gate
  have hz := hf _ (.head _)
  have dim : τ.Fp.length < σ.Fp.length := by
    rcases ht.dim with rfl | eq
    · exact (nf hz).elim
    · exact eq
  have bonus (tight : k = 2 ∧ mass τ W = W.length) : Bonus σ τ D := by
    have lp : p < d := pd.ok h.inst.pre.wf
    have lq : q < d := pd.swap.ok h.inst.pre.wf
    have dm := f.dm
    by_cases fe : Fixed τ (gv11 σ.c e)
    · have gain (w : Wire) (read : Reads (σ.c[e]'(f.swap.dl)) w)
          (live : ¬ Fixed τ (sig σ.c w)) : Bonus σ τ D := by
        refine ⟨e,inside e f.ne.symm (.inl rfl) f.swap.dl,f.swap.dl,fe,.inr ?_⟩
        rcases read with eq | eq
        · exact .inl (by rw [eq]; exact live)
        · exact .inr (by rw [eq]; exact live)
      rcases ex with ⟨y,read,py,qy,hy⟩ | ⟨i,read,hi⟩
      · by_cases fy : Fixed τ (gv11 σ.c y)
        · have yl := h.not_last11 (g := y) (by omega)
          have yd : y ≠ d := by intro eq; subst y; have := f.pd; omega
          exact ⟨y,inside y yd (.inr (by omega)) (by omega),by omega,fy,.inl hy⟩
        · exact gain _ read fy
      · exact gain _ read (live9 ht tight.2 _ hi)
    refine ⟨m,inside m (by omega) (.inr (by omega)) f.hm,f.hm,⟨c,?_⟩,.inr ?_⟩
    · intro v hv
      have fix := (pref tight.1 v hv).trans er
      rw [f.eval h,fix,Bool.xor_self,Bool.false_and,Bool.false_xor]
    · rcases f.swap.pair.read with eq | eq
      · exact .inl (by rw [eq]; exact fe)
      · exact .inr (by rw [eq]; exact fe)
  have fl : ∀ v ∈ vals L, Fixed τ v := by
    intro v hv
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hv
    exact fixedRP ht hz (hl _ mem)
  have full := supply9 (W := W) hc (fun v hv => ht.atoms _ (atom v hv))
  have sp : Supply τ T (j + mass τ W) := full.copy (fun v hv =>
    (List.mem_append.mp (perm.mem_iff.mp hv)).imp (fl v) (fun e => ⟨v,e,phaseId _ _⟩))
  obtain ⟨l,hl',net⟩ := sp
  apply compileX h ht dim net tail (if k = 2 ∧ mass τ W = W.length then 1 else 0)
    (by split <;> omega)
    (by split
        · exact fun _ => bonus (by assumption)
        · simp)
  have eq : mass τ T = mass τ (vals L) + (mass τ W + mass τ (vals E)) := by
    unfold mass
    rw [(perm.map (wt τ)).sum_nat,List.map_append,List.map_append,List.sum_append,List.sum_append]
  rw [eq,massZero fl,perm.length_eq,List.length_append,List.length_append,
    show (vals L).length = L.length from List.length_map _]
  have := (massRP ht W).2
  split <;> omega

end C9
