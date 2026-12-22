import KnuthConjecture.Network.PortRank

set_option autoImplicit false

/-! # Putting an independent source back after a block assignment -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {X Y P Q T Z : List Nat} {R S : Rows} {q : Nat}
    {σ τ : State145} {D : Domain} {v : Values} {c : Int}

abbrev without (q : Nat) (P : List Nat) := P.filter (fun i => i != q)

theorem Lin.external (h : Lin X Y R P) (hq : q ∈ X) (he : q ∉ R.flatten) :
    Lin (X.erase q) Y R (without q P) ∧
    cost (X.erase q) Y R (without q P) + 1 + P.count q = cost X Y R P := by
  have hh : R.map (fun r => r.filter (fun i => i != q)) = R := by
    conv => rhs; rw [← List.map_id R]
    exact List.map_congr_left (fun r hr => List.filter_eq_self.mpr fun i hi => by
      simp [show i ≠ q from fun e => he (List.mem_flatten.mpr ⟨_,hr,e ▸ hi⟩)])
  have ht := h.fix_input hq
  rwa [hh,List.count_append,List.count_eq_zero.mpr he,Nat.zero_add] at ht

theorem Normal.external (hn : Normal Y R P) (hy : q ∉ Y) :
    Normal Y R (without q P) := by
  have eq (i) (hi : i ∈ Y) :
      (R.flatten ++ without q P).count i = (R.flatten ++ P).count i := by
    have ne : i ≠ q := fun e => hy (e ▸ hi)
    rw [List.count_append,List.count_append,without,count_filter_keep (by simpa using ne)]
  exact ⟨hn.distinct,hn.wide,fun i hi => (eq i hi).symm ▸ hn.paid _ hi,
    fun i hi h => (eq i hi).symm ▸ hn.branch i hi h⟩

theorem Routes.restore (h : Routes D v v (without q P) Q) (hn : q ∉ Q) :
    ∃ B, Routes D v v P B ∧ without q B = Q ∧ B.count q = P.count q := by
  obtain ⟨f,rfl,hf⟩ := h
  let g (i) := if i = q then some q else f i
  refine ⟨P.filterMap g,⟨g,rfl,?_⟩,?_⟩
  · intro i hi
    by_cases e : i = q
    · simp only [g,e,ite_true,signal];exact Same.refl _ _
    simp only [g,ite_eq_right e]
    exact hf i (List.mem_filter.mpr ⟨hi,by simpa using e⟩)
  clear hf
  induction P with
  | nil => simp [without]
  | cons i P ih =>
    by_cases e : i = q
    · subst i
      simpa [without,g,List.filter_cons] using ih (by simpa [without,List.filter_cons] using hn)
    have ht : q ∉ (without q P).filterMap f := by
      intro hq
      obtain ⟨j,hj,hj'⟩ := List.mem_filterMap.mp hq
      exact hn (List.mem_filterMap.mpr ⟨j,List.mem_filter.mpr
        ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hj).1,(List.mem_filter.mp hj).2⟩,hj'⟩)
    have hs := ih ht
    have hg : g i = f i := ite_eq_right e
    unfold without at *
    cases eq : f i with
    | none => simpa [List.filter_cons,hg,eq,e] using hs
    | some j =>
      have ne : j ≠ q := by
        intro he
        exact hn (List.mem_filterMap.mpr ⟨i,List.mem_filter.mpr
          ⟨List.mem_cons_self,by simpa using e⟩,by rw [eq,he]⟩)
      simp [hg,eq,e,ne,hs]

theorem Step.external (h : Step σ τ v (X.erase q) Y R (without q P) T Z S Q c)
    (hl : Lin X Y R P) (hq : q ∈ X) (he : q ∉ R.flatten) :
    ∃ B, Step σ τ v X Y R P (q :: T) Z S B c ∧ without q B = Q ∧ B.count q = P.count q := by
  have nt : q ∉ T := fun e => hl.inputs.not_mem_erase (h.move.inputs _ e)
  have nz : q ∉ Z := fun e => hl.avoid hq (h.move.names _ e)
  have nu : q ∉ T ++ Z := by simp [nt,nz]
  have no : q ∉ Q := fun e => nu (h.move.lin.ports _ e)
  have nr : q ∉ S.flatten := fun e => nu (h.move.lin.rows _ e)
  obtain ⟨B,hb,eq,ec⟩ := h.move.route.restore no
  have lin : Lin (q :: T) Z S B := by
    refine ⟨List.nodup_cons.mpr ⟨nu,h.move.lin.names⟩,
      fun i hi => List.mem_cons_of_mem _ (h.move.lin.rows i hi),?_,h.move.lin.square⟩
    intro i hi
    by_cases e : i = q
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons_of_mem _ (h.move.lin.ports i
      (eq ▸ List.mem_filter.mpr ⟨hi,by simpa using e⟩))
  refine ⟨B,⟨⟨lin,h.move.holds,?_,h.move.names,hb⟩,?_⟩,eq,ec⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hq
    exact List.mem_of_mem_erase (h.move.inputs i hi)
  have h1 := (hl.external hq he).2
  have h2 := (lin.external List.mem_cons_self nr).2
  rw [List.erase_cons_head,eq,ec] at h2
  exact h.toll.mono (by omega)

#print axioms Step.external

theorem Step.perm (h : Step σ τ v X Y R P T Z S Q c)
    {R' : Rows} (hp : R.Perm R') : Step σ τ v X Y R' P T Z S Q c := by
  have he : cost X Y R P = cost X Y R' P := charge_perm (hp.flatten.append_right P)
  exact ⟨⟨h.move.lin,h.move.holds,h.move.inputs,h.move.names,h.move.route⟩,
    by rw [← he]; exact h.toll⟩

variable {n : Net} {l : Sig} {a : Nat → Nat} {U : List Nat} {I J : Rows} {i d : Nat}

theorem PaidFront.joint (h : PaidFront σ n a q l)
    (hp : n.R.Perm (I ++ J)) (hs : Isolates n.Y I i) (hi : i ∈ U)
    (hm : Minor n.Y I J U Z) (hd : Discount n.X I d) :
    ∃ τ T W S B, Step σ τ n.v n.X n.Y n.R n.P T W S B (allowance n.X I J n.P Z i d) ∧
      τ.Fp.length < σ.Fp.length ∧ ∀ j ∈ U, Fixed τ.Dom (n.port j) := by
  have hr := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm hp
  have hy : i ∈ n.Y := hm.1.mem_iff.mpr (List.mem_append_left _ hi)
  have no : q ∉ (I ++ J).flatten := fun e => h.external (hp.flatten.mem_iff.mpr e)
  have he : q ∉ I.flatten := fun e => no (by rw [List.flatten_append]; exact List.mem_append_left _ e)
  have agree (t) (ht : t ∈ I.flatten) : t ∈ n.X.erase q ↔ t ∈ n.X :=
    List.mem_erase_of_ne (show t ≠ q from fun e => he (e ▸ ht))
  have placesEq : places (n.X.erase q) I = places n.X I := by
    apply List.filter_congr; intro t ht
    rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem,agree _ ht]
  have disc : Discount (n.X.erase q) I d := by
    unfold Discount
    rw [placesEq]
    rcases hd with hd | ⟨rfl,hd⟩
    · exact .inl hd
    refine .inr ⟨rfl,hd.imp_right ?_⟩
    rintro ⟨r,hr,u,hu,hu',w,hw,hw',ne⟩
    exact ⟨r,hr,u,hu,(agree _ (List.mem_flatten.mpr ⟨_,hr,hu⟩)).mpr hu',w,hw,
      (agree _ (List.mem_flatten.mpr ⟨_,hr,hw⟩)).mpr hw',ne⟩
  have ha : Atoms σ n.v (n.X.erase q) := fun j e => atom_iff.mpr
    (.inr ⟨_,h.primary e,(h.reads _ e).2⟩)
  have hl := (hr.lin.external h.input no).1
  have hn := (h.basic.normal.perm hp).external (hr.lin.avoid h.input)
  obtain ⟨τ,T,W,S,B,ht,hfix⟩ := hl.joint hr.holds h.grant.inst ha hn hs hm hi (two_port _) disc
  have count (t) (ne : t ≠ q) :
      ((I ++ J).flatten ++ without q n.P).count t = ((I ++ J).flatten ++ n.P).count t := by
    rw [List.count_append,List.count_append,without,count_filter_keep (by simpa using ne)]
  have ep : privateInputs (n.X.erase q) (I ++ J) (without q n.P) I.flatten =
      privateInputs n.X (I ++ J) n.P I.flatten := by
    apply List.filter_congr
    intro t ht
    rw [count t (fun e => he (e ▸ ht)),Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,List.contains_iff_mem,agree t ht]
  obtain ⟨B',hb,_⟩ := ht.external hr.lin h.input no
  unfold allowance at hb
  rw [placesEq,ep,count _ (hr.lin.sep h.input hy).symm] at hb
  refine ⟨_,_,_,_,_,hb.perm hp.symm,?_,hfix⟩
  rcases ht.sub.dim with rfl | lt
  · exact (h.opt.aux_varies h.varies h.basic hy (hfix i hi)).elim
  exact lt

theorem PaidFront.positive (h : PaidFront σ n a q l)
    (hp : n.R.Perm (I ++ J)) (hs : Isolates n.Y I i) (hi : i ∈ U)
    (hm : Minor n.Y I J U Z) (hd : Discount n.X I d) :
    1 ≤ allowance n.X I J n.P Z i d := by
  obtain ⟨_,_,_,_,_,ht,hlt,_⟩ := h.joint hp hs hi hm hd
  exact Int.le_of_not_gt (fun e => h.no_step (ht.mono (by omega)) hlt)

#print axioms PaidFront.positive



end KnuthNet
