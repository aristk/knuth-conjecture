import KnuthConjecture.Network.MeasuredPort

set_option autoImplicit false

/-! # Restoring rows and temporary ports at equality -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {v : Values} {x y z : Bits} {X Y P Q T Z : List Nat} {R S I J : Rows}
    {r : Row} {q i : Nat} {U V L : List Nat} {w : Values} {α : Int} {d : Nat}

theorem Lin.repeated_less (h : Lin X Y R (L ++ P)) (hh : 2 ≤ L.count i) :
    cost X Y R P < cost X Y R (L ++ P) := by
  let U := R.flatten ++ P
  let V := R.flatten ++ (L ++ P)
  have he (j) : V.count j = U.count j + L.count j := by
    simp only [U,V,List.count_append]
    omega
  have le (Z) (d) : excess U Z d ≤ excess V Z d :=
    excess_mono fun j _ => (he j) ▸ (by omega : U.count j ≤ U.count j + L.count j)
  have lt (Z) (d) (hi : i ∈ Z) (hd : d < V.count i) : excess U Z d < excess V Z d := by
    rw [excess_erase _ _ hi,excess_erase V _ hi]
    have := le (Z.erase i) d
    have := he i
    omega
  change X.length + excess U X 0 + excess U Y 2 < X.length + excess V X 0 + excess V Y 2
  have hm := List.count_pos_iff.mp (by omega : 0 < L.count i)
  rcases List.mem_append.mp (h.ports _ (List.mem_append_left _ hm)) with hx | hy
  · have := lt _ 0 hx (by have := he i;omega)
    have := le Y 2
    omega
  have pos : 0 < U.count i := List.count_pos_iff.mpr (List.mem_append_left _ (h.square.det.mem hy))
  have := lt _ 2 hy (by have := he i;omega)
  have := le X 0
  omega

theorem Lin.repeated_tail (h : Lin X Y R Q) (hr : Routes σ.Dom v v (L ++ P) Q)
    (hh : ∀ i ∈ L, 2 ≤ L.count i) :
    ∃ B, Routes σ.Dom v v P B ∧ Lin X Y R B ∧ cost X Y R B ≤ cost X Y R Q ∧
      (cost X Y R B = cost X Y R Q → B = Q) := by
  obtain ⟨f,rfl,hf⟩ := hr
  rw [List.filterMap_append] at h ⊢
  obtain ⟨hl,le⟩ := h.fewer_ports (List.sublist_append_right _ _)
  refine ⟨_,⟨f,rfl,fun _ e => hf _ (List.mem_append_right _ e)⟩,hl,le,?_⟩
  intro eq
  by_cases empty : L.filterMap f = []
  · rw [empty,List.nil_append]
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hj
  exact (Nat.ne_of_lt (h.repeated_less (Nat.le_trans (hh i hi) (count_transfer f he L))) eq).elim

theorem repeated_boundary (hl : Lin X Y (I ++ J) P) (hs : Isolates Y I i)
    (hm : Minor Y I J U Z) (hu : i ∈ U) (j) (hj : j ∈ places Z I) :
    2 ≤ (places Z I).count j := by
  have e := boundary_mult hl.square.cols hs hm hu
    (boundary.mem.mpr (places.mem.mp hj).symm) []
  simpa only [List.append_nil] using e

theorem temp_paid (hl : Lin X Y (I ++ J) P) (hm : Minor Y I J U Z)
    (hp : Solvent Y (I ++ J) P) :
    Solvent Z (rest J U) (places Z I ++ P.filter (fun i => !U.contains i)) := by
  intro i hi
  have hy := hm.1.mem_iff.mpr (List.mem_append_right _ hi)
  have ne : i ∉ U := fun e => (List.nodup_append.mp
    (hm.1.nodup_iff.mp hl.square.cols)).2.2 i e i hi rfl
  have := hp i hy
  simp only [rest,places,flat_filter_names,List.flatten_append,List.count_append,
    count_filter_keep (f := fun i => Z.contains i) (List.contains_iff_mem.mpr hi),
    count_filter_keep (f := fun i => !U.contains i) (i := i) (by simp [ne])] at this ⊢
  omega

/-! ## Coloring the rows restored by back-substitution -/

theorem QuietOn.congr (h : QuietOn v x y r) (he : ∀ i, Same σ.Dom (wire w i) (wire v i))
    (hx : σ.Dom x) (hy : σ.Dom y) : QuietOn w x y r :=
  fun i hi => (he i).agree hx hy (h i hi)

theorem PlainRows.congr (h : PlainRows v x y z R) (he : ∀ i, Same σ.Dom (wire w i) (wire v i))
    (hx : σ.Dom x) (hy : σ.Dom y) (hz : σ.Dom z) : PlainRows w x y z R :=
  fun _ e => (h _ e).imp (fun h => h.congr he hx hy) (fun h => h.congr he hx hz)

theorem Receipt.congr (h : Receipt σ τ w X Y R P T Z S Q d)
    (he : ∀ i ∈ X, ∀ x, w x i = v x i) (same : ∀ i, Same τ.Dom (wire v i) (wire w i)) :
    Receipt σ τ v X Y R P T Z S Q d := by
  refine ⟨h.limited.congr he,?_⟩
  intro hd hp
  obtain ⟨paid,hr⟩ := h.track hd hp
  have inv := fun i => (same i).symm
  have split {x y z} (ha : DisjointChange v X x y z) : DisjointChange w X x y z := by
    intro i hi
    simp only [he i hi]
    exact ha i hi
  have single {x y} (ha : SingleChange v X x y) : SingleChange w X x y := by
    intro i hi j hj
    simp only [he i hi,he j hj]
    exact ha i hi j hj
  refine ⟨paid,?_⟩
  rcases hr with hc | ⟨ed,ne,hw,limited,hb⟩
  · left
    intro x y z hx hy hz ha ht
    exact (hc hx hy hz (split ha) (ht.congr inv hx hy hz)).congr same hx hy hz
  refine .inr ⟨ed,ne,hw,limited.congr he,?_⟩
  intro x y z hx hy hz ha hf hg ht
  exact (hb hx hy hz (split ha) (single hf) (single hg)
    ⟨ht.1.congr inv hx hy,ht.2.congr inv hx hz⟩).congr same hx hy hz

theorem Assigned.plain (h : Assigned τ.Dom v (places X I) I)
    (hx : τ.Dom x) (hy : τ.Dom y) (hz : τ.Dom z) (ha : DisjointChange v X x y z) :
    Plain v x y z (places X I) := by
  rcases h with hf | ⟨_,i,hi,j,_,_,_,he,hf⟩
  · exact .inl (fun _ e => (hf _ e).eq hx hy)
  have keep {u} (hu : τ.Dom u) (eq : v x i = v u i) : QuietOn v x u (places X I) := by
    intro l hl
    by_cases ei : l = i
    · exact ei.symm ▸ eq
    by_cases ej : l = j
    · subst l;exact he.symm.agree hx hu eq
    exact (hf _ hl ei ej).eq hx hu
  exact (ha i (places.mem.mp hi).2).imp (keep hy) (keep hz)

theorem Carried.block (h : Lin X Y (I ++ J) P) (hm : Minor Y I J U Z)
    (ass : Assigned τ.Dom v (places X I) I) (hf : ∀ i ∈ U, Fixed τ.Dom (wire v i))
    (hb : ∀ i ∈ boundary Z I, Fixed τ.Dom (wire v i)) :
    Carried τ.Dom v X (I ++ J) (rest J U) := by
  intro x y z hx hy hz ha ht r hr
  rcases List.mem_append.mp hr with hi | hj
  · have keep {u} (hu : τ.Dom u) (eq : QuietOn v x u (places X I)) : QuietOn v x u r := by
      intro i he
      have inside := List.mem_flatten.mpr ⟨_,hi,he⟩
      rcases List.mem_append.mp (h.rows i (by
        rw [List.flatten_append]
        exact List.mem_append_left _ inside)) with hp | hy
      · exact eq i (places.mem.mpr ⟨inside,hp⟩)
      rcases List.mem_append.mp (hm.1.mem_iff.mp hy) with ho | ho
      · exact (hf _ ho).eq hx hu
      exact (hb _ (boundary.mem.mpr ⟨ho,inside⟩)).eq hx hu
    exact (ass.plain hx hy hz ha).imp (keep hy) (keep hz)
  have keep {u} (hu : τ.Dom u) (eq : QuietOn v x u (r.filter (fun i => !U.contains i))) :
      QuietOn v x u r := by
    intro i he
    by_cases hp : i ∈ U
    · exact (hf _ hp).eq hx hu
    exact eq i (List.mem_filter.mpr ⟨he,by simp [hp]⟩)
  exact (ht _ (List.mem_map_of_mem hj)).imp (keep hy) (keep hz)

/-! ## Restoration without a loss at the temporary ports -/

theorem Assigned.restrict (h : Assigned τ.Dom v X I) (hs : Sub τ ρ) : Assigned ρ.Dom v X I := by
  rcases h with hf | ⟨nd,i,hi,j,hj,ne,hr,he,hf⟩
  · exact .inl (fun _ e => (hf _ e).restrict hs.dom)
  exact .inr ⟨nd,i,hi,j,hj,ne,hr,he.restrict hs.dom,
    fun _ e ei ej => (hf _ e ei ej).restrict hs.dom⟩

theorem Assigned.transfer (h : Assigned τ.Dom w X I) (he : ∀ i ∈ X, ∀ x, w x i = v x i) :
    Assigned τ.Dom v X I := by
  have eq (i) (hi : i ∈ X) : wire w i = wire v i := funext (he i hi)
  rcases h with hf | ⟨nd,i,hi,j,hj,ne,hr,hs,hf⟩
  · exact .inl (fun _ e => eq _ e ▸ hf _ e)
  rw [eq i hi,eq j hj] at hs
  exact .inr ⟨nd,i,hi,j,hj,ne,hr,hs,fun _ e ei ej => eq _ e ▸ hf _ e ei ej⟩

theorem Lin.traced_restore (h : Lin X Y (I ++ J) P) (hv : Holds σ.Dom v (I ++ J))
    (hm : Minor Y I J U Z) (hg : Guess Y U J v w)
    (hs : Isolates Y I q) (hu : q ∈ U) (ha : Assigned τ.Dom v (places X I) I)
    (hh : ∀ i ∈ boundary Z I, Fixed τ.Dom (wire w i))
    (ht : Measured σ τ w X Z (rest J U) (places Z I ++ P.filter (fun i => !U.contains i))
      T V S Q α d) :
    (∀ i ∈ U, Fixed τ.Dom (wire v i)) ∧ ∃ B, Move τ.Dom v X Y (I ++ J) P T V S B ∧
      cost T V S B ≤ cost T V S Q ∧
      Routes τ.Dom v v (P.filter (fun i => !U.contains i)) B ∧
      (cost T V S B = cost T V S Q → bill σ τ = cost X Z (rest J U)
        (places Z I ++ P.filter (fun i => !U.contains i)) + α - cost T V S Q →
        aux145 τ = 0 → Receipt σ τ v X Y (I ++ J) P T V S B d) := by
  have hi := ha.holds hg h hm (fun _ e => e) hh
  obtain ⟨same,hf⟩ := hg.correct h.square (hv.restrict ht.sub.dom) hi
  obtain ⟨B,hq,hl,le,eq⟩ := ht.move.lin.repeated_tail ht.move.route (repeated_boundary h hs hm hu)
  have cut : Routes τ.Dom v v P (P.filter (fun i => !U.contains i)) := by
    apply Routes.filter
    intro i _ he
    exact hf _ (by simpa using he)
  have route := ((Routes.phase same _).trans hq).trans (Routes.phase (fun i => (same i).symm) B)
  refine ⟨hf,B,⟨hl,ht.move.holds.congr (fun i _ => same i),ht.move.inputs,
    fun i hi => hm.1.mem_iff.mpr (List.mem_append_right _ (ht.move.names i hi)),cut.trans route⟩,
    le,route,?_⟩
  intro eb e hc
  rw [eq eb]
  exact ((ht.bound e hc).congr (fun _ hx => hg.off _ (h.avoid hx)) same).pre
    (fun _ he => hm.1.mem_iff.mpr (List.mem_append_right _ he)) (temp_paid h hm)
    (fun _ => Carried.block h hm ha hf (fun i he => (same i).fixed (hh i he)))

end KnuthNet
