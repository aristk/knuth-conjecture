import KnuthConjecture.Network.Prune

set_option autoImplicit false

/-! # Contracting only the equations of width two

The substitution is recorded on all the original names. A port can
start to carry a primary only if a short equation contained that
primary. No assumptions on the widths of the other equations beyond
the lower bound of two are needed.
-/

namespace KnuthNet

open KnuthMatrix

variable {X Y Z P : List Nat} {R S : Rows} {D : Domain} {v : Values} {f : Nat → Nat}

/-- The non-short equations survive verbatim up to renaming. A
    contracted name stays in the component of its short equations. -/
structure RowReduction (R S : Rows) (f : Nat → Nat) : Prop where
  shape : S.Perm ((R.filter (fun r => decide (3 ≤ r.length))).map (fun r => r.map f))
  collapsed : ∀ r ∈ R, r.length = 2 → ∀ i ∈ r, ∀ j ∈ r, f i = f j
  closed : ∀ C : Nat → Prop, (∀ r ∈ R, r.length = 2 → ∀ i ∈ r, C i → ∀ j ∈ r, C j) →
    ∀ i, C i → C (f i)

theorem RowReduction.refl (h : ∀ r ∈ R, 3 ≤ r.length) : RowReduction R R id := by
  refine ⟨?_,fun _ e hl => (by have := h _ e; omega : False).elim,fun _ _ _ e => e⟩
  rw [List.filter_eq_self.mpr fun r hr => decide_eq_true (h r hr)]
  simp

theorem RowReduction.step {r : Row} {g : Nat → Nat} (hr : r ∈ R) (hl : r.length = 2)
    (he : ∀ i ∈ r, ∀ j ∈ r, g i = g j) (hg : ∀ i, g i = i ∨ i ∈ r ∧ g i ∈ r)
    (h : RowReduction ((R.erase r).map (fun a => a.map g)) S f) : RowReduction R S (f ∘ g) := by
  refine ⟨?_,?_,?_⟩
  · have eq := h.shape
    rw [List.filter_map,List.map_map] at eq
    refine eq.trans (List.Perm.trans ?_ (((List.perm_cons_erase hr).filter _).map _).symm)
    simp [hl,Function.comp_def]
  · intro a ha e i hi j hj
    rcases List.mem_cons.mp ((List.perm_cons_erase hr).mem_iff.mp ha) with rfl | hm
    · exact congrArg f (he _ hi _ hj)
    exact h.collapsed _ (List.mem_map_of_mem (f := fun a => a.map g) hm)
      (by simp [e]) _ (List.mem_map_of_mem hi) _ (List.mem_map_of_mem hj)
  intro C hc
  have move (i) : C i ↔ C (g i) := by
    rcases hg i with e | ⟨hi,hj⟩
    · rw [e]
    exact ⟨fun e => hc r hr hl i hi e _ hj,fun e => hc r hr hl _ hj e _ hi⟩
  intro i hi
  refine h.closed C ?_ _ ((move i).mp hi)
  intro a ha e j hj cj t ht
  obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hj
  obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
  exact (move t).mp (hc a (List.mem_of_mem_erase ha') (by simpa using e) j hj' ((move j).mpr cj) t ht')

structure Contract (D : Domain) (v : Values) (X Y : List Nat) (R : Rows)
    (Z : List Nat) (S : Rows) (f : Nat → Nat) : Prop where
  lin : Lin X Z S []
  holds : Holds D v S
  wide : ∀ r ∈ S, 3 ≤ r.length
  kept : Z ⊆ Y
  image : ∀ t ∈ X ++ Y, f t ∈ X ++ Z
  same : ∀ t, Same D (wire v t) (wire v (f t))
  fixed : ∀ i ∈ X, f i = i
  origin : ∀ i ∈ X, ∀ t, f t = i → t = i ∨ ∃ r ∈ R, r.length = 2 ∧ i ∈ r
  transport : ∀ {E : Domain}, Holds E v R → Holds E v S ∧ ∀ t, Same E (wire v t) (wire v (f t))
  count : ∀ i, S.flatten.count i ≤ (R.flatten.map f).count i
  size : S.flatten.length + 2 * R.length = R.flatten.length + 2 * S.length
  reduction : RowReduction R S f

theorem Lin.contract {Y P : List Nat} {R : Rows} (h : Lin X Y R P) (hv : Holds D v R) (hw : ∀ r ∈ R, 2 ≤ r.length) :
    ∃ Z S f, Contract D v X Y R Z S f := by
  by_cases hh : ∀ r ∈ R, 3 ≤ r.length
  · exact ⟨Y,R,id,⟨h.names,h.rows,by simp,h.square⟩,hv,hh,fun _ e => e,fun _ e => e,
      fun _ => Same.refl _ _,fun _ _ => rfl,fun _ _ _ e => .inl e,fun hv => ⟨hv,fun _ => Same.refl _ _⟩,
      by simp,rfl,.refl hh⟩
  obtain ⟨r,hr,hl⟩ : ∃ r ∈ R, r.length = 2 := by
    apply Classical.byContradiction
    intro hn
    exact hh fun r hr => Nat.lt_of_le_of_ne (hw r hr) (fun e => hn ⟨_,hr,e.symm⟩)
  obtain ⟨q,hq,hqr,_⟩ := (h.square.perm (List.perm_cons_erase hr)).pick
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp
    (by rw [List.length_erase_of_mem hqr,hl] : (r.erase q).length = 1)
  have he : r.Perm [q,p] := by simpa [hp] using List.perm_cons_erase hqr
  have hh := (Simplifies.refl h hv).front hr he
  have hn : q ≠ p := by
    intro e
    subst p
    obtain ⟨_,_,hm,_⟩ := hh.lin.square.cancel.pick
    contradiction
  let g (i : Nat) := if i = q then p else i
  have agree {E : Domain} (hw : Holds E v R) (t) : Same E (wire v t) (wire v (g t)) := by
    unfold g
    split
    · rename_i e; subst t; exact ((Simplifies.refl h hw).front hr he).holds.pair
    exact Same.refl _ _
  let T := (R.erase r).map (fun r => r.map g)
  have ht {E : Domain} (hw : Holds E v R) : Holds E v T :=
    (hw.subset (S := R.erase r) (fun _ => List.mem_of_mem_erase)).rename
      (f := g) (fun t _ => (agree hw t).symm)
  have hsmall (a) (hm : a ∈ T) : ∃ b ∈ R, a = b.map g := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact ⟨b,List.mem_of_mem_erase hb,rfl⟩
  have hw' (a) (hm : a ∈ T) : 2 ≤ a.length := by
    obtain ⟨b,hb,rfl⟩ := hsmall _ hm
    rw [List.length_map]
    exact hw _ hb
  obtain ⟨Z,S,f,c⟩ := (hh.lin.short_two hq hn).1.contract (ht hv) hw'
  have fix (i) (hi : i ∈ X) : g i = i :=
    ite_eq_right (fun e : i = q => h.out hq (e ▸ hi))
  have lift (i) (hi : i ∈ X) (t) (he' : g t = i) : t = i ∨ i ∈ r := by
    unfold g at he'
    split at he'
    · exact .inr (he.mem_iff.mpr (by simp [he']))
    exact .inl he'
  refine ⟨Z,S,f ∘ g,c.lin,c.holds,c.wide,fun _ e => List.mem_of_mem_erase (c.kept e),?_,
    fun i => (agree hv i).trans (c.same _),fun i hi => by simp [fix _ hi,c.fixed _ hi],
    ?_,?_,?_,?_,?_⟩
  · intro t hm
    apply c.image
    by_cases e : t = q
    · rw [e,show g q = p from ite_eq_left rfl]
      rcases List.mem_append.mp (h.rows p (List.mem_flatten.mpr
        ⟨_,hr,he.mem_iff.mpr (by simp)⟩)) with hm | hm
      · exact List.mem_append_left _ hm
      exact List.mem_append_right _ ((List.mem_erase_of_ne hn.symm).mpr hm)
    rw [show g t = t from ite_eq_right e]
    simpa [List.mem_append,List.mem_erase_of_ne e] using hm
  · intro i hi t hti
    rcases c.origin i hi (g t) hti with eq | ⟨a,hm,h2,hmem⟩
    · exact (lift _ hi _ eq).imp_right fun him => ⟨_,hr,hl,him⟩
    obtain ⟨b,hb,rfl⟩ := hsmall _ hm
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp hmem
    right
    rcases lift _ hi _ eq with rfl | hm
    · exact ⟨_,hb,by simpa using h2,hs⟩
    exact ⟨_,hr,hl,hm⟩
  · intro E he
    obtain ⟨hold,same⟩ := c.transport (ht he)
    exact ⟨hold,fun i => (agree he i).trans (same _)⟩
  · intro i
    have hc := c.count i
    unfold T at hc
    rw [flat_map_names,List.map_map] at hc
    rw [((List.perm_cons_erase hr).flatten.map _).count_eq,List.flatten_cons,List.map_append,
      List.count_append]
    exact Nat.le_trans hc (Nat.le_add_left _ _)
  · have hc : S.flatten.length + 2 * T.length = T.flatten.length + 2 * S.length := c.size
    unfold T at hc
    rw [flat_map_names,List.length_map,List.length_map] at hc
    have hperm := List.perm_cons_erase hr
    rw [hperm.length_eq,hperm.flatten.length_eq,List.length_cons,List.flatten_cons,List.length_append,hl]
    omega
  apply RowReduction.step hr hl _ _ c.reduction
  · intro i hi j hj
    simp [he.mem_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
  intro i
  by_cases e : i = q
  · exact .inr ⟨e.symm ▸ hqr,he.mem_iff.mpr (by simp [e])⟩
  exact .inl (ite_eq_right e)
termination_by R.length
decreasing_by
  rw [List.length_map,List.length_erase_of_mem hr]
  have := List.length_pos_of_mem hr
  omega

#print axioms Lin.contract

end KnuthNet
