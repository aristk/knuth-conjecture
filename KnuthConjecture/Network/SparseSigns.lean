import KnuthConjecture.Network.SignVariation

set_option autoImplicit false

/-! # A sum of fewer than twice the rank many signs cannot be constant

Unlike the original coordinates, the signs on an affine face can
coincide or become constant. At least one basis character still
occurs exactly once. -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {W : List Nat}

theorem sparse_vary (hi : Inst11 σ) (hn : W.Nodup)
    (span : ∀ z, Shift σ z → (∀ t ∈ W, z t = false) → z = fun _ => false)
    (hl : W.length < 2 * σ.Fp.length) (s : Bits) (c : Int) :
    ∃ x, σ.Dom x ∧ (W.map (signed s x)).sum % 3 ≠ c % 3 := by
  obtain ⟨F,dir,chart,hs,len,sub⟩ := basis_in hi span
  have shift (p) (hp : p ∈ F) : Shift σ (dir p) := by
    apply (hs _ _).mp
    have he : pt145 F dir (fun _ => false) (fun k => decide (k = p)) = dir p := by
      funext i
      rw [pt145,Bool.false_xor,lin145_unit _ _ chart.nodup _ _ hp]
    rw [← he]
    exact pt145_mem _ _ _ _
  have one (p) (hp : p ∈ F) : dir p p = true := (chart.coordinate p hp _ hp).trans
    (unitDir_self _)
  have diff (p) (hp : p ∈ F) (q) (hq : q ∈ F) (hn : p ≠ q) :
      dir p q = false := (chart.coordinate p hp _ hq).trans (unitDir_ne _ _ hn)
  have ex : ∃ p ∈ F, ∀ j ∈ W, j ≠ p → ∃ z, Shift σ z ∧ z p ≠ z j := by
    apply Classical.byContradiction
    intro he
    have dup (p) : ∃ j, p ∈ F → j ∈ W ∧ j ∉ F ∧ ∀ z, Shift σ z → z p = z j := by
      by_cases hp : p ∈ F
      · obtain ⟨j,hj,hne,eq⟩ : ∃ j ∈ W, j ≠ p ∧ ∀ z, Shift σ z → z p = z j := by
          apply Classical.byContradiction
          intro h
          apply he
          refine ⟨p,hp,fun j hj hne => ?_⟩
          apply Classical.byContradiction
          exact fun e => h ⟨_,hj,hne,fun z hz => Classical.byContradiction fun d => e ⟨_,hz,d⟩⟩
        refine ⟨j,fun _ => ⟨hj,?_,eq⟩⟩
        intro hm
        have := eq _ (shift _ hp)
        rw [one _ hp,diff _ hp _ hm hne.symm] at this
        contradiction
      exact ⟨p,fun e => (hp e).elim⟩
    let f p := Classical.choose (dup p)
    have hf (p) (hp : p ∈ F) : f p ∈ W ∧ f p ∉ F ∧ ∀ z, Shift σ z → z p = z (f p) :=
      Classical.choose_spec (dup p) hp
    have nd : (F ++ F.map f).Nodup := by
      refine List.nodup_append.mpr ⟨chart.nodup,nodup_map_on145 f F chart.nodup ?_,?_⟩
      · intro p hp q hq eq
        apply Classical.byContradiction
        intro ne
        have a := (hf _ hp).2.2 _ (shift _ hp)
        have b := (hf _ hq).2.2 _ (shift _ hp)
        rw [eq,one _ hp] at a
        rw [diff _ hp _ hq ne,← a] at b
        contradiction
      rintro p hp t ht rfl
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      exact (hf _ hq).2.1 hp
    have := nodup_length_le145 _ W nd (by
      intro i hm
      rcases List.mem_append.mp hm with hm | hm
      · exact sub hm
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      exact (hf _ hq).1)
    rw [List.length_append,List.length_map] at this
    omega
  obtain ⟨p,hp,unique⟩ := ex
  obtain ⟨x,hx,he⟩ := singleton_vary (i := p) (W := W.erase p)
    ⟨_,shift _ hp,one _ hp⟩ (fun j hj => unique _ (List.mem_of_mem_erase hj)
      (hn.mem_erase_iff.mp hj).1) s c
  rw [← sum_map_perm_int145 _ (List.perm_cons_erase (sub hp))] at he
  exact ⟨_,hx,he⟩

#print axioms sparse_vary

end KnuthChart
