import KnuthConjecture.Network.EvenWeb

set_option autoImplicit false

/-! # In a minimal counterexample, every leaf changes the parity -/

namespace KnuthNet.Agreement

open KnuthMatrix

structure Core (C : List Rule) (U : List Nat) (f : Sig) : Prop extends Bad C U f where
  minimal : Minimal C U

variable {C T : List Rule} {r s : Rule} {U V : List Nat} {f : Sig}
    {i j a b c : Nat} {p q : Bool} {z : Bits}

def flip (z : Bits) (i : Nat) : Bits := set z i (!z i)

def unit (i : Nat) : Bits := set (fun _ => false) i true

theorem Even.flip (h : Even f) (z : Bits) (i : Nat) :
    f (Agreement.flip z i) = xor (f z) (f (unit i)) := by
  rw [← h.add]
  congr 1
  funext j
  by_cases e : j = i <;> simp [Agreement.flip,unit,set,e]

theorem Even.set (h : Even f) (e : f (unit i) = false) (z : Bits) (b : Bool) :
    f (Agreement.set z i b) = f z := by
  by_cases eq : b = z i
  · have same : Agreement.set z i b = z := by
      funext j
      by_cases k : j = i <;> simp [Agreement.set,eq,k]
    rw [same]
  rw [Bool.eq_not_of_ne eq]
  exact (h.flip _ _).trans (by rw [e,Bool.xor_false])

theorem member_elsewhere (nd : U.Nodup) {L : List Nat} (lt : L.length < U.length) :
    ∃ i ∈ U, i ∉ L := by
  exact Classical.byContradiction (fun h => (Nat.not_lt.mpr
    (nodup_length_le145 _ _ nd fun i hi => Classical.byContradiction
      fun e => h ⟨i,hi,e⟩)) lt)

theorem Core.web (h : Core C U f) : Web C U := by
  refine ⟨h.nd,h.cover,?_⟩
  intro r m
  cases r with
  | copy i j => exact (h.contract h.minimal m (i := i) (j := j) rfl (fun _ e => e)).elim
  | imp i j =>
    apply (h.contract h.minimal m (i := i) (j := j) rfl _).elim
    intro x e
    rw [Rule.ok,e]
    cases x j <;> simp
  | meet => exact ⟨_,_,_,_,rfl⟩

theorem Core.five (h : Core C U f) : C.length ≤ 5 := by
  have hh (r) (m : r ∈ C) : triple r = true := by
    obtain ⟨_,_,_,_,rfl⟩ := h.web.shape _ m
    rfl
  simpa only [List.filter_eq_self.mpr hh] using h.few

theorem Core.live (h : Core C U f) : U ⊆ C.flatMap names := by
  intro i hi
  apply Classical.byContradiction
  intro gone
  have parity : f (unit i) = true := by
    apply (show ∀ x : Bool, (x = false → False) → x = true by simp)
    intro no
    obtain ⟨j,hj,ne⟩ := member_elsewhere h.nd (L := [i]) (by have := h.size; simp;omega)
    have := h.rigid _ ((constant C false).set gone true) no i hi j hj
    simp [set,show j ≠ i by simpa using ne] at this
  have k : Rigid C (U.erase i) := by
    intro z hz a ha b hb
    by_cases v : f z = false
    · exact h.rigid _ hz v a (List.erase_subset ha) b (List.erase_subset hb)
    have odd : f (flip z i) = false := by rw [h.even.flip,parity];simpa using v
    have := h.rigid _ (hz.set gone _) odd a (List.erase_subset ha) b (List.erase_subset hb)
    simpa [set,show a ≠ i from fun e => h.nd.not_mem_erase (e ▸ ha),
      show b ≠ i from fun e => h.nd.not_mem_erase (e ▸ hb)] using this
  have l := (k.cost (h.nd.erase i)).1
  rw [List.length_erase_of_mem hi] at l
  have := h.short
  omega

theorem Core.degree (h : Core C U f) :
    5 ≤ (leaves C U).length ∧ (leaves C U).Nodup := by
  have := h.web.many h.live
  have l := h.short
  rw [h.web.length] at l
  exact ⟨by omega,h.nd.filter _⟩

theorem Core.odd (h : Core C U f) (hi : i ∈ U) (low : uses C i = 1) :
    f (unit i) = true := by
  apply (show ∀ x : Bool, (x = false → False) → x = true by simp)
  intro e
  obtain ⟨r,m,hit⟩ := List.mem_flatMap.mp (h.live hi)
  obtain ⟨k,free⟩ := unique low m hit
  rcases leaf k with ⟨w,ok⟩|⟨solve,_⟩
  · have hp : Holds C (set (fun _ => w) i (!w)) := by
      intro t ht
      rcases List.mem_cons.mp ((List.perm_cons_erase m).mem_iff.mp ht) with rfl|u
      · exact ok
      exact (constant _ w).set free _ _ u
    have even := (h.even.set e (fun _ => w) (!w)).trans (h.even.const w)
    obtain ⟨j,hj,ne⟩ := member_elsewhere h.nd (L := [i]) (by have := h.size;simp;omega)
    have := h.rigid _ hp even i hi j hj
    simp [set,show j ≠ i by simpa using ne] at this
  have w := h.web.drop free
  have small : Bad (C.erase r) (U.erase i) f := by
    refine ⟨w.nd,w.cover,h.even,?_,?_,?_⟩
    · intro z hz he a ha b hb
      obtain ⟨p,hp⟩ := solve z
      have all : Holds C (set z i p) := by
        intro t ht
        rcases List.mem_cons.mp ((List.perm_cons_erase m).mem_iff.mp ht) with rfl|u
        · exact hp
        exact hz.set free _ _ u
      have := h.rigid _ all ((h.even.set e z p).trans he) _
        (List.erase_subset ha) _ (List.erase_subset hb)
      simpa [set,show a ≠ i from fun e => h.nd.not_mem_erase (e ▸ ha),
        show b ≠ i from fun e => h.nd.not_mem_erase (e ▸ hb)] using this
    · have l := h.short
      rw [h.web.length] at l
      rw [w.length,List.length_erase_of_mem m,List.length_erase_of_mem hi]
      have := List.length_pos_of_mem m
      omega
    exact Nat.le_trans (List.erase_sublist.filter _).length_le h.few
  have := h.minimal small
  rw [List.length_erase_of_mem m,List.length_erase_of_mem hi] at this
  have := h.size
  omega

end KnuthNet.Agreement
