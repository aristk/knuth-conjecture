import KnuthConjecture.Network.ParallelShift

set_option autoImplicit false

/-! # Separating characters in congruences modulo three and nine -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {α : Type} {L : List α} {D G : Domain} {vals : α → Bits → Int}
    {freq : α → Bits → Bool} {modulus : Int} {weight : α → Int}

def total (vals : α → Bits → Int) (L : List α) (v : Bits) : Int :=
  (L.map (fun i => vals i v)).sum

def Consistent (G : Domain) (L : List α) (freq : α → Bits → Bool) (weight : α → Int) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, (∀ z, G z → freq i z = freq j z) → weight i = weight j

theorem total.split {A B : List α} (hp : L.Perm (A ++ B)) (v : Bits) :
    total vals L v = total vals A v + total vals B v := by
  rw [total,sum_map_perm_int145 _ hp,List.map_append,List.sum_append]
  rfl

theorem total.shift {v z : Bits} {c : Bool} (hd : D v) (hg : G z)
    (act : ∀ i ∈ L, ∀ x, D x → ∀ y, G y →
      vals i (xorDir x y) = signZ (freq i y) * vals i x)
    (hc : ∀ i ∈ L, freq i z = c) :
    total vals L (xorDir v z) = signZ c * total vals L v := by
  rw [total,total,← sum_map_mul_left_int]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [act i hi v hd z hg,hc i hi]

/-- A zero character sum stays zero if all the coefficients in each
frequency class are multiplied by the same integer. -/
theorem total.weighted {L : List α} (hm : modulus = 3 ∨ modulus = 9)
    (ha : ∀ x, D x → ∀ z, G z → D (xorDir x z))
    (act : ∀ i ∈ L, ∀ x, D x → ∀ z, G z →
      vals i (xorDir x z) = signZ (freq i z) * vals i x)
    (zero : ∀ x, D x → total vals L x % modulus = 0)
    (hw : Consistent G L freq weight) (x : Bits) (hx : D x) :
    total (fun i v => weight i * vals i v) L x % modulus = 0 := by
  by_cases neq : ∃ i ∈ L, ∃ j ∈ L, ∃ z, G z ∧ freq i z = true ∧ freq j z = false
  · obtain ⟨i,hi,j,hj,z,hz,ei,ej⟩ := neq
    let A := L.filter (fun i => freq i z)
    let B := L.filter (fun i => !freq i z)
    have hp : L.Perm (A ++ B) := (List.filter_append_perm (fun i => freq i z) L).symm
    have la : 0 < A.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hi,ei⟩)
    have lb : 0 < B.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hj,by simp [ej]⟩)
    have sa : A ⊆ L := List.filter_sublist.subset
    have sb : B ⊆ L := List.filter_sublist.subset
    have both (v) (hv : D v) : total vals A v % modulus = 0 ∧ total vals B v % modulus = 0 := by
      have e := zero v hv
      have f := zero _ (ha v hv z hz)
      rw [total.split hp] at e f
      have ea : ∀ i ∈ A, freq i z = true := fun i h => (List.mem_filter.mp h).2
      have eb : ∀ i ∈ B, freq i z = false := fun i h => by simpa using (List.mem_filter.mp h).2
      rw [total.shift hv hz (fun i h => act i (sa h)) ea,
        total.shift hv hz (fun i h => act i (sb h)) eb] at f
      simp [signZ] at f
      rcases hm with rfl | rfl <;> omega
    have ha' := total.weighted hm ha (fun i h => act i (sa h)) (fun v hv => (both v hv).1)
      (fun i h j k => hw i (sa h) j (sa k)) x hx
    have hb' := total.weighted hm ha (fun i h => act i (sb h)) (fun v hv => (both v hv).2)
      (fun i h j k => hw i (sb h) j (sb k)) x hx
    rw [total.split hp,Int.add_emod,ha',hb']
    simp
  cases L with
  | nil => simp [total]
  | cons i L =>
    have e (j) (hj : j ∈ i :: L) : weight j = weight i := by
      refine hw _ hj i List.mem_cons_self (fun z hz => ?_)
      cases ej : freq j z <;> cases ei : freq i z
      · rfl
      · exact (neq ⟨i,List.mem_cons_self,j,hj,z,hz,ei,ej⟩).elim
      · exact (neq ⟨j,hj,i,List.mem_cons_self,z,hz,ej,ei⟩).elim
      · rfl
    have v := zero x hx
    unfold total at v ⊢
    rw [List.map_congr_left (g := fun j => weight i * vals j x) (fun j hj => by dsimp; rw [e j hj]),
      sum_map_mul_left_int,Int.mul_emod,v]
    simp
termination_by L.length
decreasing_by
  · change A.length < L.length
    have := hp.length_eq
    rw [List.length_append] at this
    omega
  · change B.length < L.length
    have := hp.length_eq
    rw [List.length_append] at this
    omega

end KnuthChart
