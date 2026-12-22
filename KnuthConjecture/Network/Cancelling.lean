import KnuthConjecture.Network.RelativeShift

set_option autoImplicit false

/-! # Cancelling one of the five groups by changing one or two old signs -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {A : List Nat} {w : Bits} {P : Prop}

structure Cancelling (σ τ : State145) (A : List Nat) (j : Nat) : Prop where
  nd : A.Nodup
  sub : A ⊆ σ.Re
  real : j ∈ τ.Re
  group : ∀ i ∈ A, Same τ.Dom (coord i) (coord j)
  zero : ((A.map (term σ τ.x0)).sum + term τ τ.x0 j) % 3 = 0

theorem Grouping.cancelling {U : List Nat} {rep : Nat → Nat}
    (h : Grouping σ τ W U rep) (he : U ≠ []) : ∃ A j, Cancelling σ τ A j := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil U he
  let j := rep i
  have hr : j ∈ τ.Re := (h.rep i hi).1
  have hm := (h.extra hi).1
  have hj := h.old_name hr
  have gi := (h.rep i hi).2
  have gj := Same.refl τ.Dom (coord j)
  have ne : i ≠ j := fun e => (h.extra hi).2.1 (e ▸ hr)
  by_cases ei : (term σ τ.x0 i + term τ τ.x0 j) % 3 = 0
  · exact ⟨[i],j,by simp,by simpa,hr,by simpa,by simpa⟩
  by_cases ej : (term σ τ.x0 j + term τ τ.x0 j) % 3 = 0
  · exact ⟨[j],j,by simp,by simpa,hr,by simpa,by simpa⟩
  refine ⟨[i,j],j,by simp [ne],?_,hr,?_,?_⟩
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> assumption
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;> assumption
  have := signZ_pm (signBit σ τ.x0 i)
  have := signZ_pm (signBit σ τ.x0 j)
  have := signZ_pm (signBit τ τ.x0 j)
  simp only [term,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero] at *
  omega

namespace Cancelling

variable (h : Cancelling σ τ A j)
include h

theorem all (hi : Inst37 σ) (hv : τ.Dom v) (hw : Coherent σ τ w) (ht : Inst37 τ) :
    ((A.map (term σ (xorDir v w))).sum + term τ (xorDir v w) j) % 3 = 0 := by
  let b := xor (xor (v j) (τ.x0 j)) (w j)
  have term_eq (ρ : State145) (i) (he : xor (v i) (τ.x0 i) = xor (v j) (τ.x0 j))
      (eq : w i = w j) :
      term ρ (xorDir v w) i = signZ b * term ρ τ.x0 i := by
    unfold term signBit xorDir
    rw [← signZ_xor]
    apply congrArg
    unfold b
    rw [eq,← he]
    simp [Bool.xor_comm,Bool.xor_left_comm]
  have change (i) (e : i ∈ A) :
      term σ (xorDir v w) i = signZ b * term σ τ.x0 i :=
    term_eq σ i ((h.group i e).diff hv (base τ))
      (hw i (hi.normal.realSub i (h.sub e)) j (ht.normal.realSub _ h.real) (h.group i e))
  rw [List.map_congr_left change,sum_map_mul_left_int,term_eq τ j rfl rfl,← Int.mul_add,
    Int.mul_emod,h.zero]
  simp

theorem diff (hi : Inst37 σ) (v z : Bits) :
    let w := xorDir z A.contains
    score σ (xorDir v z) = score σ (xorDir v w) - 2 * (A.map (term σ (xorDir v w))).sum := by
  intro w
  obtain ⟨B,hb⟩ := split_subset hi.normal.Renodup h.nd h.sub
  have ds := (List.nodup_append.mp (hb.nodup_iff.mp hi.normal.Renodup)).2.2
  have rest (i) (e : i ∈ B) :
      term σ (xorDir v z) i = term σ (xorDir v w) i := by
    have ne : i ∉ A := fun u => ds i u i e rfl
    simp [w,term,signBit,xorDir,ne]
  have changed (i) (e : i ∈ A) :
      term σ (xorDir v z) i = -1 * term σ (xorDir v w) i := by
    have ht : A.contains i = true := List.contains_iff_mem.mpr e
    unfold term signBit xorDir
    change signZ (xor _ (xor _ _)) = -1 * signZ (xor _ (xor _ (xor (z i) (A.contains i))))
    rw [ht]
    rw [Bool.xor_true, Bool.xor_not, Bool.xor_not, signZ_not]
    omega
  rw [score,score,sum_map_perm_int145 _ hb,sum_map_perm_int145 (term σ (xorDir v w)) hb,
    List.map_append,List.map_append,List.sum_append,List.sum_append,List.map_congr_left rest,
    List.map_congr_left changed,sum_map_mul_left_int]
  omega

theorem remove (hi : Inst37 σ) (ht : Inst37 τ) (tr : X11.Trail P σ τ)
    (hf : Frozen σ τ W) (hv : τ.Dom v) (hc : Coherent σ τ (xorDir z A.contains)) :
    let w := xorDir z A.contains
    score σ (xorDir v z) % 3 =
      (movedBias σ τ W w + ((τ.Re.erase j).map (term τ (xorDir v w))).sum) % 3 := by
  intro w
  have he := hf.score_eq hi tr hc hv
  rw [sum_map_perm_int145 (term τ _) (List.perm_cons_erase h.real),
    List.map_cons,List.sum_cons] at he
  have := h.all hi hv hc ht
  rw [h.diff hi v z]
  unfold w
  omega

end Cancelling

end KnuthChart
