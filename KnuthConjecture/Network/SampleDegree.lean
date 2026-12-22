import KnuthConjecture.Network.AndDegree

set_option autoImplicit false

/-! # Algebraic degree on parametrized rows -/

namespace KnuthNet.Degree

open KnuthMatrix KnuthChart

variable {D : Domain} {v : Values} {U : List Nat} {ρ : Bits → Bits} {Z : List Bits} {x : Bits}

def sample (ρ : Bits → Bits) (x : Bits) (Z : List Bits) (s : Sig) :=
  test x Z (s ∘ ρ)

theorem sample_parity (sub : ∀ t, D (ρ t)) : Parity D (sample ρ x Z) := by
  induction Z generalizing ρ D with
  | nil => exact ⟨fun h => h _ (sub x),fun _ _ => rfl⟩
  | cons z Z ih =>
    have p : Parity (fun _ => True) (test x Z) :=
      ih (ρ := id) (fun _ => trivial)
    constructor
    · intro s t e
      apply p.congr
      intro y _
      simp [delta,e _ (sub _)]
    intro s t
    unfold sample
    rw [test,test,test,← p.add]
    exact p.congr fun _ _ => xor_exchange _ _ _ _

theorem sample_blind
    (lin : ∀ z ∈ Z, ∀ i ∈ U, ∃ p, ∀ y, v (ρ (xorDir y z)) i = xor p (v (ρ y) i)) :
    Blind (sample ρ x Z) v U Z.length := by
  induction Z with
  | nil => intro L _ h; contradiction
  | cons z Z ih =>
    have low := ih (fun _ hm => lin _ (List.mem_cons_of_mem _ hm))
    have p : Parity (fun _ => True) (test x Z) :=
      sample_parity (ρ := id) (fun _ => trivial)
    let w : Values := fun y => v (ρ (xorDir y z))
    have sub : Blind (test x Z) (v ∘ ρ) U Z.length := low
    intro L hl len
    have e := sub.translate (w := w) p (fun i m => by
      obtain ⟨b,hb⟩ := lin z List.mem_cons_self i m
      exact Same.of_phase (b := b) fun _ _ => hb _) hl
      (by rw [List.length_cons] at len;omega)
    change test x Z (fun y => xor (monomial (v ∘ ρ) L y) (monomial w L y)) = false
    rw [p.add,e,Bool.xor_self]

theorem sample_eval {f s : Sig} {b : Bool} (h : ∀ t, s (ρ t) = xor b (f t)) (ne : Z ≠ []) :
    sample ρ x Z s = test x Z f := by
  cases Z with
  | nil => contradiction
  | cons z Z =>
    change test x Z (delta z (s ∘ ρ)) = test x Z (delta z f)
    congr 1
    funext y
    simp only [delta,Function.comp_apply,h]
    rw [xor_exchange, Bool.xor_self,Bool.false_xor]

#print axioms sample_blind

end KnuthNet.Degree
