import KnuthConjecture.Network.Moments

set_option autoImplicit false

/-! # Cancellation of the sign sums at an AND gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {f g k s t : Sig} {z : Bits} {b c : Bool}

def Moves (σ : State145) (z : Bits) (f : Sig) (b : Bool) :=
  ∀ x, σ.Dom x → xor (f x) (f (xorDir x z)) = b

theorem Moves.const (σ : State145) (z : Bits) : Moves σ z (fun _ => false) false :=
  fun _ _ => rfl

theorem Moves.cancel (h : Moves σ z s true) (hz : Shift σ z) : Cancels σ s :=
  Cancels.flip hz (fun _ hx => bne_iff_ne.mp (h _ hx))

theorem Moves.mix (h : Moves σ z f b) (h' : Moves σ z g c) :
    Moves σ z (mix f g) (xor b c) := by
  intro x hx
  rw [KnuthNet.mix,KnuthNet.mix,xor_exchange,h x hx,h' x hx]

theorem Moves.same (h : Moves σ z f b) (hz : Shift σ z) (he : Same σ.Dom g f) :
    Moves σ z g b := fun _ hx => (he.diff hx (dom_translate hx hz)).trans (h _ hx)

theorem Moves.op (h : Moves σ z f false) (h' : Moves σ z g false)
    (hz : Shift σ z) (hk : Op σ.Dom b f g k) : Moves σ z k false := by
  cases b
  · exact (h.mix h').same hz hk
  obtain ⟨_,_,he⟩ := hk
  intro x hx
  rw [he.agree hx (dom_translate hx hz) (by rw [bxor_false145 (h x hx),bxor_false145 (h' x hx)]),
    Bool.xor_self]

private theorem and_four (a b x y z : Bool) :
    2 * signZ (xor ((xor a x) && (xor b y)) z) =
      signZ z + signZ a * signZ (xor x z) + signZ b * signZ (xor y z) +
        (-(signZ a * signZ b)) * signZ (xor x (xor y z)) := by
  revert a b x y z
  decide

/-- If the second input and the product have vanishing coefficients,
    vanishing at the output is equivalent to vanishing of the one
    remaining term, as soon as the other is known to vanish. -/
theorem Op.cancel (h : Op σ.Dom true f g k)
    (hu : Cancels σ (mix g t)) (hv : Cancels σ (mix f (mix g t))) :
    (Cancels σ (mix f t) → (Cancels σ (mix k t) ↔ Cancels σ t)) ∧
    (Cancels σ t → (Cancels σ (mix k t) ↔ Cancels σ (mix f t))) := by
  obtain ⟨a,b,he⟩ := h
  let l : Sig := fun x => (xor a (f x)) && (xor b (g x))
  have hs : Same σ.Dom (mix k t) (mix l t) := he.xor (Same.refl _ _)
  have heq : 2 * amplitude σ (mix l t) =
      amplitude σ t + signZ a * amplitude σ (mix f t) + signZ b * amplitude σ (mix g t) +
        (-(signZ a * signZ b)) * amplitude σ (mix f (mix g t)) := by
    unfold amplitude
    simp only [← sum_map_mul_left_int,← sum_map_add_int]
    apply congrArg
    apply List.map_congr_left
    intro x _
    exact and_four a b _ _ _
  rw [hs.cancel]
  unfold Cancels at *
  rcases signZ_pm a with ha | ha <;> rcases signZ_pm b with hb | hb <;>
    simp [ha,hb] at heq <;> omega

theorem Op.uniform (h : Op σ.Dom true f g k)
    (hf : Cancels σ f) (hg : Cancels σ g) (hm : Cancels σ (mix f g)) :
    ¬ Cancels σ k := by
  have ht (s : Sig) : mix s (fun _ => false) = s := by funext x;simp [mix]
  have hh := h.cancel (t := fun _ => false) (by rw [ht]; exact hg)
    (by rw [ht]; exact hm)
  simp only [ht] at hh
  exact mt (hh.1 hf).mp (not_cancel_const σ)

#print axioms Op.cancel
#print axioms Op.uniform

end KnuthNet
