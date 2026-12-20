import KnuthConjecture.Network.Phase

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

def Op (D : Domain) (conj : Bool) (f g k : Sig) : Prop :=
  if conj then ∃ a b : Bool, Same D k (fun x => (xor a (f x)) && (xor b (g x)))
  else Same D k (fun x => xor (f x) (g x))

variable {D E : Domain} {u : Bool} {f g k f' g' k' : Sig}

theorem Op.congr (h : Op D u f g k) (hf : Same D f' f) (hg : Same D g' g)
    (hk : Same D k' k) : Op D u f' g' k' := by
  cases u <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact (hk.trans h).trans (hf.xor hg).symm
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, hc⟩ := hf.symm.phase
  obtain ⟨d, hd⟩ := hg.symm.phase
  refine ⟨xor a c, xor b d, (hk.trans hab).trans (Same.of_eq ?_)⟩
  intro x hx
  simp only [hc x hx, hd x hx, Bool.xor_assoc]

#print axioms Op.congr

theorem Op.restrict (h : Op D u f g k) (he : ∀ x, E x → D x) : Op E u f g k := by
  cases u <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h.restrict he
  obtain ⟨a, b, hab⟩ := h
  exact ⟨a, b, hab.restrict he⟩

#print axioms Op.restrict

theorem Op.swap (h : Op D u f g k) : Op D u g f k := by
  cases u <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h.trans (Same.of_eq (fun _ _ => Bool.xor_comm _ _))
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.trans (Same.of_eq (fun _ _ => Bool.and_comm _ _))⟩

#print axioms Op.swap

theorem Op.fixed_left (h : Op D u f g k) (hf : Fixed D f) : Fixed D k ∨ Same D k g := by
  obtain ⟨c, hc⟩ := hf
  cases u <;> simp only [Op, Bool.false_eq_true, ↓reduceIte] at h
  · right
    apply h.trans
    exact Same.of_phase (b := c) (fun x hx => by rw [hc x hx])
  obtain ⟨a, b, hab⟩ := h
  cases ha : xor a c with
  | false =>
    left
    apply hab.fixed
    exact ⟨false, fun x hx => by simp [hc x hx, ha]⟩
  | true =>
    right
    apply hab.trans
    exact Same.of_phase (b := b) (fun x hx => by simp [hc x hx, ha])

#print axioms Op.fixed_left

theorem Op.equal (h : Op D u f g k) (he : Same D f g) : Fixed D k ∨ Same D k f := by
  cases u with
  | false =>
    simp only [Op, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inl (h.fixed he)
  | true =>
    have h' := h.congr (Same.refl D f) he (Same.refl D k)
    simp only [Op, ↓reduceIte] at h'
    obtain ⟨a, b, hab⟩ := h'
    by_cases hba : b = a
    · right
      apply hab.trans
      exact Same.of_phase (b := a) (fun _ _ => by simp [hba])
    left
    apply hab.fixed
    refine ⟨false, fun x _ => ?_⟩
    dsimp only
    rw [Bool.eq_not_of_ne hba, Bool.xor_comm (!a) _, Bool.xor_not, Bool.xor_comm _ a]
    simp

#print axioms Op.equal

end KnuthNet
