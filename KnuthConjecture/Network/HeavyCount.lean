import KnuthConjecture.Network.HeavyMarks
import KnuthConjecture.Network.SixCenter

set_option autoImplicit false

/-! # The two sections require disjoint sets of gates -/

namespace KnuthNet.Heavy

open KnuthMatrix KnuthChart KnuthEquality Restriction TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o q : Nat} {p : Bool} {L : List (Quint → Bool)}
variable {E : Domain} {t : Sig} {g : Box}

open Degree

theorem affine (i : Quint → Bool) (m : i ∈ six false) (x y : Bits) :
    i (word (xorDir x y)) = xor (i (word x)) (i (word y)) := by
  rcases List.mem_cons.mp m with rfl|e
  · have eq (z : Bits) : Restriction.extra false (word z) =
        parityOver [0,1,2,3,4] z := by
      change xor false (parityOver [0,1,2,3,4] z) = _
      rw [Bool.false_xor]
    rw [eq,eq,eq]
    exact parityOver_xor _ _ _
  simp [quint,pull,quad] at e
  rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Slice.ands (h : Slice E t v U G o q)
    (m : Model E t v (U.erase q) outside L) (sub : L ⊆ six false) :
    4 ≤ (G.filter (both q)).length := by
  let ρ := m.row ∘ word
  let F := sample ρ (fun _ => false) axes
  have par : Parity E F := sample_parity (fun _ => m.valid _)
  have blind : Blind F v U axes.length := by
    apply sample_blind
    intro z _ i hi
    by_cases e : i = q
    · subst i
      obtain ⟨p,hp⟩ := h.fixed
      refine ⟨false,fun y => ?_⟩
      change wire v q (ρ _) = xor false (wire v q (ρ y))
      simp only [ρ,Function.comp_apply]
      rw [hp _ (m.valid _),hp _ (m.valid _),Bool.false_xor]
    have mem := h.nd.mem_erase_iff.mpr ⟨e,hi⟩
    obtain ⟨p,hp⟩ := m.read _ mem
    have lin := affine _ (sub (m.perm.symm.subset (List.mem_map_of_mem mem)))
    refine ⟨m.label i (word z),fun y => ?_⟩
    simp only [ρ,Function.comp_apply,hp,lin,Bool.xor_left_comm (m.label i (word z)),
      Bool.xor_comm (m.label i (word z))]
  have ok (g) (_ : g ∈ G) (hg : g.conj = true) (off' : both q g = false) : Static E v g := by
    by_cases m : g.a = q
    · left;rw [m];exact h.fixed
    have e : g.b = q := by simpa [both,hg,off,m] using off'
    right;rw [e];exact h.fixed
  apply Nat.le_of_not_gt
  intro sm
  have e := blind.useful par h.chain h.sound h.result _ ok
    (by change _ < 5;omega)
  obtain ⟨p,hp⟩ := m.out
  unfold F at e
  rw [sample_eval (ρ := ρ) (f := outside ∘ word) (b := p)
    (fun z => hp _) (by simp [axes]),fifth] at e
  contradiction

theorem clash (h : Slice D s v U G o q) (e : Slice E t v U G o q)
    (u : Model D s v (U.erase q) (checkSix p false) quint)
    (w : Model E t v (U.erase q) outside L) (sub : L ⊆ six false) : False := by
  have len := u.perm.length_eq
  rw [List.length_map,List.length_erase_of_mem h.mem,show quint.length = 5 from rfl] at len
  cases p
  · have := h.compare u
    have := e.ands w sub
    have := partition G q
    have := h.spend (u.varies change_corners)
    have := h.price
    omega
  have := h.charge u center_free
  omega

theorem full (h : Slice D s v U G o q)
    (u : Model D s v (U.erase q) (checkSix p false) (six p)) : False := by
  have len := u.perm.length_eq
  rw [List.length_map,List.length_erase_of_mem h.mem,show (six p).length = 6 from rfl] at len
  have low : Restriction.Lower (checkSix p false) (six p) 7 := by
    cases p
    · exact equal_six
    exact center_full
  have := h.charge u low
  omega

#print axioms clash

end KnuthNet.Heavy
