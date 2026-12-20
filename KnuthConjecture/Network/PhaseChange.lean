import KnuthConjecture.Network.SignalPaths

set_option autoImplicit false

/-! # Charging the two positions of a pair whose active phase changes

A direct input at the common gate has the same blocking value on
both sides of the restriction. Consequently the opposite input must
have a discarded position, or moving it could not affect the answer.
-/

namespace KnuthNet

open KnuthMatrix

variable {G J : Program} {o r i j : Nat} {U X P L K : List Nat}
  {D E : Domain} {v : Values} {f : Wiring} {x y z w p q : Bits}

private theorem Op.block {s t a : Sig} {b : Bool} (h : Op D b s t a)
    (hx : D x) (hy : D y) (hz : D z) (hw : D w) (hp : D p) (hq : D q)
    (hs : s x = s y) (ht : s z ≠ s w) (hu : t z ≠ t w)
    (he : a x ≠ a y) (he' : a z ≠ a w) (h1 : s p ≠ s x) (h2 : s p = s q) : a p = a q := by
  cases b
  · have hh : Same D a (fun x => xor (s x) (t x)) := h
    apply False.elim
    apply he'
    apply hh.agree hz hw
    rw [Bool.eq_not_of_ne ht,Bool.eq_not_of_ne hu]
    simp
  obtain ⟨c,d,hc⟩ := (show ∃ c d : Bool, Same D a
    (fun x => xor c (s x) && xor d (t x)) from h)
  have hn : c ≠ s x := by
    intro eq
    apply he
    apply hc.agree hx hy
    simp [eq,← hs]
  apply hc.agree hp hq
  have eq : c = s p := (Bool.eq_not_of_ne hn).trans (Bool.eq_not_of_ne h1).symm
  simp [eq,← h2]

/-- The variation on the first side changes the second input only.
    A second test changes both inputs. On the other side the direct
    input has the opposite value and changing the second input is
    again visible at the output. -/
theorem Routing.switch (h : Routing f G J P L) (hc : Chain U G o) (hs : Sound D v G)
    (hc' : Chain X J r) (hs' : Sound E v J) (hr : f o = some r)
    (hf : Faithful E v f (refs G o)) (hd : ∀ t ∈ U, f t = some i → t = i)
    (hm : ∀ x, E x → D x) (hb : Siblings J r i j)
    (hx : E x) (hy : E y) (hz : E z) (hw : E w) (hp : D p) (hq : D q)
    (hi : ∀ t ∈ X, v x t ≠ v y t → t = j)
    (hi' : ∀ t ∈ X, v z t ≠ v w t ↔ t = i ∨ t = j)
    (hj : ∀ t ∈ U, v p t ≠ v q t → f t = some j)
    (hxy : v x r ≠ v y r) (hzw : v z r ≠ v w r) (hpq : v p o ≠ v q o)
    (hsx : v x i = v y i) (h1 : v p i ≠ v x i) (h2 : v p i = v q i)
    (hix : i ∈ X) (hjx : j ∈ X) : i ∈ P ∨ j ∈ L := by
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  apply Classical.byContradiction
  intro hl
  obtain ⟨b,hb,he,hu,hv⟩ := hb.sole
  have ha := hu.change hv hc' hs' hx hy (fun t ht h => .inr (hi t ht h)) hxy
  have ha' := hu.change hv hc' hs' hz hw (fun t ht => (hi' t ht).mp) hzw
  have hno := h.change hv hl hr hc hs hp hq hj hpq
  obtain ⟨g,hg,hg',_⟩ := h.origin b hb
  obtain ⟨hga,hgb,hgd,_⟩ := Box.of_image hg'
  rw [← hgd] at ha ha' hno
  obtain ⟨ku,kv⟩ := box_refs hg o
  have ex : ∃ t ∈ refs G o, f t = some j ∧
      Op D g.conj (wire v i) (wire v t) (wire v g.dst) := by
    rcases he with ⟨ei,ej⟩ | ⟨ei,ej⟩
    · rw [← ei] at hga
      rw [← ej] at hgb
      exact ⟨_,kv,hgb,by rw [← h.direct hc hn hd _ ku hga]; exact hs _ hg⟩
    rw [← ei] at hgb
    rw [← ej] at hga
    exact ⟨_,ku,hga,by rw [← h.direct hc hn hd _ kv hgb]; exact Op.swap (hs _ hg)⟩
  obtain ⟨t,ht,ht',hg'⟩ := ex
  have eq := hf _ ht
  rw [ht'] at eq
  have ch : v z t ≠ v w t := fun e => (hi' _ hjx).mpr (.inr rfl) (eq.symm.agree hz hw e)
  exact hno (hg'.block (hm _ hx) (hm _ hy) (hm _ hz) (hm _ hw) hp hq hsx
    ((hi' _ hix).mpr (.inl rfl)) ch ha ha' h1 h2)

theorem Payment.two (h : Payment f G J U X P L K) (hi : i ∈ U) (hj : j ∈ U)
    (h1 : i ∈ P ∨ j ∈ L) (h2 : j ∈ P ∨ i ∈ L) : 2 ≤ K.count i + K.count j := by
  have := h.charged _ hi
  have := h.charged _ hj
  simp only [← List.count_pos_iff] at h1 h2
  omega

#print axioms Routing.switch

end KnuthNet
