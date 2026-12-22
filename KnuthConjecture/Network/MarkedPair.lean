import KnuthConjecture.Network.TwoMarks
import KnuthConjecture.Network.ReadOrder

set_option autoImplicit false

/-! # When an AND blocks one input of a pair -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open TableSearch

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
    {L R : List (α → Bool)} {a b f : α → Bool} {i j o k : Nat} {g : Box} {G : Program}

theorem common_gate (diff : ∀ t ∈ G, t.a ≠ t.b) (meet : ¬Apart [i,j] G) :
    ∃ t ∈ G, t.reads i ∧ t.reads j := by
  apply Classical.byContradiction
  intro no
  apply meet
  intro t ht a b
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with a|a <;> rcases b with b|b
  · exact diff _ ht (a.trans b.symm)
  · exact no ⟨_,ht,.inl a.symm,.inr b.symm⟩
  · exact no ⟨_,ht,.inr b.symm,.inl a.symm⟩
  exact diff _ ht (a.trans b.symm)

theorem Model.discriminate (m : Model D s v U f L) (h : Active D s U G v o)
    (hi : i ∈ U) (pm : L.Perm (m.label i :: R)) (hg : g ∈ G) (hr : g.reads i)
    (one : (refs G o).count i = 1) {x y : α}
    (diff : f x ≠ f y) (rest : ∀ a ∈ R, a x = a y) :
    v (m.row x) g.dst ≠ v (m.row y) g.dst := by
  have sole := sole_of_count hg hr one
  have p := ((pm.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)).cons_inv
  apply sole.change sole h.chain h.sound (m.valid _) (m.valid _)
  · intro j hj ne
    left
    apply Classical.byContradiction
    intro neq
    have e := rest _ (p.mem_iff.mpr (List.mem_map_of_mem ((List.mem_erase_of_ne neq).mpr hj)))
    obtain ⟨c,hc⟩ := m.read j hj
    exact ne (by rw [hc,hc,e])
  intro eq
  have e := h.result.agree (m.valid _) (m.valid _) eq
  obtain ⟨c,hc⟩ := m.out
  rw [hc,hc] at e
  exact diff (Bool.xor_right_inj.mp e)

theorem Lower.meet {t : Bool → β → α}
    (low : ∀ b, Lower (f ∘ t b) (pull (t b) R) k)
    (m : Model D s v U f L) (h : Active D s U G v o)
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) (pm : L.Perm (m.label i :: m.label j :: R))
    (fi : ∀ b x, m.label i (t b x) = b) (fj : ∀ b, ∃ d, ∀ x, m.label j (t b x) = d)
    (small : G.length ≤ k + (refs G o).count i + (refs G o).count j)
    (hg : g ∈ G) (hand : g.conj = true) (hr : g.reads i) :
    ∃ r ∈ G, r.reads i ∧ r.reads j := by
  apply common_gate h.different
  intro apart
  obtain ⟨u,hu⟩ := m.read i hi
  have op := h.sound g hg
  rw [Box.ok,Op,ite_eq_left hand] at op
  obtain ⟨q,r,z⟩ := op
  obtain ⟨d,hd⟩ := z.phase
  have stop : ∃ b, ∀ x, v (m.row (t b x)) g.dst = d := by
    rcases hr with rfl|rfl
    · exact ⟨xor u q,fun x => by
        simpa [wire,hu,fi] using hd _ (m.valid (t (xor u q) x))⟩
    exact ⟨xor u r,fun x => by
      simpa [wire,hu,fi] using hd _ (m.valid (t (xor u r) x))⟩
  obtain ⟨b,hb⟩ := stop
  have cost := (low b).two_marks m h.chain h.nd h.sound h.result h.live hi hj ne pm
    ⟨b,fi b⟩ (fj b)
  exact cost.2 (Nat.le_antisymm cost.1 small) apart g hg hr ⟨d,hb⟩

end KnuthNet.Restriction
