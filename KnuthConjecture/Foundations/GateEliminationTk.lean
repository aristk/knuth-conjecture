import KnuthConjecture.Foundations.GateEliminationCascade
import KnuthConjecture.Foundations.GateEliminationFunctional

/-- **Converse of `WFFrom_get`** (`GateEliminationRewire.lean`): if
    every position's own `lhs`/`rhs` satisfy `wireRefOk` relative to
    ITS position, the whole circuit is well-formed. Lets `WFFrom` be
    established position-by-position, exactly the shape `hoistGate`'s
    reshuffled layout needs (no simple structural recursion on the
    list matches its take/drop/map definition). -/
theorem WFFrom_of_forall_get (off : Nat) (c : Circuit)
    (h : ∀ k (hk : k < c.length), wireRefOk (off + k) (c.get ⟨k, hk⟩).lhs ∧
           wireRefOk (off + k) (c.get ⟨k, hk⟩).rhs) :
    WFFrom off c := by
  induction c generalizing off with
  | nil => trivial
  | cons gd rest ih =>
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    refine ⟨h0.1, h0.2, ih (off + 1) ?_⟩
    intro k hk
    have hk' : k + 1 < (gd :: rest).length := by simpa using hk
    have := h (k + 1) hk'
    simpa [show off + (k + 1) = off + 1 + k from by omega] using this
