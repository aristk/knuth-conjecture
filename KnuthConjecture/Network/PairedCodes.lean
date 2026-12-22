import KnuthConjecture.Network.PairedTrace
import KnuthConjecture.Network.SymbolicCodes

set_option autoImplicit false

/-! # Checking the paired AND outputs against both quartet tests -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

def comparisonAnd (l r : Bool) : SignalCode :=
  fun d _ i _ q => xor l (xor d q) && xor r (xor d i)

def comparisonXor (s : Bool) : SignalCode :=
  fun d _ i _ q => xor (d && s) (xor q i)

def lastBit : SignalCode := fun _ _ _ j _ => j

def joinCodes (l r : Bool) (F G : SignalCode) : SignalCode :=
  fun d u i j q => xor l (F d u i j q) && xor r (G d u i j q)

instance (F G : SignalCode) : Decidable (TestsBoth F G) := by
  unfold TestsBoth
  infer_instance

/-- The first signal vanishes at q = a ⊕ t. If the second vanishes
    there at a fixed j, the edge in i forces j = a and forces the
    second quartet to have even parity. In either phase, on every
    sensitive j-edge the outer gate must transmit. -/
private theorem transmits {a b j : Bool} {G : SignalCode} (gate : Bool → Bool → Bool → Bool)
    (test : TestsBoth (comparisonAnd a b) G)
    (off : ∀ t u i, G t u i j (xor t a) = false)
    (stop : ∀ t u i y q, gate t i q = false → G t u i y q = false) :
    ∀ t i q, xor i q = !t → gate t i q = true := by
  obtain ⟨on, d, shut⟩ := test
  have corner (t s : Bool) (h : Distinguishes s (onCube (comparisonAnd a b) t s)
      (onCube G t s)) : xor j (xor t a) ≠ s := by
    intro eq
    apply h.left eq
    · simp [onCube, comparisonAnd]
    exact (off _ _ _).trans (off _ _ _).symm
  have je : j = a := by
    apply Classical.byContradiction
    intro ne
    exact corner false true on (by simpa using bne_iff_ne.mpr ne)
  have parity : d = false := by
    rw [← Bool.not_eq_true]
    intro eq
    exact corner true d shut (by simp [je, eq])
  subst d
  intro t i q eq
  have h : Distinguishes (!t) (onCube (comparisonAnd a b) t (!t)) (onCube G t (!t)) := by
    cases t
    · exact on
    exact shut
  rw [← Bool.not_eq_false]
  intro block
  exact h.middle eq rfl ((stop _ _ _ _ _ block).trans (stop _ _ _ _ _ block).symm)

/-- In one of the two phases an AND of the two literals must change
    on a sensitive edge. The outer control cannot always be open. -/
private theorem no_outer_and {a b j c d l : Bool} {G : SignalCode}
    (test : TestsBoth (comparisonAnd a b) G)
    (off : ∀ t u i, G t u i j (xor t a) = false)
    (stop : ∀ t u i y q, xor l (comparisonAnd c d t u i y q) = false →
      G t u i y q = false) : False := by
  have open' := transmits (fun t i q => xor l (comparisonAnd c d t false i false q))
    test off (fun _ _ _ _ _ e => stop _ _ _ _ _ e)
  have all (x y : Bool) : xor l (xor c y && xor d x) = true := by
    by_cases h : x = y
    · subst y
      simpa [comparisonAnd] using open' true (!x) (!x) (by simp)
    simpa [comparisonAnd] using open' false x y (bne_iff_ne.mpr h)
  have left := all d c
  have right := all (!d) (!c)
  simp at left
  simp [left] at right

theorem TestsBoth.no_and_pair (a b c d l r : Bool) :
    ¬TestsBoth (comparisonAnd a b) (joinCodes l r (comparisonAnd c d) lastBit) := by
  intro test
  apply no_outer_and (c := c) (d := d) (l := l) (j := r) test
  · intro t u i
    simp [joinCodes, lastBit]
  intro t u i y q h
  simp [joinCodes, h]

theorem TestsBoth.no_and_split (a b c d l r s t : Bool) :
    ¬TestsBoth (comparisonAnd a b)
      (joinCodes l r (comparisonAnd c d) (joinCodes s t (comparisonAnd a b) lastBit)) := by
  intro test
  have on : s = true := by
    rw [← Bool.not_eq_false]
    intro e
    exact test.1.middle (i := !a) (q := a) (by simp) rfl
      (by simp [onCube, joinCodes, comparisonAnd, e])
  apply no_outer_and (c := c) (d := d) (l := l) (j := xor t r) test
  · intro x u i
    simp [joinCodes, lastBit, comparisonAnd, on]
  intro x u i y q h
  simp [joinCodes, h]

theorem TestsBoth.mixed (a b s l r : Bool)
    (h : TestsBoth (comparisonAnd a b) (joinCodes l r (comparisonXor s) lastBit)) :
    s = true := by
  have open' := transmits (j := r) (fun x i q => xor l (comparisonXor s x false i false q))
    h (by intros; simp [joinCodes, lastBit]) (by
      intro x u i y q e
      simp only [comparisonXor] at e
      simp only [joinCodes, comparisonXor, e, Bool.false_and])
  have on := open' false false true rfl
  have shut := open' true false false rfl
  simp [comparisonXor] at on
  simpa [comparisonXor, on] using shut

def evaluates (σ : State145) (n : Net) (a : Nat → Nat) (i j : Nat) (b : Bool)
    (u x y z e : Nat) (F : SignalCode) : Prop :=
  Same σ.Dom (n.port e) (fun v =>
    F (difference a i j b v) (signBit σ v u) (signBit σ v x) (signBit σ v y) (signBit σ v z))


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem combined {F G : SignalCode} (hc : C ∈ n.G) (im : C.image (merged f i j) = some A)
    (ac : A.conj = true) (ce : C.reads e) (cl : C.reads α) (ne : e ≠ α)
    (hv : evaluates σ n a i j b u (a y) (a z') (a x) e F)
    (hw : evaluates σ n a i j b u (a y) (a z') (a x) α G) :
    ∃ l r, encodes σ n a i j b u (a y) (a z') (a x) A (joinCodes l r F G) := by
  obtain ⟨_,_,ed,ec⟩ := Box.of_image im
  obtain ⟨l,r,he⟩ := Box.on_signals (h.fit.run.sound _ hc) (ec.trans ac) ce cl ne hv hw
  refine ⟨l,r,?_⟩
  unfold encodes
  rw [← ed]
  exact he

theorem read_middle (corr : TwoCorrections n q r x y) (ha : A ∈ k.G)
    (hc : C ∈ n.G) (im : C.image (merged f i j) = some B) (ba : B.reads A.dst) :
    C.reads A.dst ∧ merged f i j A.dst = some A.dst := by
  obtain ⟨l,cl,el⟩ := Box.reads.preimage im ba
  obtain rfl' := h.same_internal corr ha (h.fit.run.chain.cover _ (cl.refs hc _)) el
  subst l
  exact ⟨cl,el⟩

end PairTrace

end KnuthNet
