import KnuthConjecture.Network.PairedTrace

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

theorem TestsBoth.no_and_pair (a b c d l r : Bool) :
    ¬TestsBoth (comparisonAnd a b) (joinCodes l r (comparisonAnd c d) lastBit) := by
  revert a b c d l r
  decide +kernel

theorem TestsBoth.no_and_split (a b c d l r s t : Bool) :
    ¬TestsBoth (comparisonAnd a b)
      (joinCodes l r (comparisonAnd c d) (joinCodes s t (comparisonAnd a b) lastBit)) := by
  revert a b c d l r s t
  decide +kernel

theorem TestsBoth.mixed (a b s l r : Bool)
    (h : TestsBoth (comparisonAnd a b) (joinCodes l r (comparisonXor s) lastBit)) :
    s = true := by
  revert a b s l r
  decide +kernel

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
