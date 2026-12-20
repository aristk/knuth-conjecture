import KnuthConjecture.Network.Swap
import KnuthConjecture.Network.Trace

set_option autoImplicit false

/-!
# Reversible affine systems followed by ordinary Boolean gates

A network has no repeated names between its primary inputs,
auxiliary unknowns and ordinary outputs. Repeated positions are
permitted before normalization. The price counts one unit per
input name and one per binary gate. An equation of width w costs
w minus two gates.
-/

namespace KnuthNet

open KnuthMatrix

structure Net where
  X : List Nat
  Y : List Nat
  R : Rows
  G : Program
  o : Nat
  v : Values

def Net.U (n : Net) := n.X ++ n.Y
def Net.P (n : Net) := ports n.U n.G n.o
def Net.L (n : Net) := n.R.flatten ++ n.P
def Net.d (n : Net) (i : Nat) := n.L.count i
def Net.gates (n : Net) := n.R.flatten.length - 2 * n.R.length + n.G.length
def Net.price (n : Net) := n.gates + n.X.length
def Net.linearCost (n : Net) := cost n.X n.Y n.R n.P
def Net.surplus (n : Net) := n.gates + 1 - n.X.length
def Net.port (n : Net) (i : Nat) := wire n.v i

structure Runs (D : Domain) (s : Sig) (n : Net) : Prop where
  lin : Lin n.X n.Y n.R n.P
  holds : Holds D n.v n.R
  wide : ∀ a ∈ n.R, 3 ≤ a.length
  chain : Chain n.U n.G n.o
  sound : Sound D n.v n.G
  result : Same D s (n.port n.o)

/-- Conditions reached by pruning and normalization alone. -/
structure Basic (n : Net) : Prop where
  normal : Normal n.Y n.R n.P
  used : ∀ i ∈ n.X, i ∈ n.L
  live : Live n.G n.o

structure Sources (D : Domain) (A : Sig → Prop) (n : Net) : Prop where
  input : ∀ i ∈ n.X, ∃ t, A t ∧ Same D (n.port i) t

variable {n : Net} {D E : Domain} {s t : Sig} {A : Sig → Prop}

theorem Runs.restrict (h : Runs D s n) (he : ∀ x, E x → D x) :
    Runs E s n :=
  ⟨h.lin, h.holds.restrict he, h.wide, h.chain, h.sound.restrict he, h.result.restrict he⟩

#print axioms Runs.restrict

theorem Runs.target (h : Runs D s n) (hs : Same D t s) : Runs D t n :=
  { h with result := hs.trans h.result }

#print axioms Runs.target

theorem Sources.restrict (h : Sources D A n) (he : ∀ x, E x → D x) : Sources E A n := by
  constructor
  intro i hi
  obtain ⟨a, ha, hs⟩ := h.input i hi
  exact ⟨a, ha, hs.restrict he⟩

#print axioms Sources.restrict

theorem Runs.gates (h : Runs D s n) :
    n.gates + 2 * n.R.length = n.R.flatten.length + n.G.length := by
  have := length_wide h.wide
  unfold Net.gates
  omega

#print axioms Runs.gates

theorem Runs.price (h : Runs D s n) :
    n.price + 2 * n.R.length = n.X.length + n.R.flatten.length + n.G.length := by
  have := h.gates
  unfold Net.price
  omega

#print axioms Runs.price

theorem Runs.linear (h : Runs D s n) (hp : Solvent n.Y n.R n.P) :
    n.price + n.P.length = n.linearCost + n.G.length := by
  have := h.lin.formula hp
  have := h.price
  unfold Net.linearCost
  omega

#print axioms Runs.linear

theorem Runs.beta (h : Runs D s n) (hb : Basic n) :
    n.gates + 1 = n.X.length + excess n.L n.X 1 + excess n.L n.Y 2 +
      excess (refs n.G n.o) (ids n.G) 1 := by
  have hc := h.chain.beta hb.live h.lin hb.normal.paid hb.used
  have hx {T : List Nat} (ht : ∀ i ∈ T, i ∈ n.U) (k : Nat) :
      excess (n.R.flatten ++ refs n.G n.o) T k = excess n.L T k := by
    unfold excess
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp only [Net.L, Net.P, List.count_append, count_ports (ht i hi)]
  have hg : excess (n.R.flatten ++ refs n.G n.o) (ids n.G) 1 =
      excess (refs n.G n.o) (ids n.G) 1 := by
    unfold excess
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hu : i ∉ n.R.flatten := fun hm => h.chain.sep (h.lin.rows _ hm) hi
    rw [List.count_append, List.count_eq_zero.mpr hu, Nat.zero_add]
  rw [hx (T := n.X) (fun _ hi => List.mem_append_left _ hi),
    hx (T := n.Y) (fun _ hi => List.mem_append_right _ hi), hg] at hc
  have := h.gates
  omega

#print axioms Runs.beta

theorem Runs.inputs_le (h : Runs D s n) (hb : Basic n) : n.X.length ≤ n.gates + 1 := by
  have := h.beta hb
  omega

#print axioms Runs.inputs_le

theorem Runs.surplus (h : Runs D s n) (hb : Basic n) :
    n.price + 1 = 2 * n.X.length + n.surplus := by
  have := h.inputs_le hb
  unfold Net.price Net.surplus
  omega

#print axioms Runs.surplus

theorem Runs.input_bound (h : Runs D s n) (hb : Basic n) {i : Nat} (hi : i ∈ n.X) :
    n.d i ≤ 1 + n.surplus := by
  have := h.beta hb
  have : n.d i ≤ 1 + excess n.L n.X 1 := excess_at hi
  unfold Net.surplus
  omega

#print axioms Runs.input_bound

theorem Runs.aux_bound (h : Runs D s n) (hb : Basic n) {i : Nat} (hi : i ∈ n.Y) :
    n.d i ≤ 2 + n.surplus := by
  have := h.beta hb
  have : n.d i ≤ 2 + excess n.L n.Y 2 := excess_at hi
  unfold Net.surplus
  omega

#print axioms Runs.aux_bound

theorem Net.degree (n : Net) {i : Nat} (hi : i ∈ n.U) :
    n.d i = n.R.flatten.count i + (refs n.G n.o).count i := by
  rw [Net.d, Net.L, Net.P, List.count_append, count_ports hi]

#print axioms Net.degree

end KnuthNet
