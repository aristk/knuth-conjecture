import KnuthConjecture.Network.QuietCore

set_option autoImplicit false

/-! # The remaining occurrence of the cancelled bit must feed a private XOR -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

namespace QuietCore
variable (h : QuietCore σ n a q i j r p b g T w H L f o)
include h

local notation "D" => Opp σ (a i) (a j) b
local notation "N" => n.coreNet q r g T H
local notation "J₀" => n.quiet q r H f o

theorem flip_pair : QuietCore σ n a q j i r p b g T w H L f o := by
  have eq : Opp σ (a j) (a i) b = D := by funext l;simp [Opp,xor11,Bool.xor_comm]
  exact ⟨h.toTwoCore.flip_pair,by rw [eq];exact h.faithful,h.action,h.head,h.tail,h.identity,h.survive,h.output,
    by rw [eq];exact h.quiet,h.length⟩

theorem fee' : (J₀).price + L.length + 5 ≤ n.price := by
  have := h.fee
  have := h.length
  simp only [Net.price,Net.gates,Net.quiet,Net.coreNet,List.length_cons] at *
  omega

theorem clear (a) (ha : a ∈ H) : blocked f a = false := by
  have ne := h.survive _ (mem_ids.mpr ⟨_,ha,rfl⟩)
  cases e : f a.dst
  · contradiction
  simp [blocked,e]

theorem living : Live (rewrite f H) o :=
  h.core.live_rewrite h.live h.action h.clear h.output

theorem original (l) (hl : l ∈ g.dst :: T.dst :: n.U) (he : f l = some x) : l = x := by
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [h.head] at he;contradiction
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [h.tail] at he;contradiction
  exact Option.some.inj ((h.identity _ hl).symm.trans he)

theorem port (hx : x ∈ n.U) : x ∈ refs (rewrite f H) o ↔ x ∈ refs H n.o := by
  refine ⟨fun e => ?_,fun e => h.core.keep h.live h.action h.clear h.output e
    (by simp [hx]) (h.identity _ hx)⟩
  apply Classical.byContradiction
  intro hn
  have he := h.core.preimage h.action (i := x) (fun _ hm => h.original _ hm)
    (fun _ ha _ _ _ hr => (hn (hr.refs ha _)).elim)
  have := count_rewrite h.output (i := x) (fun _ e => he _ (h.core.cover _ e))
  rw [List.count_eq_zero.mpr hn] at this
  exact (List.count_eq_zero.mp (Nat.eq_zero_of_le_zero this)) e

theorem primary (hx : x ∈ n.X) : x ∈ (J₀).L ↔ x ∈ (N).L := by
  simp only [Net.L,Net.P,Net.U,Net.coreNet,Net.quiet,List.mem_append,mem_ports,
    h.port (List.mem_append_left _ hx),hx,List.mem_cons,or_true,and_true,true_or]

theorem one (hj : n.d j = 1) : j ∉ (J₀).L ∧ L.length + (N).d i = 1 := by
  have := h.flip_pair.position
  have := h.budget
  exact ⟨mt (h.primary h.right).mp (List.count_eq_zero.mp (show (N).d j = 0 by omega)),by omega⟩

end QuietCore

def Net.forget (n : Net) (j : Nat) := {n with X := n.X.erase j}

def Net.omitPair (n : Net) (i j : Nat) := (n.X.erase j).erase i

theorem Net.member_pair (h : n.X.Nodup) :
    x ∈ n.omitPair i j ↔ x ∈ n.X ∧ x ≠ i ∧ x ≠ j := by
  simp only [Net.omitPair,(h.erase _).mem_erase_iff,h.mem_erase_iff]
  grind

theorem Net.pair_length (hi : i ∈ n.X) (hj : j ∈ n.X) (hne : i ≠ j) :
    (n.omitPair i j).length + 2 = n.X.length := by
  have := (List.perm_cons_erase hj).length_eq
  have := (List.perm_cons_erase ((List.mem_erase_of_ne hne).mpr hi)).length_eq
  simp only [List.length_cons] at *
  unfold Net.omitPair
  omega


namespace QuietCore
variable (h : QuietCore σ n a q i j r p b g T w H L f o)
include h

local notation "D" => Opp σ (a i) (a j) b
local notation "N" => n.coreNet q r g T H
local notation "J₀" => n.quiet q r H f o

local notation "J₁" => Net.forget J₀ j

theorem must (hm : Runs D (target σ) m) (hx : m.X = n.omitPair i j)
    (hv : ∀ t ∈ m.X, ∀ v, D v → m.v v t = n.v v t) :
    (J₀).gates + L.length ≤ m.gates + 1 := by
  have := (h.due hm (fun _ e => (Net.member_pair h.fit.run.lin.inputs).mp (hx ▸ e)) hv).1
  have := h.fee'
  have := Net.pair_length h.left h.right h.toRowPair.ne
  simp only [Net.price,hx,Net.quiet] at *
  omega

theorem reduced (hj : n.d j = 1) : Runs D (target σ) J₁ :=
  h.quiet.erase_input h.right (h.one hj).1

theorem selects : FreeAt D (target σ) n.v (n.omitPair i j) i := by
  intro v hv
  obtain ⟨y,hy,eq,ne,_,same⟩ := h.change _ hv
  refine ⟨_,hy,eq,?_,ne⟩
  intro t ht
  obtain ⟨ht,ni,nj⟩ := (Net.member_pair h.fit.run.lin.inputs).mp ht
  exact same _ ht ni nj

theorem separated (hj : n.d j = 1) : i ∉ refs H n.o := by
  intro e
  have run := h.reduced hj
  have ne := h.toRowPair.ne
  have hi : i ∈ (J₁).X := (List.mem_erase_of_ne ne).mpr h.left
  have hp := List.count_pos_iff.mpr e
  have := (h.one hj).2
  rw [(N).degree (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.left)))] at this
  change L.length + ((n.R.erase r).flatten.count i + (refs H n.o).count i) = 1 at this
  have nr : i ∉ (J₁).R.flatten := List.count_eq_zero.mp (show (n.R.erase r).flatten.count i = 0 by omega)
  have he : 1 ≤ (J₁).d i := List.count_pos_iff.mpr (List.mem_append_right _
    (mem_ports.mpr ⟨(h.port (List.mem_append_left _ h.left)).mpr e,List.mem_append_left _ hi⟩))
  obtain ⟨m,hm,hx,hv,hg⟩ := run.drop_external h.living h.varies hi he nr h.selects
    (k := 2) (.inl (by omega))
  have := h.must hm hx hv
  change m.gates + 2 ≤ (J₀).gates at hg
  omega

end QuietCore

#print axioms QuietCore.separated
end KnuthNet
