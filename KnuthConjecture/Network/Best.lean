import KnuthConjecture.Network.Prune
import KnuthConjecture.Network.Rebuild

set_option autoImplicit false

/-!
# Minimal networks

Normalization is a third tie breaker after price and gate count.
Price optimality by itself already forces liveness, solvency and
use of every input, and rules out input coincidences.
-/

namespace KnuthNet

open KnuthMatrix

structure Opt (D : Domain) (s : Sig) (A : Sig → Prop) (n : Net) : Prop where
  run : Runs D s n
  src : Sources D A n
  low : ∀ m : Net, Runs D s m → Sources D A m → n.price ≤ m.price

structure Best (D : Domain) (s : Sig) (A : Sig → Prop) (n : Net) : Prop extends Opt D s A n where
  gates : ∀ m : Net, Runs D s m → Sources D A m → m.price ≤ n.price → n.gates ≤ m.gates
  rows : ∀ m : Net, Runs D s m → Sources D A m → m.price ≤ n.price → m.gates ≤ n.gates →
    size n.R ≤ size m.R

variable {D : Domain} {A : Sig → Prop} {s : Sig} {n m : Net}

theorem minimize {α : Type} (P : α → Prop) (f : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → f y ≤ f z := by
  induction n : f x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∀ z, P z → f x ≤ f z
    · exact ⟨x, hx, h⟩
    obtain ⟨z, hz, hl⟩ : ∃ z, P z ∧ f z < f x := by
      apply Classical.byContradiction
      intro hn
      exact h (fun z hz => Nat.le_of_not_gt fun hl => hn ⟨z, hz, hl⟩)
    exact ih (f z) (by omega) z hz rfl

#print axioms minimize

theorem best_exists (h : Runs D s n) (ha : Sources D A n) : ∃ m, Best D s A m := by
  let P := fun t => Runs D s t ∧ Sources D A t
  obtain ⟨a, h1, hprice⟩ := minimize P Net.price n ⟨h, ha⟩
  let Q := fun t : Net => P t ∧ t.price ≤ a.price
  obtain ⟨b, h2, hgate⟩ := minimize Q Net.gates a ⟨h1, Nat.le_refl _⟩
  let L := fun t : Net => Q t ∧ t.gates ≤ b.gates
  obtain ⟨c, h3, hrow⟩ := minimize L (fun t => size t.R) b ⟨h2, Nat.le_refl _⟩
  refine ⟨c, ⟨h3.1.1.1, h3.1.1.2, fun t ht hu => Nat.le_trans h3.1.2
    (hprice t ⟨ht, hu⟩)⟩, ?_, ?_⟩
  · intro t ht hu hp
    exact Nat.le_trans h3.2 (hgate t ⟨⟨ht, hu⟩, Nat.le_trans hp h3.1.2⟩)
  · intro t ht hu hp hg
    exact hrow t ⟨⟨⟨ht, hu⟩, Nat.le_trans hp h3.1.2⟩, Nat.le_trans hg h3.2⟩

#print axioms best_exists

theorem Sources.inherit (h : Sources D A n) (he : m.v = n.v) (hx : ∀ i ∈ m.X, i ∈ n.X) :
    Sources D A m := by
  constructor
  intro i hi
  unfold Net.port
  rw [he]
  exact h.input i (hx i hi)

#print axioms Sources.inherit

theorem Opt.no_drop (h : Opt D s A n)
    (ht : ∃ m : Net, Runs D s m ∧ m.X = n.X ∧ m.v = n.v ∧ m.gates < n.gates) : False := by
  obtain ⟨m, hm, hx, hv, hl⟩ := ht
  have hh := h.low m hm (h.src.inherit hv (fun _ hi => hx ▸ hi))
  rw [Net.price, Net.price, hx] at hh
  omega

#print axioms Opt.no_drop

theorem Opt.live (h : Opt D s A n) : Live n.G n.o :=
  Classical.byContradiction fun hd => h.no_drop (h.run.dead hd)

#print axioms Opt.live

theorem Opt.paid (h : Opt D s A n) : Solvent n.Y n.R n.P :=
  Classical.byContradiction fun hd => h.no_drop (h.run.single hd)

#print axioms Opt.paid

theorem Opt.used (h : Opt D s A n) : ∀ i ∈ n.X, i ∈ n.L := by
  intro i hi
  apply Classical.byContradiction
  intro hn
  obtain ⟨m, hm, hx, hv, hg⟩ := h.run.unused hi hn
  have hx' : ∀ j ∈ m.X, j ∈ n.X := by
    rw [hx]
    exact fun _ hj => List.mem_of_mem_erase hj
  have hh := h.low m hm (h.src.inherit hv hx')
  rw [Net.price, Net.price, hx, hg, List.length_erase_of_mem hi] at hh
  have := List.length_pos_of_mem hi
  omega

#print axioms Opt.used

theorem Best.normal (h : Best D s A n) (ho : ¬Fixed D s) : Normal n.Y n.R n.P := by
  suffices hmin : Minimal D n.v n.X n.Y n.R n.P from
    ⟨hmin.distinct h.run.lin h.run.holds, hmin.wide h.run.lin h.run.holds, h.paid,
      hmin.branch h.run.lin h.run.holds⟩
  intro W J L hk
  obtain ⟨Z, S, Q, ht, hn⟩ := hk.lin.normalize hk.holds
  have hs := hk.trans ht
  obtain ⟨f, r, _, hr, hc⟩ := h.run.rebuild h.live h.paid ho hs.lin hs.holds hn hs.route (by
    intro i hi
    apply h.run.chain.sep
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ hi
    exact List.mem_append_right _ (hs.names i hi))
  let m := n.rebuilt n.X Z S f r
  have he : m.price ≤ n.price := by
    have hl := hs.cost_le
    unfold Net.linearCost at hc
    change (n.rebuilt n.X Z S f r).price ≤ n.price
    omega
  have hg : m.gates ≤ n.gates := by
    change m.gates + n.X.length ≤ n.gates + n.X.length at he
    omega
  have ha : Sources D A m := h.src.inherit rfl (fun _ hi => hi)
  exact Nat.le_trans (h.rows m hr ha he hg) ht.size_le

#print axioms Best.normal

theorem Best.basic (h : Best D s A n) (ho : ¬Fixed D s) : Basic n :=
  ⟨h.normal ho, h.used, h.live⟩

#print axioms Best.basic

end KnuthNet
