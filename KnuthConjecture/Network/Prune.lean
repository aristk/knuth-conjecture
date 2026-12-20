import KnuthConjecture.Network.Net

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {n : Net} {D : Domain} {s : Sig}

theorem Lin.program_ports {X Y P : List Nat} {R : Rows}
    (h : Lin X Y R P) (G : Program) (o : Nat) :
    Lin X Y R (KnuthNet.ports (X ++ Y) G o) :=
  ⟨h.names, h.rows, fun _ hi => (mem_ports.mp hi).2, h.square⟩

#print axioms Lin.program_ports

theorem Chain.narrow {U V : List Nat} {G : Program} {o : Nat}
    (h : Chain U G o) (hs : V.Sublist U) (hp : ∀ i ∈ ports U G o, i ∈ V) :
    Chain V G o :=
  h.change (fun i hi hu => hp i (mem_ports.mpr ⟨hi, hu⟩)) (fun _ hi => h.sep (hs.subset hi))

#print axioms Chain.narrow

/-- Delete an unused gate of the ordinary program. -/
theorem Runs.dead (h : Runs D s n) (hd : ¬ Live n.G n.o) :
    ∃ m : Net, Runs D s m ∧ m.X = n.X ∧ m.v = n.v ∧ m.gates < n.gates := by
  obtain ⟨H, sub, len, hc⟩ := h.chain.dead hd
  refine ⟨{ n with G := H }, ⟨h.lin.program_ports H n.o, h.holds, h.wide, hc,
    fun _ hi => h.sound _ (sub.subset hi), h.result⟩, rfl, rfl, ?_⟩
  simp only [Net.gates]
  omega

#print axioms Runs.dead

/-- An input absent from the rows and all ports can be forgotten at no gate cost. -/
theorem Runs.erase_input (h : Runs D s n) {i : Nat} (hi : i ∈ n.X) (hu : i ∉ n.L) :
    Runs D s {n with X := n.X.erase i} := by
  let m := { n with X := n.X.erase i }
  have hp : n.U.Perm (i :: m.U) := (List.perm_cons_erase hi).append_right n.Y
  have keep (j : Nat) (hj : j ∈ n.L) : j ∈ m.U :=
    (List.mem_cons.mp (hp.mem_iff.mp (h.lin.cover j hj))).resolve_left (fun e => hu (e ▸ hj))
  have hl : Lin m.X m.Y m.R n.P :=
    ⟨(List.nodup_cons.mp (hp.nodup_iff.mp h.lin.names)).2,
      fun i hi => keep i (List.mem_append_left _ hi),
      fun i hi => keep i (List.mem_append_right _ hi), h.lin.square⟩
  have sub : m.U.Sublist n.U := List.erase_sublist.append_right n.Y
  exact ⟨hl.program_ports n.G n.o, h.holds, h.wide, h.chain.narrow sub hl.ports,
    h.sound, h.result⟩

theorem Runs.unused (h : Runs D s n) {i : Nat} (hi : i ∈ n.X) (hu : i ∉ n.L) :
    ∃ m : Net, Runs D s m ∧ m.X = n.X.erase i ∧ m.v = n.v ∧ m.gates = n.gates :=
  ⟨_,h.erase_input hi hu,rfl,rfl,rfl⟩

#print axioms Runs.unused

/-- A singleton auxiliary occurs only in its defining equation. Removing that
equation saves its width minus two gates, which is positive for a wide row. -/
theorem Runs.single (h : Runs D s n) (hd : ¬ Solvent n.Y n.R n.P) :
    ∃ m : Net, Runs D s m ∧ m.X = n.X ∧ m.v = n.v ∧ m.gates < n.gates := by
  obtain ⟨i, hi, hl⟩ : ∃ i ∈ n.Y, (n.R.flatten ++ n.P).count i < 2 := by
    apply Classical.byContradiction
    intro hn
    exact hd (fun i hi => Nat.le_of_not_gt (fun ht => hn ⟨i, hi, ht⟩))
  rw [List.count_append] at hl
  have hpos := List.count_pos_iff.mpr (h.lin.square.det.mem hi)
  obtain ⟨a, S, _, hp, _, _, hr⟩ := places_one (q := i) (R := n.R) (by omega)
  have ht := (Simplifies.refl h.lin h.holds).perm hp
  have hlin := (ht.lin.drop_private hi hr (List.count_eq_zero.mp (by omega))).1
  let m := { n with Y := n.Y.erase i, R := S }
  have sub : m.U.Sublist n.U := List.erase_sublist.append_left n.X
  have hm : Runs D s m :=
    ⟨hlin.program_ports n.G n.o, ht.holds.subset (fun _ hj => List.mem_cons_of_mem _ hj),
      fun b hb => h.wide b (hp.mem_iff.mpr (List.mem_cons_of_mem _ hb)),
      h.chain.narrow sub hlin.ports, h.sound, h.result⟩
  refine ⟨m, hm, rfl, rfl, ?_⟩
  have ha := h.wide a (hp.mem_iff.mpr List.mem_cons_self)
  have he := h.gates
  have he' : m.gates + 2 * S.length = S.flatten.length + n.G.length := hm.gates
  rw [hp.length_eq, hp.flatten.length_eq, List.length_cons, List.flatten_cons,
    List.length_append] at he
  omega

#print axioms Runs.single

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o q : Nat} {f : Wiring}

theorem Chain.no_mark (h : Chain U G o) (ha : Action f G) (hd : ∀ g ∈ G, g.a ≠ g.b)
    (hb : ∀ g ∈ G, blocked f g = false) (hu : ∀ i ∈ U, f i = none → i = q) :
    ∀ i ∈ ids G, f i ≠ none := by
  induction G generalizing U with
  | nil => simp [ids]
  | cons g G ih =>
    have hdst : f g.dst ≠ none := by
      intro he
      have hblock := hb g List.mem_cons_self
      cases ea : f g.a <;> cases eb : f g.b
      · exact hd g List.mem_cons_self ((hu _ h.1 ea).trans (hu _ h.2.1 eb).symm)
      · simp [blocked, he, ea, eb] at hblock
      · simp [blocked, he, ea, eb] at hblock
      · have hstep := ha.head
        simp [Box.step, ea, eb, he] at hstep
    have hu' : ∀ i ∈ g.dst :: U, f i = none → i = q := by
      intro i hi he
      rcases List.mem_cons.mp hi with rfl | hi
      · exact False.elim (hdst he)
      exact hu i hi he
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hdst
    exact ih h.2.2.2 ha.tail (fun b hm => hd b (List.mem_cons_of_mem _ hm))
      (fun b hm => hb b (List.mem_cons_of_mem _ hm)) hu' i hi

#print axioms Chain.no_mark

theorem Chain.branch_bonus (h : Chain U G o) (ha : Action f G) (hd : ∀ g ∈ G, g.a ≠ g.b)
    (hu : ∀ i ∈ ports U G o, f i = none → i = q) {i : Nat} (hi : i ∈ ids G)
    (hf : f i = none) : 1 ≤ bonus f G o := by
  apply Nat.le_of_not_gt
  intro hl
  have hb : ∀ g ∈ G, blocked f g = false := by
    intro g hg
    cases he : blocked f g
    · rfl
    exact False.elim (Nat.not_lt_of_ge (bonus.block hg he o) hl)
  exact h.on_ports.no_mark ha hd hb hu i hi hf

#print axioms Chain.branch_bonus

end KnuthNet
