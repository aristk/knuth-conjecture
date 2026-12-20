import KnuthConjecture.Network.Fit

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

/-- Convert an initial XOR to one fresh equation. The old rows do
    not mention its output, so the enlarged system stays invertible. -/
theorem Runs.pull_xor {D : Domain} {s : Sig} {n : Net} (h : Runs D s n) {g : Box} {G : Program}
    (hg : n.G = g :: G) (hx : g.conj = false) :
    ∃ m : Net, Runs D s m ∧ m.X = n.X ∧ m.v = n.v ∧ m.price = n.price ∧ m.gates = n.gates ∧
      m.G = G ∧ m.o = n.o ∧ ∀ i ∈ n.X, m.d i = n.d i := by
  have hc := h.chain
  have hs := h.sound
  rw [hg] at hc hs
  let m := { n with Y := g.dst :: n.Y, R := [g.dst, g.a, g.b] :: n.R, G := G }
  have hp : m.U.Perm (g.dst :: n.U) := List.perm_middle
  have hu : ∀ i ∈ n.U, i ∈ m.U :=
    fun _ hi => hp.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have hl : Lin m.X m.Y m.R m.P := by
    refine ⟨hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hc.2.2.1, h.lin.names⟩),
      ?_, fun _ hi => (mem_ports.mp hi).2, ?_⟩
    · intro i hi
      simp only [m, List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons] at hi
      rcases hi with rfl | rfl | rfl | hi
      · exact hp.mem_iff.mpr List.mem_cons_self
      · exact hu _ hc.1
      · exact hu _ hc.2.1
      exact hu _ (h.lin.rows _ hi)
    · exact h.lin.square.prepend (fun hi => hc.2.2.1 (List.mem_append_right _ hi))
        (by simp [hc.fresh.1, hc.fresh.2]) (fun hi => hc.2.2.1 (h.lin.rows _ hi))
  have hv : Holds D m.v m.R := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have he := hs.head
      simp only [Box.ok, Op, hx, Bool.false_eq_true, ↓reduceIte] at he
      change Fixed D (fun x => xor (n.v x g.dst) (xor (n.v x g.a) (xor (n.v x g.b) false)))
      simp only [Bool.xor_false]
      exact he
    exact h.holds r hr
  have hw : ∀ r ∈ m.R, 3 ≤ r.length := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.le_refl _
    exact h.wide _ hr
  have ht : Chain m.U G n.o := hc.2.2.2.change (fun _ _ => hp.mem_iff.mpr)
    (fun _ hi => hc.2.2.2.sep (hp.mem_iff.mp hi))
  have hm : Runs D s m := ⟨hl, hv, hw, ht, hs.tail, h.result⟩
  have he : m.gates = n.gates := by
    have h1 := hm.gates
    have h2 := h.gates
    change m.gates + 2 * ([g.dst, g.a, g.b] :: n.R).length =
      ([g.dst, g.a, g.b] :: n.R).flatten.length + G.length at h1
    rw [hg, List.length_cons] at h2
    simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at h1
    omega
  refine ⟨m, hm, rfl, rfl, congrArg (· + n.X.length) he, he, rfl, rfl, ?_⟩
  intro i hi
  have hi' : i ∈ n.U := List.mem_append_left _ hi
  have ne : g.dst ≠ i := fun e => hc.2.2.1 (e.symm ▸ hi')
  rw [n.degree hi',m.degree (hu i hi'),hg]
  simp [m,refs,ne,List.count_cons]
  omega

#print axioms Runs.pull_xor

variable {σ : State145} {n : Net}

/-- A price minimum over restricted coordinates already uses only
    nonconstant inputs and is optimal in the ordinary input model. -/
theorem Fit.opt_of_low (h : Fit σ n) (ho : ¬Fixed σ.Dom (target σ))
    (hl : ∀ t, Fit σ t → n.price ≤ t.price) : Opt σ.Dom (target σ) (Input σ) n := by
  have ha : Opt σ.Dom (target σ) (Atom σ) n := by
    refine ⟨h.run, ⟨fun i hi => ⟨_, h.atoms i hi, Same.refl _ _⟩⟩, ?_⟩
    intro m hm hs
    apply hl m
    refine ⟨h.inst, hm, ?_⟩
    intro i hi
    obtain ⟨t, ht, he⟩ := hs.input i hi
    apply atom_iff.mpr
    rcases atom_iff.mp ht with hf | ⟨j, hj, hj'⟩
    · exact .inl (he.fixed hf)
    exact .inr ⟨j, hj, he.trans hj'⟩
  refine ⟨h.run, ⟨?_⟩, fun t ht hs => hl t ⟨h.inst, ht, atoms_of_sources hs⟩⟩
  intro i hi
  obtain ⟨j, hj, he⟩ := (atom_iff.mp (h.atoms i hi)).resolve_left (ha.nonconstant ho i hi)
  exact ⟨_, ⟨j, hj, rfl⟩, he⟩

#print axioms Fit.opt_of_low

/-- Among minima, row simplification is still possible after minimizing
    the length of the ordinary program. Rebuilding can only shorten it. -/
theorem Opt.basic_of_rows {s : Sig} {D : Domain} {A : Sig → Prop} (h : Opt D s A n)
    (ho : ¬Fixed D s)
    (hl : ∀ m : Net, Runs D s m → m.X = n.X → m.v = n.v → m.price ≤ n.price →
      m.G.length ≤ n.G.length → size n.R ≤ size m.R) :
    Basic n := by
  suffices hmin : Minimal D n.v n.X n.Y n.R n.P from
    ⟨⟨hmin.distinct h.run.lin h.run.holds, hmin.wide h.run.lin h.run.holds, h.paid,
      hmin.branch h.run.lin h.run.holds⟩, h.used, h.live⟩
  intro W J L hk
  obtain ⟨Z, S, Q, ht, hn⟩ := hk.lin.normalize hk.holds
  have hs := hk.trans ht
  obtain ⟨f, r, _, hr, hc⟩ := h.run.rebuild h.live h.paid ho hs.lin hs.holds hn hs.route (by
    intro i hi
    apply h.run.chain.sep
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ hi
    exact List.mem_append_right _ (hs.names i hi))
  have he : (n.rebuilt n.X Z S f r).price ≤ n.price := by
    have := hs.cost_le
    unfold Net.linearCost at hc
    omega
  exact Nat.le_trans (hl _ hr rfl rfl he (List.length_filterMap_le _ _)) ht.size_le

#print axioms Opt.basic_of_rows

theorem Fit.program_ne_nil (h : Fit σ n) (hi : Inst37 σ) (hp : 8 < phi11 σ) :
    n.G ≠ [] := by
  intro hg
  have hc := h.run.chain
  rw [hg] at hc
  obtain ⟨l, hl, hs⟩ := h.atoms.affine h.run.lin h.run.holds n.o hc
  obtain ⟨b, hb⟩ := ((output h.inst).symm.trans (h.run.result.trans hs)).phase
  have ha := affine_q37 σ hi (outAffine_of_linear11 hl b (fun x hx =>
    (hb x hx).trans (Bool.xor_comm _ _)))
  unfold phi11 at hp
  omega

#print axioms Fit.program_ne_nil

/-- Choose the fewest ordinary gates among all minimum-price,
    minimum-gate computations. A leading XOR could instead be put in
    the linear system, so the first remaining gate is an AND. -/
theorem front_exists {σ : State145} {n : Net} (hi : Inst37 σ) (hp : 8 < phi11 σ) (h : Fit σ n) :
    ∃ m : Net, Opt σ.Dom (target σ) (Input σ) m ∧ Basic m ∧ m.price ≤ n.price ∧
      (∀ t : Net, Fit σ t → t.price ≤ m.price → m.gates ≤ t.gates) ∧
      ∃ g G, m.G = g :: G ∧ g.conj = true := by
  have ho := nonconstant hi (by omega)
  obtain ⟨a, ha, hl⟩ := minimize (Fit σ) Net.price n h
  let P := fun t : Net => Fit σ t ∧ t.price ≤ a.price
  obtain ⟨b, hb, hb'⟩ := minimize P Net.gates a ⟨ha, Nat.le_refl _⟩
  let Q := fun t : Net => P t ∧ t.gates ≤ b.gates
  obtain ⟨c, hc, hc'⟩ := minimize Q (fun t => t.G.length) b ⟨hb, Nat.le_refl _⟩
  let R := fun t : Net => Q t ∧ t.G.length ≤ c.G.length
  obtain ⟨m, hm, hm'⟩ := minimize R (fun t => size t.R) c ⟨hc, Nat.le_refl _⟩
  have hf := hm.1.1.1
  have hmp := hm.1.1.2
  have hmg := hm.1.2
  have hopt := hf.opt_of_low ho (fun t ht => Nat.le_trans hmp (hl t ht))
  have hbasic : Basic m := by
    apply hopt.basic_of_rows ho
    intro t ht hx hv hprice hlen
    apply hm'
    refine ⟨⟨⟨⟨h.inst, ht, ?_⟩, Nat.le_trans hprice hmp⟩, ?_⟩, Nat.le_trans hlen hm.2⟩
    · rw [hv, hx]
      exact hf.atoms
    rw [Net.price, Net.price, hx] at hprice
    omega
  refine ⟨m, hopt, hbasic, Nat.le_trans hmp (hl n h),
    fun t ht ht' => Nat.le_trans hmg (hb' t ⟨ht, Nat.le_trans ht' hmp⟩), ?_⟩
  cases hg : m.G with
  | nil => exact False.elim (hf.program_ne_nil hi hp hg)
  | cons g G =>
    refine ⟨g, G, rfl, ?_⟩
    cases hx : g.conj
    case true => rfl
    exfalso
    obtain ⟨t, ht, hX, hv, hprice, hgates, hG, _⟩ := hf.run.pull_xor hg hx
    have hft : Fit σ t := ⟨h.inst, ht, by rw [hv, hX]; exact hf.atoms⟩
    have hlen := Nat.le_trans hm.2 (hc' t ⟨⟨hft, hprice ▸ hmp⟩, hgates ▸ hmg⟩)
    rw [hg, List.length_cons, hG] at hlen
    omega

#print axioms front_exists

end KnuthNet
