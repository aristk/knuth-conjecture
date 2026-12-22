import KnuthConjecture.Network.ReadBasis

set_option autoImplicit false

/-! # The first two gates with one excess occurrence -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat}
variable {g : Box} {G : Program} {i j : Nat} {w : Bits} {L : List Nat}

/-- A period changing a nonempty proper subset of the primary inputs. -/
def PartialPeriod (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∃ w, ReadPeriod σ n a w ∧ ∃ i ∈ n.X, ∃ j ∈ n.X, w i = false ∧ w j = true

def HasBlock (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∃ i ∈ n.X, ∃ j ∈ n.X, i ≠ j ∧ ∃ b, Blocks σ n a i j b

theorem Reads.diff (ha : Reads σ n a) {x y : Bits} (hx : σ.Dom x) (hy : σ.Dom y)
    (hw : ∀ q ∈ n.X, xor (x (a q)) (y (a q)) = w q) (q) (hq : q ∈ n.X) :
    xor (n.v x q) (n.v y q) = w q :=
  ((ha q hq).2.diff hx hy).trans (hw q hq)

theorem partial_of_small (hn : n.X.Nodup) (hl : 4 ≤ n.X.length)
    (hw : ReadPeriod σ n a w) (hi : i ∈ n.X) (hu : w i = true)
    (hle : L.length ≤ 3) (hs : ∀ q ∈ n.X, w q = true → q ∈ L) :
    PartialPeriod σ n a := by
  obtain ⟨q, hq, hh⟩ : ∃ q ∈ n.X, w q = false := by
    apply Classical.byContradiction
    intro h
    have := nodup_length_le145 _ _ hn (fun q hq => hs q hq (by
      cases eq : w q
      · exact (h ⟨q, hq, eq⟩).elim
      rfl))
    omega
  exact ⟨w, hw, q, hq, i, hi, hh, hu⟩

theorem block_of_gate (ha : Reads σ n a) (hi : i ∈ n.X) (hj : j ∈ n.X) (hne : i ≠ j)
    {r t : Nat} (hop : Op σ.Dom true (n.port i) (n.port r) (n.port t))
    (hf : ∀ x, σ.Dom x → ∀ y, σ.Dom y → (∀ k ∈ n.X, k ≠ j → n.v x k = n.v y k) →
      n.v x t = n.v y t → target σ x = target σ y) : HasBlock σ n a := by
  obtain ⟨c, hc⟩ := (ha i hi).2.phase
  obtain ⟨d, e, hh⟩ := (show ∃ d e, Same σ.Dom (n.port t)
    (fun x => xor d (n.port i x) && xor e (n.port r x)) from hop)
  refine ⟨i, hi, j, hj, hne, xor c d, ?_⟩
  intro x hx y hy hx' hy' he
  apply hf x hx y hy
  · intro q hq hqj
    apply (ha q hq).2.agree hx hy
    by_cases hqi : q = i
    · exact hqi.symm ▸ (hx'.trans hy'.symm)
    exact he _ hq hqi hqj
  exact hh.agree hx hy (by simp [hc x hx, hc y hy, coord, hx', hy'])

/-- A live program with one extra occurrence. All references after a
    gate using a repeated input have multiplicity at most one. -/
structure OneExtra (σ : State145) (n : Net) (a : Nat → Nat) : Prop where
  reads : Reads σ n a
  nd : n.X.Nodup
  len : 4 ≤ n.X.length
  size : n.G.length = n.X.length
  chain : Chain n.X n.G n.o
  sound : Sound σ.Dom n.v n.G
  result : Same σ.Dom (target σ) (n.port n.o)
  different : ∀ g ∈ n.G, g.a ≠ g.b
  once : excess (refs n.G n.o) (n.X ++ ids n.G) 1 ≤ 1

theorem Opt.one_extra (ho : Opt σ.Dom (target σ) (Input σ) n) (ha : Reads σ n a)
    (ht : ¬Fixed σ.Dom (target σ)) (hy : n.Y = []) (hr : n.R = [])
    (hl : 4 ≤ n.X.length) (he : n.surplus = 1) : OneExtra σ n a := by
  have hc : Chain n.X n.G n.o := by simpa [Net.U, hy] using ho.run.chain
  have size : n.G.length = n.X.length := by
    simp [Net.surplus, Net.gates, hr] at he
    omega
  refine ⟨ha, ho.run.lin.inputs, hl, size, hc, ho.run.sound, ho.run.result, ho.different ht, ?_⟩
  have hh := count_over_names (hc.names ho.run.lin.inputs) hc.cover
  rw [excess_count _ _ 1, length_refs, List.length_append, ids, List.length_map] at hh
  · unfold ids
    omega
  intro q hq
  apply List.count_pos_iff.mpr
  rcases List.mem_append.mp hq with hq | hq
  · have hm := ho.used q hq
    simpa [Net.L, hr, Net.P, mem_ports, Net.U, hy, hq] using hm
  obtain ⟨g, hg, rfl⟩ := mem_ids.mp hq
  exact ho.live g hg

namespace OneExtra

theorem tail_counts (h : OneExtra σ n a) (hg : n.G = g :: G)
    (hi : i = g.a ∨ i = g.b) (hm : i ∈ refs G n.o) :
    ∀ q, (refs G n.o).count q ≤ 1 := by
  have hnd := h.chain.names h.nd
  have cov := h.chain.cover
  have he := h.once
  rw [hg] at hnd cov he
  have hm' : i ∈ refs (g :: G) n.o := by simp [refs, hm]
  have hi' := cov _ hm'
  have hh : (refs G n.o).count i + 1 ≤ (refs (g :: G) n.o).count i := by
    rcases hi with rfl | rfl <;> simp only [refs, List.count_cons, beq_self_eq_true, ite_true] <;> omega
  intro q
  by_cases eq : q = i
  · subst q
    have := excess_upper hi' he
    omega
  by_cases hq : q ∈ refs G n.o
  · have hp := excess_pair (P := refs (g :: G) n.o) (d := 1) hnd hi'
      (cov q (by simp [refs, hq])) (Ne.symm eq)
    have := List.count_pos_iff.mpr hm
    simp only [refs, List.count_cons] at hp hh he
    omega
  rw [List.count_eq_zero.mpr hq]
  decide

/-- Orient the first gate so that a repeated input, if any, is on
    the left. The right input has no further occurrence. -/
theorem orient (h : OneExtra σ n a) (hg : n.G = g :: G) :
    ∃ i ∈ n.X, ∃ j ∈ n.X, i ≠ j ∧ j ∉ refs G n.o ∧
      Op σ.Dom g.conj (n.port i) (n.port j) (n.port g.dst) ∧
      (i ∈ refs G n.o → ∀ q, (refs G n.o).count q ≤ 1) := by
  have hc := h.chain
  rw [hg] at hc
  have hm : g ∈ n.G := by simp [hg]
  have hne := h.different _ hm
  by_cases ha : g.a ∈ refs G n.o
  · have hb : g.b ∉ refs G n.o := by
      intro hb
      have hh := excess_pair (P := refs n.G n.o) (d := 1) (h.chain.names h.nd)
        (List.mem_append_left _ hc.1) (List.mem_append_left _ hc.2.1) hne
      have := List.count_pos_iff.mpr ha
      have := List.count_pos_iff.mpr hb
      have he := h.once
      simp only [hg, refs, List.count_cons, beq_self_eq_true, ite_true] at hh he
      omega
    exact ⟨_, hc.1, _, hc.2.1, hne, hb, h.sound _ hm, h.tail_counts hg (.inl rfl)⟩
  exact ⟨_, hc.2.1, _, hc.1, hne.symm, ha, (h.sound _ hm).swap, h.tail_counts hg (.inr rfl)⟩

theorem private_xor (h : OneExtra σ n a) (hg : n.G = g :: G)
    (hi : i ∈ n.X) (hj : j ∈ n.X)
    (hu : i ∉ refs G n.o) (hv : j ∉ refs G n.o)
    (hop : Same σ.Dom (n.port g.dst) (fun x => xor (n.v x i) (n.v x j))) :
    PartialPeriod σ n a := by
  have hc := h.chain
  have hs := h.sound
  rw [hg] at hc hs
  let w := fun q => decide (q = i ∨ q = j)
  refine partial_of_small (w := w) (L := [i,j]) h.nd h.len ?_ hi (by simp [w])
    (by simp) (by simp [w])
  intro x hx y hy he
  have eq := h.reads.diff (w := w) hx hy he
  apply h.result.agree hx hy
  apply hc.2.2.2.on_ports.agree hs.tail hx hy
  intro q hq
  obtain ⟨hr, hq⟩ := mem_ports.mp hq
  rcases List.mem_cons.mp hq with rfl | hq
  · apply hop.agree hx hy
    apply bxor_false145
    rw [xor_exchange, eq _ hi, eq _ hj]
    simp [w]
  apply bxor_false145
  rw [eq _ hq]
  simp [w, show q ≠ i from fun e => hu (e ▸ hr), show q ≠ j from fun e => hv (e ▸ hr)]

theorem first_and (h : OneExtra σ n a) (hg : n.G = g :: G)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hne : i ≠ j) (hv : j ∉ refs G n.o)
    (hop : Op σ.Dom true (n.port i) (n.port j) (n.port g.dst)) : HasBlock σ n a := by
  have hc := h.chain
  have hs := h.sound
  rw [hg] at hc hs
  apply block_of_gate h.reads hi hj hne hop
  intro x hx y hy he hh
  apply h.result.agree hx hy
  apply hc.2.2.2.on_ports.agree hs.tail hx hy
  intro q hq
  obtain ⟨hr, hq⟩ := mem_ports.mp hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hh
  exact he _ hq fun e => hv (e ▸ hr)

#print axioms orient
#print axioms first_and
#print axioms private_xor

end OneExtra
end KnuthNet
