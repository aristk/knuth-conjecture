import KnuthConjecture.Network.TwoGates

set_option autoImplicit false

/-! # A blocking phase or a partial period with one excess occurrence -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {g f : Box} {G : Program} {i j : Nat}

namespace OneExtra

/-- After an XOR with a repeated primary i and a private primary j,
    label the two operands of the next gate q,t with q a primary
    and t different from i. Neither operand is used again. -/
theorem next_operands (h : OneExtra σ n a) (hg : n.G = g :: f :: G)
    (hi : i ∈ n.X) (hu : j ∉ refs (f :: G) n.o)
    (hc : ∀ q, (refs (f :: G) n.o).count q ≤ 1) :
    ∃ q ∈ n.X, ∃ t ∈ g.dst :: n.X, q ≠ t ∧ t ≠ i ∧ q ≠ j ∧ t ≠ j ∧
      q ∉ refs G n.o ∧ t ∉ refs G n.o ∧
      Op σ.Dom f.conj (n.port q) (n.port t) (n.port f.dst) := by
  have hh := h.chain
  rw [hg] at hh
  have hm : f ∈ n.G := by simp [hg]
  have hne := h.different f hm
  have hf := h.sound _ hm
  have fresh : g.dst ≠ i := fun e => hh.2.2.1 (e.symm ▸ hi)
  have ha := hh.2.2.2.1
  have hb := hh.2.2.2.2.1
  obtain ⟨q, hq, t, ht, hqt, hti, hqa, htb, hop⟩ :
      ∃ q ∈ n.X, ∃ t ∈ g.dst :: n.X, q ≠ t ∧ t ≠ i ∧
        (q = f.a ∨ q = f.b) ∧ (t = f.a ∨ t = f.b) ∧
        Op σ.Dom f.conj (n.port q) (n.port t) (n.port f.dst) := by
    rcases List.mem_cons.mp ha with ha' | ha'
    · have hbn := (List.mem_cons.mp hb).resolve_left (fun e => hne (ha'.trans e.symm))
      exact ⟨_, hbn, _, ha, hne.symm, ha' ▸ fresh, .inr rfl, .inl rfl, hf.swap⟩
    by_cases e : f.b = i
    · exact ⟨_, e.symm ▸ hi, _, ha, hne.symm, fun h => hne (h.trans e.symm),
        .inr rfl, .inl rfl, hf.swap⟩
    exact ⟨_, ha', _, hb, hne, e, .inl rfl, .inr rfl, hf⟩
  have once (k) (hk : k = f.a ∨ k = f.b) : k ≠ j ∧ k ∉ refs G n.o := by
    refine ⟨fun e => hu (e ▸ (show k ∈ refs (f :: G) n.o by rcases hk with rfl | rfl <;> simp [refs])), ?_⟩
    intro hm
    have := List.count_pos_iff.mpr hm
    have hl := hc k
    rcases hk with rfl | rfl <;> simp only [refs, List.count_cons, beq_self_eq_true, ite_true]
      at hl <;> omega
  exact ⟨_, hq, _, ht, hqt, hti, (once q hqa).1, (once t htb).1,
    (once q hqa).2, (once t htb).2, hop⟩

/-- The remaining program is read once in the coordinates obtained
    by replacing j with the first XOR. An AND can block a private
    input. A second XOR yields a period on at most three primaries. -/
theorem second (h : OneExtra σ n a) (hg : n.G = g :: f :: G)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hne : i ≠ j) (hu : j ∉ refs (f :: G) n.o)
    (hop : Same σ.Dom (n.port g.dst) (fun x => xor (n.v x i) (n.v x j)))
    (hc : ∀ q, (refs (f :: G) n.o).count q ≤ 1) :
    PartialPeriod σ n a ∨ HasBlock σ n a := by
  obtain ⟨q, hq, t, ht, hqt, hti, hqj, htj, hqu, htu, hf⟩ := h.next_operands hg hi hu hc
  have hn := h.chain
  have hs := h.sound
  rw [hg] at hn hs
  have next (x) (hx : σ.Dom x) (y) (hy : σ.Dom y)
      (he : ∀ k ∈ g.dst :: n.X, k ≠ q → k ≠ t → k ≠ j → n.v x k = n.v y k)
      (hh : n.v x f.dst = n.v y f.dst) : target σ x = target σ y := by
    apply h.result.agree hx hy
    apply hn.2.2.2.2.2.2.on_ports.agree hs.tail.tail hx hy
    intro k hk
    obtain ⟨hr, hk⟩ := mem_ports.mp hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hh
    exact he _ hk (fun e => hqu (e ▸ hr)) (fun e => htu (e ▸ hr))
      (fun e => hu (e ▸ (show k ∈ refs (f :: G) n.o by simp [refs, hr])))
  cases ef : f.conj with
  | true =>
    right
    rw [ef] at hf
    let l := if t = g.dst then j else t
    have hl : l ∈ n.X := by
      unfold l
      split
      · exact hj
      next h => exact (List.mem_cons.mp ht).resolve_left h
    have hql : q ≠ l := by unfold l; split <;> assumption
    apply block_of_gate h.reads hq hl hql hf
    intro x hx y hy he hh
    apply next x hx y hy _ hh
    intro k hk _ hkt hkj
    rcases List.mem_cons.mp hk with rfl | hk
    · have hl' : l = t := ite_eq_right (Ne.symm hkt)
      apply hop.agree hx hy
      rw [he _ hi (hl' ▸ hti.symm), he _ hj (hl' ▸ htj.symm)]
    exact he k hk (by unfold l; split <;> assumption)
  | false =>
    left
    rw [ef] at hf
    have hf' : Same σ.Dom (n.port f.dst) (fun x => xor (n.v x q) (n.v x t)) := hf
    let w := fun k => decide (k = q ∨ k = t)
    let w' := fun k => if k = j then xor (w i) (w g.dst) else w k
    refine partial_of_small (w := w') (L := [q,t,j]) h.nd h.len ?_ hq
      (by simp [w', w, hqj]) (by simp) ?_
    · intro x hx y hy he
      have hh := h.reads.diff (w := w') hx hy he
      have eq (k) (hk : k ∈ g.dst :: n.X) (hkj : k ≠ j) :
          xor (n.v x k) (n.v y k) = w k := by
        rcases List.mem_cons.mp hk with rfl | hk
        · have e := hop.diff hx hy
          change xor (n.v x g.dst) (n.v y g.dst) = xor (xor (n.v x i) (n.v x j))
            (xor (n.v y i) (n.v y j)) at e
          rw [e, xor_exchange, hh _ hi, hh _ hj]
          simp [w', hne]
        simpa [w', hkj] using hh k hk
      apply next x hx y hy
      · intro k hk hkq hkt hkj
        exact bxor_false145 ((eq k hk hkj).trans (by simp [w, hkq, hkt]))
      apply hf'.agree hx hy
      apply bxor_false145
      rw [xor_exchange, eq _ (List.mem_cons_of_mem _ hq) hqj, eq _ ht htj]
      simp [w]
    intro k _ hkw
    by_cases e : k = j
    · simp [e]
    have hh : k = q ∨ k = t := by simpa [w', e, w] using hkw
    rcases hh with rfl | rfl <;> simp

theorem alternative (h : OneExtra σ n a) : PartialPeriod σ n a ∨ HasBlock σ n a := by
  obtain ⟨g, f, G, hg⟩ : ∃ g f G, n.G = g :: f :: G := by
    have hh := h.size
    have hl := h.len
    obtain ⟨g, T, hg⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
      (by omega : 0 < n.G.length))
    rw [hg, List.length_cons] at hh
    obtain ⟨f, G, hf⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < T.length))
    exact ⟨g, f, G, by rw [hg, hf]⟩
  obtain ⟨i, hi, j, hj, hne, hu, hop, hc⟩ := h.orient hg
  cases e : g.conj with
  | true =>
    rw [e] at hop
    exact .inr (h.first_and hg hi hj hne hu hop)
  | false =>
    rw [e] at hop
    by_cases hm : i ∈ refs (f :: G) n.o
    · exact h.second hg hi hj hne hu hop (hc hm)
    exact .inl (h.private_xor hg hi hj hm hu hop)

#print axioms alternative

end OneExtra
open KnuthEquality

theorem Opt.partial_or_block (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (ha : Reads σ n a) (ht : ¬Fixed σ.Dom (target σ))
    (hl : 4 ≤ n.X.length) (he : n.surplus = 1) : PartialPeriod σ n a ∨ HasBlock σ n a := by
  obtain ⟨m, hm, _, hx, hy, hr, hp, hv, _⟩ := ho.ordinary hb (ho.no_pair ht hb.normal) (by omega)
  have ha' : Reads σ m a := by
    intro q hq
    have hq' := (show q ∈ n.X from hx ▸ hq)
    rw [hv q hq']
    exact ha _ hq'
  have he' : m.surplus = 1 := by
    rw [Net.price, Net.price, hx] at hp
    rw [Net.surplus, hx]
    unfold Net.surplus at he
    omega
  have hh := (hm.one_extra ha' ht hy hr (by rwa [hx]) he').alternative
  unfold PartialPeriod ReadPeriod HasBlock Blocks at hh ⊢
  rwa [hx] at hh

theorem HasBlock.partialPeriod (h : HasBlock σ n a) (hi : Inst37 σ) (ha : Reads σ n a)
    (hb : Balanced σ) : PartialPeriod σ n a := by
  obtain ⟨i, hi', j, hj, hne, b, block⟩ := h
  let w := fun q => decide (q = j)
  refine ⟨w, ?_, i, hi', j, hj, by simp [w, hne], by simp [w]⟩
  intro x hx y hy he
  have eq (k) (hk : k ∈ n.X) (hkj : k ≠ j) : x (a k) = y (a k) :=
    bxor_false145 ((he k hk).trans (by simp [w, hkj]))
  have hij := eq i hi' hne
  by_cases hf : x (a i) = b
  · exact block _ hx _ hy hf (hij.symm.trans hf) fun k hk _ => eq k hk
  obtain ⟨x', hx', htx, hfx⟩ := complement (inst11_of_inst37 hi) hb hx
  obtain ⟨y', hy', hty, hfy⟩ := complement (inst11_of_inst37 hi) hb hy
  have real (k) (hk : k ∈ n.X) := real_of_mem hi (ha k hk).1
  rw [htx, hty]
  apply block _ hx' _ hy'
  · rw [hfx _ (real _ hi'), Bool.eq_not_of_ne hf, Bool.not_not]
  · rw [hfy _ (real _ hi'), ← hij, Bool.eq_not_of_ne hf, Bool.not_not]
  intro k hk _ hkj
  rw [hfx _ (real _ hk), hfy _ (real _ hk), eq k hk hkj]

theorem Opt.partialPeriod (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (ha : Reads σ n a) (hi : Inst37 σ) (ht : ¬Fixed σ.Dom (target σ))
    (hl : 4 ≤ n.X.length) (he : n.surplus = 1) (hs : Balanced σ) :
    PartialPeriod σ n a :=
  (ho.partial_or_block hb ha ht hl he).elim id (fun h => h.partialPeriod hi ha hs)

#print axioms Opt.partialPeriod

end KnuthNet
