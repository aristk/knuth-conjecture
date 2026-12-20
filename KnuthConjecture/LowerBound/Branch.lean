import KnuthConjecture.LowerBound.Double

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

def LaterPred11 (u v : Wire) (q : Nat) (z : Wire) : Prop :=
  ((u = .gate q ∧ v = z) ∨ (v = .gate q ∧ u = z)) ∧ (∀ k, z = .gate k → k < q)

theorem laterPred11 (u v : Wire) (hne : u ≠ v)
    (hu : ∀ b, u ≠ .const b) (hv : ∀ b, v ≠ .const b) :
    (∃ i j, u = .inp i ∧ v = .inp j) ∨ ∃ q z, LaterPred11 u v q z := by
  cases u with
  | const b => exact (hu b rfl).elim
  | inp i =>
    cases v with
    | const b => exact (hv b rfl).elim
    | inp j => exact .inl ⟨i, j, rfl, rfl⟩
    | gate q => exact .inr ⟨q, .inp i, .inr ⟨rfl, rfl⟩, by simp⟩
  | gate q =>
    right
    cases v with
    | const b => exact (hv b rfl).elim
    | inp i => exact ⟨q, .inp i, .inl ⟨rfl, rfl⟩, by simp⟩
    | gate k =>
      have hn : q ≠ k := fun e => hne (congrArg Wire.gate e)
      by_cases hk : k < q
      · exact ⟨q, .gate k, .inl ⟨rfl, rfl⟩, by simpa using hk⟩
      · exact ⟨k, .gate q, .inr ⟨rfl, rfl⟩, by simpa using (show q < k by omega)⟩

theorem Min11.branch11 {σ : State145} (h : Min11 σ) {g : Nat} (hg : LinGate11 σ.c g)
    (hb : 2 ≤ ports145 σ.c (.gate g)) :
    (∃ m, Wire.gate m ∈ preds11 σ.c g) ∧ ports145 σ.c (.gate g) ≤ 3 ∧
    ∃ p ∈ σ.Fp, lsig11 σ.c g (σ.dir p) = true ∧
      ∀ e, cost11 σ (lsig11 σ.c g) p e = 6 := by
  obtain ⟨hl, a, ha⟩ := hg.xor
  have hgl := h.not_last11 (g := g) (by omega)
  obtain ⟨hc, hn⟩ := h.operands hl
  rcases laterPred11 _ _ hn (fun b => (hc b).1) (fun b => (hc b).2) with
    ⟨i, j, hi, hj⟩ | ⟨q, z, hop, hz⟩
  · have hgd : σ.c[g] = ⟨.xorLike a, .inp i, .inp j⟩ := by rw [← ha, ← hi, ← hj]
    have hs (k) (hk : σ.c[g].lhs = .inp k ∨ σ.c[g].rhs = .inp k) :=
      h.inst.pre.covers k (referencesInput_of_wire _ _ (List.getElem_mem hl) k hk)
    have hij : i ≠ j := fun e => hn (by rw [hi, hj, e])
    obtain ⟨p, hp, hne⟩ := h.inst.distinct i (hs i (.inl hi)) j (hs j (.inr hj)) hij
    exact (h.case5 a hgl hgd hij hp hne hb).elim
  · obtain ⟨p, hp, ho, he⟩ := h.fix_six11 hgl hg hop hz hb
    have hb' := h.fix_charge11 hgl hg hop hz hp ho false (by rw [he]; omega)
    rw [he] at hb'
    refine ⟨⟨q, ?_⟩, by omega, p, hp, ho, he⟩
    rw [preds11, List.getElem?_eq_getElem hl]
    rcases hop with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e]

theorem Min11.paid_input11 {σ : State145} (h : Min11 σ) {i : Nat}
    (hr : referencesInput σ.c i = true) (g d : Nat)
    (hd : ports145 σ.c (.gate g) + 3 ≤ ports145 σ.c (.inp i) + d) :
    ∃ τ, Paid11 σ τ g d := by
  have hi := h.inst.pre.covers i hr
  obtain ⟨p, hp, ho⟩ := h.inst.nonzero i hi
  let P := sect145 σ (input11 i) p false
  have hP : P.Pre := sect145_pre h.inst.pre _ hp false
  have he : phi11 σ - phi11 (clean145 P) = 4 := (h.input hr hp ho false).1
  have hf : (clean145 P).Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp false
  have hl := clean_live11 P h.live
  have := h.size5.2.2.2
  refine ⟨clean145 P, inst_clean11 hP, by omega, fun j hj => .inl (hl j hj), by omega, ?_⟩
  have hw : vWeight37 (clean145 P) + 1 ≤ vWeight37 σ :=
    (clean11 hP [i] (by simp) (by simp [P, sect145, hr]) (by
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact cut_zero11 ho)).2.2
  have hc : cp145 (clean145 P).c = cp145 σ.c + ports145 σ.c (.inp i) :=
    cp_subs11 h.inst hi ho false σ.c
  omega

/-- With a twice-read input, only two branching configurations remain. -/
theorem linear11_iff :
    HLinear11 ↔ ∀ σ : State145, Min11 σ → ∀ g, LinGate11 σ.c g →
      ports145 σ.c (.gate g) ≠ 3 ∧
      (NoReversal11 σ.c g → ports145 σ.c (.gate g) ≠ 2) := by
  constructor
  · intro L σ h g hg
    exact ⟨fun he => h.case6 L hg (by omega),
      fun hn he => h.case7 L hg (by omega) hn⟩
  intro bound
  have le (σ : State145) (h : Min11 σ) (g : Nat) (hg : LinGate11 σ.c g) :
      ports145 σ.c (.gate g) ≤ 2 := by
    by_cases hb : 2 ≤ ports145 σ.c (.gate g)
    · have := (h.branch11 hg hb).2.1
      have := (bound σ h g hg).1
      omega
    · omega
  constructor
  · intro σ h g b hg _
    obtain ⟨i, hi, he⟩ := h.double11
    have := le σ h g hg
    obtain ⟨τ, ht⟩ := h.paid_input11 hi g 3 (by omega)
    exact ⟨τ, b, by simpa using ht⟩
  · intro σ h g hg _ hn _
    obtain ⟨i, hi, he⟩ := h.double11
    have := le σ h g hg
    have := (bound σ h g hg).2 hn
    exact h.paid_input11 hi g 2 (by omega)
