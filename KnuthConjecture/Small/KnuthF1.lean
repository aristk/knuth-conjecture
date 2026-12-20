import KnuthConjecture.Small.KnuthPath5

set_option autoImplicit false
namespace KnuthF1
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthCritGeneral KnuthCrit5 KnuthPath5
open KnuthContract KnuthU2 L4GraphReducedMinimal L4ActualGraphCounts

/-- `MOD₃^{5,1}` along a path with vertex values `0, p₁, p₁ ⊕ p₂, …`. -/
def H (p1 p2 p3 p4 : Bool) : Bool :=
  decide ((bn p1 + bn (xor p1 p2) + bn (xor (xor p1 p2) p3) +
    bn (xor (xor (xor p1 p2) p3) p4)) % 3 = 1)

theorem H_00 (a d : Bool) : H a false false d = xor a d := by
  cases a <;> cases d <;> rfl

theorem H_1_0 (a c : Bool) : H a true c false = xor a c := by
  cases a <;> cases c <;> rfl

/-- The edge function with biases `s`, read at the inputs `5 … 8`. -/
def G (s0 s1 s2 s3 : Bool) (y : Nat → Bool) : Bool :=
  H (xor (y 5) s0) (xor (y 6) s1) (xor (y 7) s2) (xor (y 8) s3)

theorem upd_ne (x : Nat → Bool) {i j : Nat} (h : j ≠ i) (v : Bool) : upd x i v j = x j := by
  simp [upd, h]

theorem upd_eq (x : Nat → Bool) (i : Nat) (v : Bool) : upd x i v i = v := by
  simp [upd]

/-- `p₂ = 0`, `p₃ = 0`: the edge function is `p₁ ⊕ p₄`. -/
theorem G_fix67 (s0 s1 s2 s3 c : Bool) (hc : xor c s1 = false) (x : Nat → Bool) :
    G s0 s1 s2 s3 (upd (upd x 7 s2) 6 c) = xor (xor (x 5) (x 8)) (xor s0 s3) := by
  unfold G
  rw [upd_ne _ (by omega : (5 : Nat) ≠ 6), upd_ne _ (by omega : (5 : Nat) ≠ 7), upd_eq,
    upd_ne _ (by omega : (7 : Nat) ≠ 6), upd_eq, upd_ne _ (by omega : (8 : Nat) ≠ 6),
    upd_ne _ (by omega : (8 : Nat) ≠ 7), hc, Bool.xor_self, H_00]
  cases x 5 <;> cases x 8 <;> cases s0 <;> cases s3 <;> rfl

/-- `p₂ = 1`, `p₄ = 0`: the edge function is `p₁ ⊕ p₃`. -/
theorem G_fix68 (s0 s1 s2 s3 c : Bool) (hc : xor c s1 = true) (x : Nat → Bool) :
    G s0 s1 s2 s3 (upd (upd x 8 s3) 6 c) = xor (xor (x 5) (x 7)) (xor s0 s2) := by
  unfold G
  rw [upd_ne _ (by omega : (5 : Nat) ≠ 6), upd_ne _ (by omega : (5 : Nat) ≠ 8), upd_eq,
    upd_ne _ (by omega : (7 : Nat) ≠ 6), upd_ne _ (by omega : (7 : Nat) ≠ 8),
    upd_ne _ (by omega : (8 : Nat) ≠ 6), upd_eq, hc, Bool.xor_self, H_1_0]
  cases x 5 <;> cases x 7 <;> cases s0 <;> cases s2 <;> rfl

theorem not_const_of_dep {F : (Nat → Bool) → Bool} {k : Nat} (x0 : Nat → Bool)
    (hdep : F (upd x0 k true) ≠ F (upd x0 k false)) (bb : Bool) : ∃ x, F x ≠ bb := by
  by_cases h : F (upd x0 k true) = bb
  · exact ⟨upd x0 k false, fun h' => hdep (h.trans h'.symm)⟩
  · exact ⟨upd x0 k true, h⟩

theorem not_proj_of_two_deps {F : (Nat → Bool) → Bool} {k1 k2 : Nat} (hk : k1 ≠ k2)
    (x1 x2 : Nat → Bool) (h1 : F (upd x1 k1 true) ≠ F (upd x1 k1 false))
    (h2 : F (upd x2 k2 true) ≠ F (upd x2 k2 false)) (i : Nat) (s : Bool) :
    ∃ x, F x ≠ xor (x i) s := by
  have key : ∀ (x0 : Nat → Bool) (k : Nat), k ≠ i → F (upd x0 k true) ≠ F (upd x0 k false) →
      ∃ x, F x ≠ xor (x i) s := by
    intro x0 k hki hdep
    have hik : i ≠ k := fun e => hki e.symm
    by_cases h : F (upd x0 k true) = xor (x0 i) s
    · refine ⟨upd x0 k false, ?_⟩
      rw [upd_ne _ hik]
      exact fun h' => hdep (h.trans h'.symm)
    · refine ⟨upd x0 k true, ?_⟩
      rw [upd_ne _ hik]
      exact h
  by_cases h1i : k1 = i
  · exact key x2 k2 (fun e => hk (h1i.trans e.symm)) h2
  · exact key x1 k1 h1i h1

/-- A point whose inputs `5, 7, 8` are prescribed. -/
def pt (a b d : Bool) : Nat → Bool := fun i => if i = 5 then a else if i = 7 then b else
  if i = 8 then d else false

/-- The first restriction depends on input 5. -/
theorem dep5 (s0 s1 s2 s3 c : Bool) :
    G s0 s1 s2 s3 (upd (upd (pt false s2 s3) 5 true) 6 c) ≠
      G s0 s1 s2 s3 (upd (upd (pt false s2 s3) 5 false) 6 c) := by
  unfold G pt
  simp only [upd]
  cases c <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

/-- With `p₂ = 0` the restriction depends on input 7. -/
theorem dep7 (s0 s1 s2 s3 c : Bool) (hc : xor c s1 = false) :
    G s0 s1 s2 s3 (upd (upd (pt (!s0) false s3) 7 true) 6 c) ≠
      G s0 s1 s2 s3 (upd (upd (pt (!s0) false s3) 7 false) 6 c) := by
  unfold G pt
  simp only [upd]
  revert hc
  cases c <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

/-- With `p₂ = 1` the restriction depends on input 8. -/
theorem dep8 (s0 s1 s2 s3 c : Bool) (hc : xor c s1 = true) :
    G s0 s1 s2 s3 (upd (upd (pt (!s0) s2 false) 8 true) 6 c) ≠
      G s0 s1 s2 s3 (upd (upd (pt (!s0) s2 false) 8 false) 6 c) := by
  unfold G pt
  simp only [upd]
  revert hc
  cases c <;> cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

/-- **The second step.** A circuit in the AND basis with at most three gates computing
`F`, where `F` depends on input `k` and its restriction `k = b` is `x_i ⊕ x_j ⊕ e`,
does not exist: a reader of `k` goes, and two gates cannot compute the XOR. -/
theorem second_step {d1 : Circuit} (hwf : WFFrom 0 d1) (hX : Xcount d1 = 0)
    (hlen : d1.length ≤ 3) {F : (Nat → Bool) → Bool} (hcomp : ∀ x, circuitOutput d1 x = F x)
    (k : Nat) (x0 : Nat → Bool) (hdep : F (upd x0 k true) ≠ F (upd x0 k false)) (b : Bool)
    {i j : Nat} (hij : i ≠ j) (e : Bool)
    (hres : ∀ x, F (upd x k b) = xor (xor (x i) (x j)) e) : False := by
  obtain ⟨t, ht, hread⟩ := reader_of_dep hcomp x0 hdep
  rw [getD_eq_get_of_lt d1 t ht GATE_DEFAULT] at hread
  have hdg := fixInput_degenAllX k b d1 hwf t ht hread
  obtain ⟨d2, hd2wf, hd2X, hd2comp, hd2len⟩ :=
    fix_step hwf hX hcomp k b
      (fun bb => by
        obtain ⟨x, hx⟩ := xor_not_const hij e bb
        exact ⟨x, by rw [hres]; exact hx⟩)
      (fun i' s => by
        obtain ⟨x, hx⟩ := xor_not_proj hij e i' s
        exact ⟨x, by rw [hres]; exact hx⟩)
      [t] (by simp) (fun q hq => by
        rw [List.mem_singleton] at hq
        subst hq
        exact ⟨ht, hdg⟩)
  have h3 := xor_ge_three hd2wf hd2X hij e (fun x => by rw [hd2comp]; exact hres x)
  simp only [List.length_singleton] at hd2len
  omega

/-- **Five AND gates do not compute the edge function** once fixing input 6 makes two
positions degenerate. -/
theorem and_five_false {K : Circuit} (hwf : WFFrom 0 K) (hX : Xcount K = 0)
    (hlen : K.length ≤ 5) (s0 s1 s2 s3 : Bool)
    (hcomp : ∀ y, circuitOutput K y = G s0 s1 s2 s3 y)
    (c : Bool) (S : List Nat) (hS : S.Nodup) (hS2 : 2 ≤ S.length)
    (hdeg : ∀ q ∈ S, q < K.length ∧ DegenAllX (fixInput 6 c K) q) : False := by
  let F : (Nat → Bool) → Bool := fun x => G s0 s1 s2 s3 (upd x 6 c)
  have d5 : F (upd (pt false s2 s3) 5 true) ≠ F (upd (pt false s2 s3) 5 false) :=
    dep5 s0 s1 s2 s3 c
  cases hp : xor c s1
  · have d7 : F (upd (pt (!s0) false s3) 7 true) ≠ F (upd (pt (!s0) false s3) 7 false) :=
      dep7 s0 s1 s2 s3 c hp
    obtain ⟨d1, hd1wf, hd1X, hd1comp, hd1len⟩ :=
      fix_step hwf hX hcomp 6 c (not_const_of_dep (F := F) _ d5)
        (not_proj_of_two_deps (F := F) (by omega : (5 : Nat) ≠ 7) _ _ d5 d7) S hS hdeg
    exact second_step (F := F) hd1wf hd1X (by omega) hd1comp 7 _ d7 s2
      (by omega : (5 : Nat) ≠ 8) (xor s0 s3) (fun x => G_fix67 s0 s1 s2 s3 c hp x)
  · have d8 : F (upd (pt (!s0) s2 false) 8 true) ≠ F (upd (pt (!s0) s2 false) 8 false) :=
      dep8 s0 s1 s2 s3 c hp
    obtain ⟨d1, hd1wf, hd1X, hd1comp, hd1len⟩ :=
      fix_step hwf hX hcomp 6 c (not_const_of_dep (F := F) _ d5)
        (not_proj_of_two_deps (F := F) (by omega : (5 : Nat) ≠ 8) _ _ d5 d8) S hS hdeg
    exact second_step (F := F) hd1wf hd1X (by omega) hd1comp 8 _ d8 s3
      (by omega : (5 : Nat) ≠ 7) (xor s0 s2) (fun x => G_fix68 s0 s1 s2 s3 c hp x)

theorem ne_of_nodup4 {a b c d : Nat} (h : [a, b, c, d].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h1 := List.nodup_cons.mp h
  have h2 := List.nodup_cons.mp h1.2
  have h3 := List.nodup_cons.mp h2.2
  exact ⟨fun e => h1.1 (by simp [e]), fun e => h1.1 (by simp [e]), fun e => h1.1 (by simp [e]),
    fun e => h2.1 (by simp [e]), fun e => h2.1 (by simp [e]), fun e => h3.1 (by simp [e])⟩

theorem ne_of_nodup5 {a b c d e : Nat} (h : [a, b, c, d, e].Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have h1 := List.nodup_cons.mp h
  have h2 := ne_of_nodup4 h1.2
  exact ⟨fun e' => h1.1 (by simp [e']), fun e' => h1.1 (by simp [e']),
    fun e' => h1.1 (by simp [e']), fun e' => h1.1 (by simp [e']), h2.1, h2.2.1, h2.2.2.1,
    h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩

/-- The popcount of five inputs, through a permutation of their positions. -/
theorem popcount_path {v0 v1 v2 v3 v4 : Nat} (hnd : [v0, v1, v2, v3, v4].Nodup)
    (h0 : v0 < 5) (h1 : v1 < 5) (h2 : v2 < 5) (h3 : v3 < 5) (h4 : v4 < 5) (x : Nat → Bool) :
    popcountBelow 5 x = bn (x v0) + bn (x v1) + bn (x v2) + bn (x v3) + bn (x v4) := by
  have hiff : ∀ a, a ∈ [v0, v1, v2, v3, v4] ↔ a ∈ List.range 5 := by
    intro a
    rw [List.mem_range]
    constructor
    · intro ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro ha
      apply Classical.byContradiction
      intro hna
      have hnd' : (a :: [v0, v1, v2, v3, v4]).Nodup := List.nodup_cons.mpr ⟨hna, hnd⟩
      have hsub : ∀ b, b ∈ a :: [v0, v1, v2, v3, v4] → b ∈ List.range 5 := by
        intro b hb
        rw [List.mem_range]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have := L4R9ListCore.nodup_subset_length_le _ _ hnd' hsub
      simp at this
  have hperm : [v0, v1, v2, v3, v4].Perm (List.range 5) := by
    rw [List.perm_iff_count]
    intro a
    rw [List.Nodup.count hnd, List.Nodup.count List.nodup_range]
    by_cases ha : a ∈ [v0, v1, v2, v3, v4]
    · rw [if_pos ha, if_pos ((hiff a).mp ha)]
    · rw [if_neg ha, if_neg (fun h => ha ((hiff a).mpr h))]
  unfold popcountBelow
  rw [← hperm.countP_eq]
  simp only [List.countP_cons, List.countP_nil, Nat.zero_add, bn]
  ac_rfl

/-- The value of an XOR gate reading two inputs. -/
theorem reads_value {D : Circuit} (hwf : WFFrom 0 D) {q a b : Nat} (hR : Reads D q a b)
    {s : Bool} (hfn : (D.getD q GATE_DEFAULT).fn = .xorLike s) (x : Nat → Bool) :
    (runCircuitAux x [] D).getD q false = xor (xor (x a) (x b)) s := by
  obtain ⟨hq, _, hr⟩ := hR
  rw [runCircuitAux_getD_self x D hwf q hq, ← getD_eq_get_of_lt D q hq GATE_DEFAULT, hfn]
  rcases hr with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
    rfl
  · rw [hl, hr]
    simp only [evalGate, getWire]
    cases x a <;> cases x b <;> cases s <;> rfl

theorem xor_path (p y s : Bool) : xor (xor p (xor p (xor y s))) s = y := by
  cases p <;> cases y <;> cases s <;> rfl

theorem xor_path0 (y s : Bool) : xor (xor false (xor y s)) s = y := by
  cases y <;> cases s <;> rfl

theorem contract_idx_lt (N : Nat) (E : List Nat) {D : Circuit} {g : Nat} (hg : g < D.length)
    (hk : E.contains g = false) : idx E g < (contract N E D).length := by
  unfold contract
  rw [contractUpTo_length]
  exact idx_lt hg hk

/-- A gate of the contracted circuit reading an edge reads the new input of that edge. -/
theorem contract_reads_edge {N : Nat} {E : List Nat} {D : Circuit} {t q : Nat}
    (ht : t < D.length) (hk : E.contains t = false) (hq : E.contains q = true)
    (hread : (D.getD t GATE_DEFAULT).lhs = .gate q ∨ (D.getD t GATE_DEFAULT).rhs = .gate q) :
    ((contract N E D).getD (idx E t) GATE_DEFAULT).lhs = .inp (N + E.idxOf q) ∨
      ((contract N E D).getD (idx E t) GATE_DEFAULT).rhs = .inp (N + E.idxOf q) := by
  have hqE : q ∈ E := List.contains_iff_mem.mp hq
  rw [contract_getD N E D ht hk]
  rcases hread with h | h
  · left
    show cwire N E (D.getD t GATE_DEFAULT).lhs = _
    rw [h]
    simp [cwire, hqE]
  · right
    show cwire N E (D.getD t GATE_DEFAULT).rhs = _
    rw [h]
    simp [cwire, hqE]

/-- **F1 with four XOR gates is impossible.** -/
theorem four_false {D : Circuit} (h : CritAt 4 1 D) (hX : Xcount D = 4) : False := by
  obtain ⟨v0, v1, v2, v3, v4, q0, q1, q2, q3, hvnd, hv0, hv1, hv2, hv3, hv4, hqnd,
    hR0, hR1, hR2, hR3⟩ := path h hX
  have hwf := h.minimal.wf
  have hD9 : D.length = 9 := by have := h.length_eq; omega
  obtain ⟨s0, hs0⟩ := hR0.2.1
  obtain ⟨s1, hs1⟩ := hR1.2.1
  obtain ⟨s2, hs2⟩ := hR2.2.1
  obtain ⟨s3, hs3⟩ := hR3.2.1
  obtain ⟨g01, g02, g03, g12, g13, g23⟩ := ne_of_nodup4 hqnd
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := ne_of_nodup5 hvnd
  let E : List Nat := [q0, q1, q2, q3]
  have hmemE : ∀ g, g ∈ E ↔ g = q0 ∨ g = q1 ∨ g = q2 ∨ g = q3 := by
    intro g
    simp [E]
  have hElt : ∀ g ∈ E, g < D.length := by
    intro g hg
    rcases (hmemE g).mp hg with e | e | e | e <;> rw [e]
    · exact hR0.1
    · exact hR1.1
    · exact hR2.1
    · exact hR3.1
  -- every XOR gate is an edge
  have hxorE : ∀ g, g < D.length → (∃ s, (D.getD g GATE_DEFAULT).fn = .xorLike s) → g ∈ E := by
    intro g hg ⟨s, hfg⟩
    apply Classical.byContradiction
    intro hgE
    have hnd5 : (g :: E).Nodup := List.nodup_cons.mpr ⟨hgE, hqnd⟩
    have hsub : ∀ a, a ∈ g :: E → a ∈ L4R9ListCore.xorPositions D := by
      intro a ha
      rcases List.mem_cons.mp ha with e | ha
      · rw [e]
        exact L4R9ListCore.mem_xorPositions D hg hfg
      · rcases (hmemE a).mp ha with e | e | e | e <;> rw [e]
        · exact L4R9ListCore.mem_xorPositions D hR0.1 hs0
        · exact L4R9ListCore.mem_xorPositions D hR1.1 hs1
        · exact L4R9ListCore.mem_xorPositions D hR2.1 hs2
        · exact L4R9ListCore.mem_xorPositions D hR3.1 hs3
    have := L4R9ListCore.nodup_subset_length_le _ _ hnd5 hsub
    rw [L4R9ListCore.xorPositions_length] at this
    simp [E] at this
    omega
  have hkeptAnd : ∀ g, g < D.length → E.contains g = false →
      ∃ α β γ, (D.getD g GATE_DEFAULT).fn = .andLike α β γ := by
    intro g hg hk
    cases hfn : (D.getD g GATE_DEFAULT).fn with
    | andLike α β γ => exact ⟨α, β, γ, rfl⟩
    | xorLike s =>
        have hc := List.contains_iff_mem.mpr (hxorE g hg ⟨s, hfn⟩)
        rw [hk] at hc
        cases hc
  -- an edge reads no gate
  have hedge_nogate : ∀ q g, q ∈ E → (D.getD q GATE_DEFAULT).lhs ≠ .gate g ∧
      (D.getD q GATE_DEFAULT).rhs ≠ .gate g := by
    intro q g hq
    have hR : ∃ a b, Reads D q a b := by
      rcases (hmemE q).mp hq with e | e | e | e <;> rw [e]
      · exact ⟨v0, v1, hR0⟩
      · exact ⟨v1, v2, hR1⟩
      · exact ⟨v2, v3, hR2⟩
      · exact ⟨v3, v4, hR3⟩
    obtain ⟨a, b, _, _, hr⟩ := hR
    rcases hr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr] <;>
      exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
  -- the last gate is kept
  have hlast : E.contains (D.length - 1) = false := by
    cases hc : E.contains (D.length - 1)
    · rfl
    · exfalso
      have hmem := List.contains_iff_mem.mp hc
      obtain ⟨a, b, s, hab, hRl, hfl⟩ : ∃ a b s, a ≠ b ∧ Reads D (D.length - 1) a b ∧
          (D.getD (D.length - 1) GATE_DEFAULT).fn = .xorLike s := by
        rcases (hmemE _).mp hmem with e | e | e | e <;> rw [e]
        · exact ⟨v0, v1, s0, h01, hR0, hs0⟩
        · exact ⟨v1, v2, s1, h12, hR1, hs1⟩
        · exact ⟨v2, v3, s2, h23, hR2, hs2⟩
        · exact ⟨v3, v4, s3, h34, hR3, hs3⟩
      obtain ⟨cc, hcc, hccn⟩ := exists_outside [a, b] (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hccn
      have hval := reads_value hwf hRl hfl
      have o0 : circuitOutput D (fun _ => false) = false := by
        rw [computes5 h]
        simp [MOD, popcountBelow_false]
      have o1 : circuitOutput D (upd (fun _ => false) cc true) = true := by
        have hp := popcountBelow_upd_lt 5 cc hcc true (fun _ => false)
        rw [popcountBelow_false] at hp
        have h1 : popcountBelow 5 (upd (fun _ => false) cc true) = 1 := by simpa using hp
        rw [computes5 h]
        simp [MOD, h1]
      have heq : (runCircuitAux (fun _ => false) [] D).getD (D.length - 1) false =
          (runCircuitAux (upd (fun _ => false) cc true) [] D).getD (D.length - 1) false := by
        rw [hval, hval, upd_ne _ (fun e => hccn.1 e.symm), upd_ne _ (fun e => hccn.2 e.symm)]
      rw [← output_eq_getD_last D _ (by omega), ← output_eq_getD_last D _ (by omega), o0, o1]
        at heq
      cases heq
  -- positions of the edges
  have hi0 : E.idxOf q0 = 0 := List.idxOf_cons_self
  have hi1 : E.idxOf q1 = 1 := by
    simp [E, List.idxOf, List.findIdx_cons, Bool.cond_eq_ite, beq_iff_eq, g01]
  have hi2 : E.idxOf q2 = 2 := by
    simp [E, List.idxOf, List.findIdx_cons, Bool.cond_eq_ite, beq_iff_eq, g02, g12]
  have hi3 : E.idxOf q3 = 3 := by
    simp [E, List.idxOf, List.findIdx_cons, Bool.cond_eq_ite, beq_iff_eq, g03, g13, g23]
  -- the contracted circuit
  let K := contract 5 E D
  have hKwf : WFFrom 0 K := contract_wf 5 E hwf
  have hKlen : K.length = 5 := by
    have h1 := contract_length 5 E D hqnd hElt
    have h2 : E.length = 4 := rfl
    show (contract 5 E D).length = 5
    omega
  have hKX : Xcount K = 0 := by
    unfold Xcount
    apply filter_length_zero_of_forall_false
    intro gd hgd
    have hgd' : gd ∈ (keep E D.length).map (fun g => cgate 5 E (D.getD g GATE_DEFAULT)) := hgd
    obtain ⟨g, hgk, hge⟩ := List.mem_map.mp hgd'
    obtain ⟨hgr, hgf⟩ := List.mem_filter.mp hgk
    have hgL := List.mem_range.mp hgr
    have hkE : E.contains g = false := by
      cases hc : E.contains g
      · rfl
      · rw [hc] at hgf
        cases hgf
    obtain ⟨α, β, γ, hfn⟩ := hkeptAnd g hgL hkE
    rw [← hge]
    show (match (D.getD g GATE_DEFAULT).fn with
      | .xorLike _ => true | .andLike _ _ _ => false) = false
    rw [hfn]
  have hinp : ∀ (x y : Nat → Bool) g, g < D.length → E.contains g = false → ∀ i,
      ((D.getD g GATE_DEFAULT).lhs = .inp i ∨ (D.getD g GATE_DEFAULT).rhs = .inp i) →
        y i = x i := by
    intro x y g hg hk i hi
    obtain ⟨α, β, γ, hfn⟩ := hkeptAnd g hg hk
    exact (h.K1 g hg α β γ hfn i hi).elim
  -- the contracted circuit computes the edge function
  have hKcomp : ∀ y, circuitOutput K y = G s0 s1 s2 s3 y := by
    intro y
    let P1 := xor (y 5) s0
    let P2 := xor P1 (xor (y 6) s1)
    let P3 := xor P2 (xor (y 7) s2)
    let P4 := xor P3 (xor (y 8) s3)
    let x : Nat → Bool := fun i => if i = v1 then P1 else if i = v2 then P2 else
      if i = v3 then P3 else if i = v4 then P4 else false
    have x0 : x v0 = false := by simp [x, h01, h02, h03, h04]
    have x1 : x v1 = P1 := by simp [x]
    have x2 : x v2 = P2 := by simp [x, Ne.symm h12]
    have x3 : x v3 = P3 := by simp [x, Ne.symm h13, Ne.symm h23]
    have x4 : x v4 = P4 := by simp [x, Ne.symm h14, Ne.symm h24, Ne.symm h34]
    have e0 : (runCircuitAux x [] D).getD q0 false = y 5 := by
      rw [reads_value hwf hR0 hs0 x, x0, x1]
      exact xor_path0 (y 5) s0
    have e1 : (runCircuitAux x [] D).getD q1 false = y 6 := by
      rw [reads_value hwf hR1 hs1 x, x1, x2]
      exact xor_path P1 (y 6) s1
    have e2 : (runCircuitAux x [] D).getD q2 false = y 7 := by
      rw [reads_value hwf hR2 hs2 x, x2, x3]
      exact xor_path P2 (y 7) s2
    have e3 : (runCircuitAux x [] D).getD q3 false = y 8 := by
      rw [reads_value hwf hR3 hs3 x, x3, x4]
      exact xor_path P3 (y 8) s3
    rw [contract_output 5 E hwf (by omega) hlast x y (hinp x y) (fun g _ hc => by
      rcases (hmemE g).mp (List.contains_iff_mem.mp hc) with e | e | e | e <;> rw [e]
      · rw [hi0, e0]
      · rw [hi1, e1]
      · rw [hi2, e2]
      · rw [hi3, e3])]
    rw [computes5 h x]
    unfold MOD
    rw [popcount_path hvnd hv0 hv1 hv2 hv3 hv4 x, x0, x1, x2, x3, x4]
    show decide ((0 + bn P1 + bn P2 + bn P3 + bn P4) % 3 = 1 % 3) = _
    rw [Nat.zero_add]
    rfl
  -- a reader `R` of the edge `q₁` is kept, hence an AND gate reading input 6 of `K`
  have hq1E : E.contains q1 = true :=
    List.contains_iff_mem.mpr ((hmemE q1).mpr (Or.inr (Or.inl rfl)))
  have hq1last : q1 + 1 < D.length := by
    have := hR1.1
    have hne : q1 ≠ D.length - 1 := by
      intro e
      rw [e] at hq1E
      rw [hq1E] at hlast
      cases hlast
    omega
  obtain ⟨R, hRl, hRread⟩ := L4R4ConeANDResidualClosed.exists_reader_of_pos
    (gates_live_of_lengthMinimal h.minimal q1 hq1last)
  have hRm : R ∈ gateReaders D q1 := List.mem_filter.mpr ⟨List.mem_range.mpr hRl, hRread⟩
  obtain ⟨_, hread⟩ := mem_gateReaders hRm
  rw [← getD_eq_get_of_lt D R hRl GATE_DEFAULT] at hread
  have hkR : E.contains R = false := by
    cases hc : E.contains R
    · rfl
    · exfalso
      obtain ⟨hl, hr⟩ := hedge_nogate R q1 (List.contains_iff_mem.mp hc)
      rcases hread with e | e
      · exact hl e
      · exact hr e
  obtain ⟨α, β, γ, hfR⟩ := hkeptAnd R hRl hkR
  have hrK := contract_reads_edge (N := 5) hRl hkR hq1E hread
  rw [hi1] at hrK
  have hRK : idx E R < K.length := contract_idx_lt 5 E hRl hkR
  have hgetR := getD_eq_get_of_lt K (idx E R) hRK GATE_DEFAULT
  have hfnK : (K.getD (idx E R) GATE_DEFAULT).fn = .andLike α β γ := by
    rw [contract_getD 5 E D hRl hkR]
    exact hfR
  -- fixing input 6 at the value blocking `R` makes `R` constant
  obtain ⟨bb, hbb⟩ : ∃ bb, ((K.getD (idx E R) GATE_DEFAULT).lhs = .inp 6 ∧ bb = α) ∨
      ((K.getD (idx E R) GATE_DEFAULT).rhs = .inp 6 ∧ bb = β) := by
    rcases hrK with e | e
    · exact ⟨α, Or.inl ⟨e, rfl⟩⟩
    · exact ⟨β, Or.inr ⟨e, rfl⟩⟩
  have hop : ((K.getD (idx E R) GATE_DEFAULT).lhs = .inp 6 ∧ True) ∨
      (K.getD (idx E R) GATE_DEFAULT).rhs = .inp 6 := by
    rcases hbb with ⟨e, _⟩ | ⟨e, _⟩
    · exact Or.inl ⟨e, trivial⟩
    · exact Or.inr e
  rw [hgetR] at hfnK
  rw [hgetR] at hbb
  rw [hgetR] at hop
  have hconst := blocked_const hKwf (idx E R) hRK α β γ hfnK hop bb hbb
  -- `R` is not the output: otherwise the restriction `x₆ = bb` of `G` would be constant
  have hRnot : R ≠ D.length - 1 := by
    intro e
    have hKl := contract_last 5 E (D := D) (by omega) hlast
    have hRlast : idx E R = K.length - 1 := by
      show idx E R = (contract 5 E D).length - 1
      rw [hKl, ← e]
      omega
    have hout : ∀ z, G s0 s1 s2 s3 (upd z 6 bb) = γ := by
      intro z
      rw [← hKcomp, ← circuitOutput_fixInput,
        output_eq_getD_last (fixInput 6 bb K) z (by rw [fixInput_length]; omega),
        fixInput_length, ← hRlast]
      exact hconst z
    exact dep5 s0 s1 s2 s3 bb ((hout _).trans (hout _).symm)
  -- a reader `T` of `R` is kept as well; `R` and `T` degenerate
  obtain ⟨T, hTl, hTread⟩ := L4R4ConeANDResidualClosed.exists_reader_of_pos
    (gates_live_of_lengthMinimal h.minimal R (by omega))
  have hTm : T ∈ gateReaders D R := List.mem_filter.mpr ⟨List.mem_range.mpr hTl, hTread⟩
  obtain ⟨_, hTr⟩ := mem_gateReaders hTm
  rw [← getD_eq_get_of_lt D T hTl GATE_DEFAULT] at hTr
  have hTk : E.contains T = false := by
    cases hc : E.contains T
    · rfl
    · exfalso
      obtain ⟨hl, hr⟩ := hedge_nogate T R (List.contains_iff_mem.mp hc)
      rcases hTr with e | e
      · exact hl e
      · exact hr e
  have hRT : R < T := by
    have hok := L4R3ReplaceGateAt.WFFrom_getD_local 0 D hwf T hTl
    rcases hTr with e | e
    · have h' := hok.1
      rw [e] at h'
      simpa [wireRefOk] using h'
    · have h' := hok.2
      rw [e] at h'
      simpa [wireRefOk] using h'
  have hTK : idx E T < K.length := contract_idx_lt 5 E hTl hTk
  have hRE : R ∉ E := fun hm => by
    rw [List.contains_iff_mem.mpr hm] at hkR
    cases hkR
  have hw : cwire 5 E (.gate R) = .gate (idx E R) := by simp [cwire, hRE]
  have hTreadK : idx E T ∈ gateReaders (fixInput 6 bb K) (idx E R) := by
    rw [show fixInput 6 bb K = K.map (fixInputGate 6 bb) from rfl,
      gateReaders_map K (idx E R) _
        (fun gd => KnuthMenuLemmas.refsGateB_fixInputGate 6 bb gd (idx E R))]
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hTK, ?_⟩
    show refsGateB (K.getD (idx E T) GATE_DEFAULT) (idx E R) = true
    rw [contract_getD 5 E D hTl hTk]
    unfold refsGateB
    rcases hTr with e | e
    · show (cwire 5 E (D.getD T GATE_DEFAULT).lhs == Wire.gate (idx E R) ||
        cwire 5 E (D.getD T GATE_DEFAULT).rhs == Wire.gate (idx E R)) = true
      rw [e, hw]
      simp
    · show (cwire 5 E (D.getD T GATE_DEFAULT).lhs == Wire.gate (idx E R) ||
        cwire 5 E (D.getD T GATE_DEFAULT).rhs == Wire.gate (idx E R)) = true
      rw [e, hw]
      simp
  have hcone := cone_degen (WFFrom_fixInput 0 6 bb K hKwf) (idx E R)
    (by rw [fixInput_length]; exact hRK) γ hconst
  exact and_five_false hKwf hKX (by omega) s0 s1 s2 s3 hKcomp bb [idx E R, idx E T]
    (by simp [Nat.ne_of_lt (idx_lt_idx hRT hkR)]) (by simp) (fun q hq => by
      have hc := hcone q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with e | e <;> rw [e]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hTreadK)
      rw [fixInput_length] at hc
      exact hc)

theorem X_ge_five {D : Circuit} (h : CritAt 4 1 D) : 5 ≤ Xcount D := by
  have h4 := X_ge_four h
  apply Classical.byContradiction
  intro hlt
  exact four_false h (by omega)

end KnuthF1
