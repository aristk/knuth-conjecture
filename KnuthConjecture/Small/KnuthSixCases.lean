import KnuthConjecture.Small.KnuthSixProfile

set_option autoImplicit false
namespace KnuthSixProfile
open KnuthMenu KnuthMenuLemmas KnuthShortenTrack KnuthCritical KnuthCritTransfer
open KnuthHeightLemma KnuthInputAndBranch KnuthSixInputAnd
open L4GraphReducedMinimal L4ActualGraphCounts L4R4ConeANDResidualClosed

theorem MOD_succ_false {r n : Nat} {v : Nat → Bool} (h : MOD 3 (r + 1) n v = true) :
    MOD 3 r n v = false := by
  simp only [MOD, decide_eq_true_eq] at h
  simp only [MOD, decide_eq_false_iff_not]
  omega

/-- An XOR gate reading two inputs is not the output of a circuit for `MOD₃` on six inputs. -/
theorem pair_xor_not_last {r : Nat} {C : Circuit} (hwf : WFFrom 0 C)
    (hcomp : ∀ v, circuitOutput C v = MOD 3 r 6 v) {q i j : Nat} (hq : q < C.length)
    (hi : i < 6) (hj : j < 6) (hij : i ≠ j) {s : Bool}
    (hf : (C.getD q GATE_DEFAULT).fn = .xorLike s)
    (hp : KnuthMixedReaders.ReadsPair (C.getD q GATE_DEFAULT) i j) : q + 1 < C.length := by
  apply Classical.byContradiction
  intro hlast
  have hql : q = C.length - 1 := by omega
  have hout : ∀ v, MOD 3 r 6 v = xor (xor (v i) (v j)) s := by
    intro v
    rw [← hcomp v, output_eq_getD_last C v (by omega), ← hql, xor_val_ops hwf hq hf hp v]
    rfl
  obtain ⟨v1, h1i, h1j, h1⟩ := KnuthSix.MOD6_true_two_fixed r hi hj hij false false
  obtain ⟨v2, h2i, h2j, h2⟩ := KnuthSix.MOD6_true_two_fixed (r + 1) hi hj hij false false
  have h2' := MOD_succ_false h2
  rw [hout, h1i, h1j] at h1
  rw [hout, h2i, h2j, h1] at h2'
  cases h2'

/-- An XOR gate reading two inputs has exactly one reader. -/
theorem pair_xor_reader (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {S i j : Nat}
    (hS : S < C.length) (hi : i < 6) (hj : j < 6) (hij : i ≠ j) {s : Bool}
    (hf : (C.getD S GATE_DEFAULT).fn = .xorLike s)
    (hp : KnuthMixedReaders.ReadsPair (C.getD S GATE_DEFAULT) i j) :
    ∃ P, P < C.length ∧ refsGateB (C.getD P GATE_DEFAULT) S = true ∧
      ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) S = true → q = P := by
  have hlive := gates_live_of_lengthMinimal hmin S
    (pair_xor_not_last hmin.wf hmin.computes hS hi hj hij hf hp)
  have hpriv := KnuthSix.input_xor_private (by omega) hmin (KnuthSix.six_no_menu r hδ hlen)
    hS hi hj hij hf hp
  obtain ⟨P, hP, hPr⟩ := exists_reader_of_pos hlive
  exact ⟨P, hP, hPr, only_reader hpriv hP hPr⟩

/-- A list of XOR positions as long as `Xcount` contains every XOR gate. -/
theorem mem_of_xor_full {C : Circuit} (L : List Nat) (hnd : L.Nodup)
    (hL : ∀ k ∈ L, ∃ s : Bool, k < C.length ∧ (C.getD k GATE_DEFAULT).fn = .xorLike s)
    (hX : Xcount C ≤ L.length) {q : Nat} (hq : q < C.length) {s : Bool}
    (hf : (C.getD q GATE_DEFAULT).fn = .xorLike s) : q ∈ L := by
  apply Classical.byContradiction
  intro hn
  have h := L4R9ListCore.nodup_xor_positions_length_le C (q :: L)
    (List.nodup_cons.mpr ⟨hn, hnd⟩) (fun k hk => by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨s, hq, hf⟩
      · exact hL k hk)
  rw [List.length_cons] at h
  omega

/-- A shorter list of positions misses an XOR gate. -/
theorem exists_xor_not_mem {C : Circuit} (L : List Nat) (hlt : L.length < Xcount C) :
    ∃ q s, q < C.length ∧ (C.getD q GATE_DEFAULT).fn = .xorLike s ∧ q ∉ L := by
  apply Classical.byContradiction
  intro hno
  have hsub : ∀ k, k ∈ L4R9ListCore.xorPositions C → k ∈ L := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := List.mem_filter.mp hk
    have hkl := List.mem_range.mp hk1
    apply Classical.byContradiction
    intro hkL
    obtain ⟨fk, hfk⟩ : ∃ f, (C.getD k GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fk with
    | xorLike s => exact hno ⟨k, s, hkl, hfk, hkL⟩
    | andLike a b c =>
        have hfalse : L4Parity.isXorGateB (C.getD k GATE_DEFAULT) = false := by
          unfold L4Parity.isXorGateB
          rw [hfk]
        rw [hfalse] at hk2
        cases hk2
  have hle := L4R9ListCore.nodup_subset_length_le _ L (L4R9ListCore.xorPositions_nodup C) hsub
  rw [L4R9ListCore.xorPositions_length] at hle
  omega

theorem not_isInp_gate (k : Nat) : ¬ KnuthAnchor.IsInp (.gate k) :=
  fun ⟨_, h⟩ => Wire.noConfusion h

theorem inpAfter_inp (S : Nat) (V : Wire) (j : Nat) : InpAfter S V (.inp j) := Or.inl ⟨j, rfl⟩

theorem not_inpAfter_gate {S k : Nat} {V : Wire} (h : k ≠ S ∨ ¬ KnuthAnchor.IsInp V) :
    ¬ InpAfter S V (.gate k) := by
  rintro (⟨_, hj⟩ | ⟨hk, hV⟩)
  · cases hj
  · cases hk
    rcases h with h | h
    · exact h rfl
    · exact h hV

theorem inpAfter_gateV {S R : Nat} {w : Wire} : InpAfter S (.gate R) w ↔ KnuthAnchor.IsInp w := by
  constructor
  · rintro (h | ⟨_, hV⟩)
    · exact h
    · exact absurd hV (not_isInp_gate R)
  · exact Or.inl

theorem inpAfter_of_ne {S : Nat} {V w : Wire} (hw : w ≠ .gate S) :
    InpAfter S V w ↔ KnuthAnchor.IsInp w := by
  constructor
  · rintro (h | ⟨he, _⟩)
    · exact h
    · exact absurd he hw
  · exact Or.inl

theorem not_anc_both {D : Circuit} {S : Nat} {V : Wire} {q : Nat}
    (h1 : InpAfter S V (D.getD q GATE_DEFAULT).lhs) (h2 : InpAfter S V (D.getD q GATE_DEFAULT).rhs) :
    ¬ AncAfter D S V q := fun ⟨_, hiff⟩ => hiff.mp h1 h2

theorem not_anc_neither {D : Circuit} {S : Nat} {V : Wire} {q : Nat}
    (h1 : ¬ InpAfter S V (D.getD q GATE_DEFAULT).lhs)
    (h2 : ¬ InpAfter S V (D.getD q GATE_DEFAULT).rhs) : ¬ AncAfter D S V q :=
  fun ⟨_, hiff⟩ => h1 (hiff.mpr h2)

theorem not_anc_pair {D : Circuit} {S : Nat} {V : Wire} {q a b : Nat}
    (hp : KnuthMixedReaders.ReadsPair (D.getD q GATE_DEFAULT) a b) : ¬ AncAfter D S V q := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact not_anc_both (by rw [h1]; exact inpAfter_inp S V a) (by rw [h2]; exact inpAfter_inp S V b)
  · exact not_anc_both (by rw [h1]; exact inpAfter_inp S V b) (by rw [h2]; exact inpAfter_inp S V a)

theorem not_anc_gates {D : Circuit} {S : Nat} {V : Wire} {q k1 k2 : Nat}
    (hl : (D.getD q GATE_DEFAULT).lhs = .gate k1) (hr : (D.getD q GATE_DEFAULT).rhs = .gate k2)
    (h1 : k1 ≠ S ∨ ¬ KnuthAnchor.IsInp V) (h2 : k2 ≠ S ∨ ¬ KnuthAnchor.IsInp V) :
    ¬ AncAfter D S V q :=
  not_anc_neither (by rw [hl]; exact not_inpAfter_gate h1) (by rw [hr]; exact not_inpAfter_gate h2)

theorem anc_of_inp_gate {D : Circuit} {S : Nat} {V : Wire} {q j k : Nat} {s : Bool}
    (hf : (D.getD q GATE_DEFAULT).fn = .xorLike s)
    (hops : ((D.getD q GATE_DEFAULT).lhs = .inp j ∧ (D.getD q GATE_DEFAULT).rhs = .gate k) ∨
      ((D.getD q GATE_DEFAULT).lhs = .gate k ∧ (D.getD q GATE_DEFAULT).rhs = .inp j))
    (hk : k ≠ S ∨ ¬ KnuthAnchor.IsInp V) : AncAfter D S V q := by
  refine ⟨⟨s, hf⟩, ?_⟩
  rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨fun _ => not_inpAfter_gate hk, fun _ => inpAfter_inp S V j⟩
  · exact ⟨fun h => absurd h (not_inpAfter_gate hk), fun h => absurd (inpAfter_inp S V j) h⟩

theorem anc_of_side {D : Circuit} {S k : Nat} {V : Wire} {q : Nat} {s : Bool}
    (hf : (D.getD q GATE_DEFAULT).fn = .xorLike s) (hV : KnuthAnchor.IsInp V)
    (hops : ((D.getD q GATE_DEFAULT).lhs = .gate S ∧ (D.getD q GATE_DEFAULT).rhs = .gate k) ∨
      ((D.getD q GATE_DEFAULT).lhs = .gate k ∧ (D.getD q GATE_DEFAULT).rhs = .gate S))
    (hk : k ≠ S) : AncAfter D S V q := by
  have hS : InpAfter S V (.gate S) := Or.inr ⟨rfl, hV⟩
  refine ⟨⟨s, hf⟩, ?_⟩
  rcases hops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨fun _ => not_inpAfter_gate (Or.inl hk), fun _ => hS⟩
  · exact ⟨fun h => absurd h (not_inpAfter_gate (Or.inl hk)), fun h => absurd hS h⟩

/-- An anchor of the first census that does not read `S1` is an anchor of a gate side. -/
theorem anc_transfer {D : Circuit} {S1 S2 R2 : Nat} {V1 : Wire} {q : Nat}
    (h : AncAfter D S1 V1 q) (hl : (D.getD q GATE_DEFAULT).lhs ≠ .gate S1)
    (hr : (D.getD q GATE_DEFAULT).rhs ≠ .gate S1) : AncAfter D S2 (.gate R2) q := by
  obtain ⟨hx, hiff⟩ := h
  refine ⟨hx, ?_⟩
  rw [inpAfter_gateV, inpAfter_gateV]
  rwa [inpAfter_of_ne hl, inpAfter_of_ne hr] at hiff

theorem nodup3_parts {a b c : Nat} (h : [a, b, c].Nodup) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2.1⟩

theorem not_mem3 {q a b c : Nat} (h : q ∉ [a, b, c]) : q ≠ a ∧ q ≠ b ∧ q ≠ c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

/-- **An input side.** If `S = i ⊕ c` reads two inputs and no AND gate reads it (K1), its only
reader is an XOR gate `S ⊕ U` with a gate `U ≠ S`: an input `U` would be a private chain. -/
theorem input_side (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hchain : ∀ q p a b c, ¬ ChainAt C q p a b c) {S i c : Nat} (hS : S < C.length)
    (hi : i < 6) (hc : c < 6) (hic : i ≠ c) {s : Bool}
    (hf : (C.getD S GATE_DEFAULT).fn = .xorLike s)
    (hp : KnuthMixedReaders.ReadsPair (C.getD S GATE_DEFAULT) i c)
    (hK1 : ∀ q, q < C.length → isAndFn (C.getD q GATE_DEFAULT).fn = true →
      refsGateB (C.getD q GATE_DEFAULT) S = true → False) :
    ∃ P U sP, P < C.length ∧ (C.getD P GATE_DEFAULT).fn = .xorLike sP ∧
      (((C.getD P GATE_DEFAULT).lhs = .gate S ∧ (C.getD P GATE_DEFAULT).rhs = .gate U) ∨
        ((C.getD P GATE_DEFAULT).lhs = .gate U ∧ (C.getD P GATE_DEFAULT).rhs = .gate S)) ∧
      U ≠ S ∧ ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) S = true → q = P := by
  obtain ⟨P, hP, hPr, honly⟩ := pair_xor_reader r hδ hmin hlen hS hi hc hic hf hp
  have hprof := MOD3_profile r 6 (by omega)
  have hPc := no_const_operand_of_lengthMinimal hmin hprof hP
  have hPd := no_duplicate_operand_of_lengthMinimal hmin hprof hP
  rw [← getD_ops hP] at hPc hPd
  obtain ⟨sP, hfP⟩ : ∃ sP, (C.getD P GATE_DEFAULT).fn = .xorLike sP := by
    obtain ⟨fP, hfP⟩ : ∃ f, (C.getD P GATE_DEFAULT).fn = f := ⟨_, rfl⟩
    cases fP with
    | xorLike sP => exact ⟨sP, hfP⟩
    | andLike a b cc => exact (hK1 P hP (by rw [hfP]; rfl) hPr).elim
  have hch : ∀ j, (((C.getD P GATE_DEFAULT).lhs = .gate S ∧
      (C.getD P GATE_DEFAULT).rhs = .inp j) ∨
      ((C.getD P GATE_DEFAULT).lhs = .inp j ∧ (C.getD P GATE_DEFAULT).rhs = .gate S)) → False := by
    intro j hj
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hchain S P i c j ⟨hS, hP, ⟨s, hf⟩, h1, h2, ⟨sP, hfP⟩, hj, honly⟩
    · exact hchain S P c i j ⟨hS, hP, ⟨s, hf⟩, h1, h2, ⟨sP, hfP⟩, hj, honly⟩
  rcases KnuthCritTransfer.reads_of_refsGateB hPr with h1 | h1
  · obtain ⟨W, hW⟩ : ∃ W, (C.getD P GATE_DEFAULT).rhs = W := ⟨_, rfl⟩
    cases W with
    | const b => exact (hPc (Or.inr ⟨b, hW⟩)).elim
    | inp j => exact (hch j (Or.inl ⟨h1, hW⟩)).elim
    | gate U =>
        refine ⟨P, U, sP, hP, hfP, Or.inl ⟨h1, hW⟩, fun he => hPd ?_, honly⟩
        rw [h1, hW, he]
  · obtain ⟨W, hW⟩ : ∃ W, (C.getD P GATE_DEFAULT).lhs = W := ⟨_, rfl⟩
    cases W with
    | const b => exact (hPc (Or.inl ⟨b, hW⟩)).elim
    | inp j => exact (hch j (Or.inr ⟨hW, h1⟩)).elim
    | gate U =>
        refine ⟨P, U, sP, hP, hfP, Or.inr ⟨hW, h1⟩, fun he => hPd ?_, honly⟩
        rw [h1, hW, he]

/-- The gates `Q`, `G` and a third gate `S` read by an XOR gate `P` that `T` would equal. -/
theorem ne_T_of_reads {C : Circuit} {P T Q G S : Nat}
    (hTops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q))
    (hPS : (C.getD P GATE_DEFAULT).lhs = .gate S ∨ (C.getD P GATE_DEFAULT).rhs = .gate S)
    (hSQ : S ≠ Q) (hSG : S ≠ G) {U : Nat}
    (hPU : ((C.getD P GATE_DEFAULT).lhs = .gate S ∧ (C.getD P GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD P GATE_DEFAULT).lhs = .gate U ∧ (C.getD P GATE_DEFAULT).rhs = .gate S)) :
    P ≠ T := by
  intro he
  rw [he] at hPU
  rcases hPU with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hTops with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h1] at h3; cases h3; exact hSQ rfl
  · rw [h1] at h3; cases h3; exact hSG rfl
  · rw [h2] at h4; cases h4; exact hSG rfl
  · rw [h2] at h4; cases h4; exact hSQ rfl

/-- `T` reads no input. -/
theorem ne_T_of_inp {C : Circuit} {T Q G q i : Nat}
    (hTops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q))
    (hq : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    q ≠ T := by
  intro he
  rw [he] at hq
  rcases hTops with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with h3 | h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3

/-- A gate with two gate operands is not a gate reading an input. -/
theorem ne_of_gates_inp {C : Circuit} {P q k1 k2 i : Nat}
    (hP : ((C.getD P GATE_DEFAULT).lhs = .gate k1 ∧ (C.getD P GATE_DEFAULT).rhs = .gate k2) ∨
      ((C.getD P GATE_DEFAULT).lhs = .gate k2 ∧ (C.getD P GATE_DEFAULT).rhs = .gate k1))
    (hq : (C.getD q GATE_DEFAULT).lhs = .inp i ∨ (C.getD q GATE_DEFAULT).rhs = .inp i) :
    P ≠ q := by
  intro he
  rw [he] at hP
  rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with h3 | h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3

theorem lt_of_ops {C : Circuit} (hwf : WFFrom 0 C) {P k1 k2 : Nat} (hP : P < C.length)
    (hops : ((C.getD P GATE_DEFAULT).lhs = .gate k1 ∧ (C.getD P GATE_DEFAULT).rhs = .gate k2) ∨
      ((C.getD P GATE_DEFAULT).lhs = .gate k2 ∧ (C.getD P GATE_DEFAULT).rhs = .gate k1)) :
    k1 < P := by
  apply gate_operand_lt hwf hP
  rcases hops with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

theorem caseB_core {C : Circuit} (hwf : WFFrom 0 C) (hX : Xcount C = 7)
    {S1 S2 G T Q P U i2 R2 : Nat} {V1 : Wire} (hV1 : KnuthAnchor.IsInp V1)
    (hS1 : S1 < C.length) {s1 : Bool} (hfS1 : (C.getD S1 GATE_DEFAULT).fn = .xorLike s1)
    {j1 k1 : Nat} (hS1l : (C.getD S1 GATE_DEFAULT).lhs = .inp j1)
    (hS1r : (C.getD S1 GATE_DEFAULT).rhs = .inp k1)
    (hP : P < C.length) {sP : Bool} (hfP : (C.getD P GATE_DEFAULT).fn = .xorLike sP)
    (hPops : ((C.getD P GATE_DEFAULT).lhs = .gate S1 ∧ (C.getD P GATE_DEFAULT).rhs = .gate U) ∨
      ((C.getD P GATE_DEFAULT).lhs = .gate U ∧ (C.getD P GATE_DEFAULT).rhs = .gate S1))
    (hUS : U ≠ S1)
    (honly : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) S1 = true → q = P)
    (hS2 : S2 < C.length) {s2 : Bool} (hfS2 : (C.getD S2 GATE_DEFAULT).fn = .xorLike s2)
    (hS2ops : ((C.getD S2 GATE_DEFAULT).lhs = .inp i2 ∧ (C.getD S2 GATE_DEFAULT).rhs = .gate R2) ∨
      ((C.getD S2 GATE_DEFAULT).lhs = .gate R2 ∧ (C.getD S2 GATE_DEFAULT).rhs = .inp i2))
    (hQ : Q < C.length) {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ)
    {a b : Nat} (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b)
    (hT : T < C.length) {sT : Bool} (hfT : (C.getD T GATE_DEFAULT).fn = .xorLike sT)
    (hTops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q))
    {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ) (hQS1 : Q ≠ S1)
    (hanc1 : ∀ q0, q0 < C.length → q0 ∉ [S1, G, T] → AncAfter C S1 V1 q0 →
      ∃ q1 q2, q1 < C.length ∧ q1 ∉ [S1, G, T] ∧ AncAfter C S1 V1 q1 ∧
        q2 < C.length ∧ q2 ∉ [S1, G, T] ∧ AncAfter C S1 V1 q2 ∧ [q0, q1, q2].Nodup)
    (hanc2 : ∀ q0, q0 < C.length → q0 ∉ [S2, G, T] → AncAfter C S2 (.gate R2) q0 →
      ∃ q1 q2, q1 < C.length ∧ q1 ∉ [S2, G, T] ∧ AncAfter C S2 (.gate R2) q1 ∧
        q2 < C.length ∧ q2 ∉ [S2, G, T] ∧ AncAfter C S2 (.gate R2) q2 ∧ [q0, q1, q2].Nodup) :
    False := by
  have hS1G : S1 ≠ G := by intro he; rw [he, hfG] at hfS1; cases hfS1
  have hS1T : S1 ≠ T := ne_T_of_inp hTops (Or.inl hS1l)
  have hS2T : S2 ≠ T := by
    rcases hS2ops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ne_T_of_inp hTops (Or.inl h1)
    · exact ne_T_of_inp hTops (Or.inr h2)
  have hS2G : S2 ≠ G := by intro he; rw [he, hfG] at hfS2; cases hfS2
  have hS1S2 : S1 ≠ S2 := by
    intro he
    rw [← he] at hS2ops
    rcases hS2ops with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [hS1r] at h2; cases h2
    · rw [hS1l] at h1; cases h1
  have hQT : Q ≠ T := by
    have := lt_of_ops hwf hT hTops
    omega
  have hQG : Q ≠ G := by intro he; rw [he, hfG] at hfQ; cases hfQ
  have hS2Q : S2 ≠ Q := by
    intro he
    rw [he] at hS2ops
    rcases hQr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hS2ops with ⟨_, h2⟩ | ⟨h1, _⟩
    · rw [h4] at h2; cases h2
    · rw [h3] at h1; cases h1
    · rw [h4] at h2; cases h2
    · rw [h3] at h1; cases h1
  have hPS1 : P ≠ S1 := by
    have := lt_of_ops hwf hP hPops
    omega
  have hPG : P ≠ G := by intro he; rw [he, hfG] at hfP; cases hfP
  have hPT : P ≠ T := ne_T_of_reads hTops (by
    rcases hPops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2) (Ne.symm hQS1) hS1G hPops
  have hPQ : P ≠ Q := ne_of_gates_inp hPops hQr.reads_left
  have hPS2 : P ≠ S2 := by
    rcases hS2ops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ne_of_gates_inp hPops (Or.inl h1)
    · exact ne_of_gates_inp hPops (Or.inr h2)
  have hancP : AncAfter C S1 V1 P := anc_of_side hfP hV1 hPops hUS
  obtain ⟨q1, q2, hq1, hq1S, ha1, hq2, hq2S, ha2, hnd⟩ :=
    hanc1 P hP (by simp [hPS1, hPG, hPT]) hancP
  obtain ⟨hPq1, hPq2, hq12⟩ := nodup3_parts hnd
  have nS1 : ¬ AncAfter C S2 (.gate R2) S1 :=
    not_anc_both (by rw [hS1l]; exact inpAfter_inp _ _ _) (by rw [hS1r]; exact inpAfter_inp _ _ _)
  have nQ : ¬ AncAfter C S2 (.gate R2) Q := not_anc_pair hQr
  have nQ1 : ¬ AncAfter C S1 V1 Q := not_anc_pair hQr
  have nP : ¬ AncAfter C S2 (.gate R2) P := by
    rcases hPops with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact not_anc_gates h1 h2 (Or.inr (not_isInp_gate R2)) (Or.inr (not_isInp_gate R2))
    · exact not_anc_gates h1 h2 (Or.inr (not_isInp_gate R2)) (Or.inr (not_isInp_gate R2))
  have key : ∀ W, W < C.length → W ∉ [S1, G, T] → AncAfter C S1 V1 W → P ≠ W → W ≠ S2 →
      False := by
    intro W hW hWS haW hPW hWS2
    obtain ⟨hWS1, hWG, hWT⟩ := not_mem3 hWS
    have hWl : (C.getD W GATE_DEFAULT).lhs ≠ .gate S1 :=
      fun h => hPW (honly W hW (KnuthCritical.refsGateB_of_lhs h)).symm
    have hWr : (C.getD W GATE_DEFAULT).rhs ≠ .gate S1 :=
      fun h => hPW (honly W hW (KnuthCritical.refsGateB_of_rhs h)).symm
    have haW2 : AncAfter C S2 (.gate R2) W := anc_transfer haW hWl hWr
    have hQW : Q ≠ W := fun h => nQ1 (h ▸ haW)
    obtain ⟨r1, r2, hr1, hr1S, hb1, hr2, hr2S, hb2, hnd2⟩ :=
      hanc2 W hW (by simp [hWS2, hWG, hWT]) haW2
    obtain ⟨hWr1, hWr2, hr12⟩ := nodup3_parts hnd2
    obtain ⟨hr1S2, hr1G, hr1T⟩ := not_mem3 hr1S
    obtain ⟨hr2S2, hr2G, hr2T⟩ := not_mem3 hr2S
    have hS1r1 : S1 ≠ r1 := fun h => nS1 (h ▸ hb1)
    have hS1r2 : S1 ≠ r2 := fun h => nS1 (h ▸ hb2)
    have hQr1 : Q ≠ r1 := fun h => nQ (h ▸ hb1)
    have hQr2 : Q ≠ r2 := fun h => nQ (h ▸ hb2)
    have hPr1 : P ≠ r1 := fun h => nP (h ▸ hb1)
    have hPr2 : P ≠ r2 := fun h => nP (h ▸ hb2)
    have h8 := L4R9ListCore.nodup_xor_positions_length_le C [S1, S2, T, Q, P, W, r1, r2]
      (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hS1S2, hS1T, Ne.symm hQS1, Ne.symm hPS1, Ne.symm hWS1, hS1r1, hS1r2⟩,
          ⟨hS2T, hS2Q, Ne.symm hPS2, Ne.symm hWS2, Ne.symm hr1S2, Ne.symm hr2S2⟩,
          ⟨Ne.symm hQT, Ne.symm hPT, Ne.symm hWT, Ne.symm hr1T, Ne.symm hr2T⟩,
          ⟨Ne.symm hPQ, hQW, hQr1, hQr2⟩, ⟨hPW, hPr1, hPr2⟩, ⟨hWr1, hWr2⟩, hr12⟩)
      (by
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨s1, hS1, hfS1⟩
        · exact ⟨s2, hS2, hfS2⟩
        · exact ⟨sT, hT, hfT⟩
        · exact ⟨sQ, hQ, hfQ⟩
        · exact ⟨sP, hP, hfP⟩
        · obtain ⟨⟨s, hs⟩, _⟩ := haW
          exact ⟨s, hW, hs⟩
        · obtain ⟨⟨s, hs⟩, _⟩ := hb1
          exact ⟨s, hr1, hs⟩
        · obtain ⟨⟨s, hs⟩, _⟩ := hb2
          exact ⟨s, hr2, hs⟩)
    simp only [List.length_cons, List.length_nil] at h8
    omega
  by_cases h1 : q1 = S2
  · exact key q2 hq2 hq2S ha2 hPq2 (fun h => hq12 (h1.trans h.symm))
  · exact key q1 hq1 hq1S ha1 hPq1 h1

theorem caseC_core {C : Circuit} (hwf : WFFrom 0 C) (hX : Xcount C = 7)
    {Sx Sy G T Q Px Ux Py Uy : Nat} {Vx : Wire} (hVx : KnuthAnchor.IsInp Vx)
    (hSx : Sx < C.length) {sx : Bool} (hfSx : (C.getD Sx GATE_DEFAULT).fn = .xorLike sx)
    {jx kx : Nat} (hSxl : (C.getD Sx GATE_DEFAULT).lhs = .inp jx)
    (hSxr : (C.getD Sx GATE_DEFAULT).rhs = .inp kx)
    (hSy : Sy < C.length) {sy : Bool} (hfSy : (C.getD Sy GATE_DEFAULT).fn = .xorLike sy)
    {jy ky : Nat} (hSyl : (C.getD Sy GATE_DEFAULT).lhs = .inp jy)
    (hSyr : (C.getD Sy GATE_DEFAULT).rhs = .inp ky)
    (hPx : Px < C.length) {sPx : Bool} (hfPx : (C.getD Px GATE_DEFAULT).fn = .xorLike sPx)
    (hPxops : ((C.getD Px GATE_DEFAULT).lhs = .gate Sx ∧ (C.getD Px GATE_DEFAULT).rhs = .gate Ux) ∨
      ((C.getD Px GATE_DEFAULT).lhs = .gate Ux ∧ (C.getD Px GATE_DEFAULT).rhs = .gate Sx))
    (hUx : Ux ≠ Sx)
    (honlyx : ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) Sx = true → q = Px)
    (hPy : Py < C.length) {sPy : Bool} (hfPy : (C.getD Py GATE_DEFAULT).fn = .xorLike sPy)
    (hPyops : ((C.getD Py GATE_DEFAULT).lhs = .gate Sy ∧ (C.getD Py GATE_DEFAULT).rhs = .gate Uy) ∨
      ((C.getD Py GATE_DEFAULT).lhs = .gate Uy ∧ (C.getD Py GATE_DEFAULT).rhs = .gate Sy))
    (hPxy : Px ≠ Py)
    (hQ : Q < C.length) {sQ : Bool} (hfQ : (C.getD Q GATE_DEFAULT).fn = .xorLike sQ)
    {a b : Nat} (hQr : KnuthMixedReaders.ReadsPair (C.getD Q GATE_DEFAULT) a b)
    (hT : T < C.length) {sT : Bool} (hfT : (C.getD T GATE_DEFAULT).fn = .xorLike sT)
    (hTops : ((C.getD T GATE_DEFAULT).lhs = .gate Q ∧ (C.getD T GATE_DEFAULT).rhs = .gate G) ∨
      ((C.getD T GATE_DEFAULT).lhs = .gate G ∧ (C.getD T GATE_DEFAULT).rhs = .gate Q))
    {α β γ : Bool} (hfG : (C.getD G GATE_DEFAULT).fn = .andLike α β γ)
    (hQSx : Q ≠ Sx) (hQSy : Q ≠ Sy) (hSxy : Sx ≠ Sy)
    (hanc : ∀ q0, q0 < C.length → q0 ∉ [Sx, G, T] → AncAfter C Sx Vx q0 →
      ∃ q1 q2, q1 < C.length ∧ q1 ∉ [Sx, G, T] ∧ AncAfter C Sx Vx q1 ∧
        q2 < C.length ∧ q2 ∉ [Sx, G, T] ∧ AncAfter C Sx Vx q2 ∧ [q0, q1, q2].Nodup) :
    False := by
  have hSxG : Sx ≠ G := by intro he; rw [he, hfG] at hfSx; cases hfSx
  have hSyG : Sy ≠ G := by intro he; rw [he, hfG] at hfSy; cases hfSy
  have hSxT : Sx ≠ T := ne_T_of_inp hTops (Or.inl hSxl)
  have hSyT : Sy ≠ T := ne_T_of_inp hTops (Or.inl hSyl)
  have hQT : Q ≠ T := by
    have := lt_of_ops hwf hT hTops
    omega
  have hPxSx : Px ≠ Sx := by
    have := lt_of_ops hwf hPx hPxops
    omega
  have hPySy : Py ≠ Sy := by
    have := lt_of_ops hwf hPy hPyops
    omega
  have hPxG : Px ≠ G := by intro he; rw [he, hfG] at hfPx; cases hfPx
  have hPxT : Px ≠ T := ne_T_of_reads hTops (by
    rcases hPxops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2) (Ne.symm hQSx) hSxG hPxops
  have hPyT : Py ≠ T := ne_T_of_reads hTops (by
    rcases hPyops with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2) (Ne.symm hQSy) hSyG hPyops
  have hPxSy : Px ≠ Sy := ne_of_gates_inp hPxops (Or.inl hSyl)
  have hPySx : Py ≠ Sx := ne_of_gates_inp hPyops (Or.inl hSxl)
  have hPxQ : Px ≠ Q := ne_of_gates_inp hPxops hQr.reads_left
  have hPyQ : Py ≠ Q := ne_of_gates_inp hPyops hQr.reads_left
  have hUy : Uy ≠ Sx := by
    intro he
    rw [he] at hPyops
    exact hPxy (honlyx Py hPy (by
      rcases hPyops with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact KnuthCritical.refsGateB_of_rhs h2
      · exact KnuthCritical.refsGateB_of_lhs h1)).symm
  obtain ⟨q1, q2, hq1, hq1S, ha1, hq2, hq2S, ha2, hnd⟩ :=
    hanc Px hPx (by simp [hPxSx, hPxG, hPxT]) (anc_of_side hfPx hVx hPxops hUx)
  obtain ⟨hPq1, hPq2, hq12⟩ := nodup3_parts hnd
  obtain ⟨hq1Sx, _, hq1T⟩ := not_mem3 hq1S
  obtain ⟨hq2Sx, _, hq2T⟩ := not_mem3 hq2S
  have nSy : ¬ AncAfter C Sx Vx Sy :=
    not_anc_both (by rw [hSyl]; exact inpAfter_inp _ _ _) (by rw [hSyr]; exact inpAfter_inp _ _ _)
  have nQ : ¬ AncAfter C Sx Vx Q := not_anc_pair hQr
  have nPy : ¬ AncAfter C Sx Vx Py := by
    rcases hPyops with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact not_anc_gates h1 h2 (Or.inl (Ne.symm hSxy)) (Or.inl hUy)
    · exact not_anc_gates h1 h2 (Or.inl hUy) (Or.inl (Ne.symm hSxy))
  have h8 := L4R9ListCore.nodup_xor_positions_length_le C [Sx, Sy, T, Q, Px, Py, q1, q2]
    (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hSxy, hSxT, Ne.symm hQSx, Ne.symm hPxSx, Ne.symm hPySx, Ne.symm hq1Sx,
          Ne.symm hq2Sx⟩,
        ⟨hSyT, Ne.symm hQSy, Ne.symm hPxSy, Ne.symm hPySy, fun h => nSy (h ▸ ha1),
          fun h => nSy (h ▸ ha2)⟩,
        ⟨Ne.symm hQT, Ne.symm hPxT, Ne.symm hPyT, Ne.symm hq1T, Ne.symm hq2T⟩,
        ⟨Ne.symm hPxQ, Ne.symm hPyQ, fun h => nQ (h ▸ ha1), fun h => nQ (h ▸ ha2)⟩,
        ⟨hPxy, hPq1, hPq2⟩, ⟨fun h => nPy (h ▸ ha1), fun h => nPy (h ▸ ha2)⟩, hq12⟩)
    (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨sx, hSx, hfSx⟩
      · exact ⟨sy, hSy, hfSy⟩
      · exact ⟨sT, hT, hfT⟩
      · exact ⟨sQ, hQ, hfQ⟩
      · exact ⟨sPx, hPx, hfPx⟩
      · exact ⟨sPy, hPy, hfPy⟩
      · obtain ⟨⟨s, hs⟩, _⟩ := ha1
        exact ⟨s, hq1, hs⟩
      · obtain ⟨⟨s, hs⟩, _⟩ := ha2
        exact ⟨s, hq2, hs⟩)
  simp only [List.length_cons, List.length_nil] at h8
  omega

end KnuthSixProfile
