import KnuthConjecture.Small.L4GraphReducedMinimal

set_option autoImplicit false
namespace L4FormulaUnrollBridge
open L4ActualGraphCounts
open L4GraphReducedMinimal
open L4R3ReplaceGateAt

inductive BFormula (ι : Type) where
  | var : ι → BFormula ι
  | xorLike : Bool → BFormula ι → BFormula ι → BFormula ι
  | andLike : Bool → Bool → Bool → BFormula ι → BFormula ι → BFormula ι

namespace BFormula
variable {ι : Type}

def eval : BFormula ι → (ι → Bool) → Bool
  | .var i, x => x i
  | .xorLike a l r, x =>
      evalGate (.xorLike a) (eval l x) (eval r x)
  | .andLike a b cc l r, x =>
      evalGate (.andLike a b cc) (eval l x) (eval r x)

def leafCount [DecidableEq ι] : BFormula ι → ι → Nat
  | .var j, i => if j = i then 1 else 0
  | .xorLike _ l r, i => leafCount l i + leafCount r i
  | .andLike _ _ _ l r, i => leafCount l i + leafCount r i

end BFormula

inductive TaggedFormula where
  | var : Fin 4 → TaggedFormula
  | gate : Nat → GateFn → TaggedFormula → TaggedFormula → TaggedFormula

namespace TaggedFormula

def eval : TaggedFormula → (Fin 4 → Bool) → Bool
  | .var i, x => x i
  | .gate _ fn l r, x => evalGate fn (eval l x) (eval r x)

def erase : TaggedFormula → BFormula (Fin 4)
  | .var i => .var i
  | .gate _ fn l r =>
      match fn with
      | .xorLike a => .xorLike a (erase l) (erase r)
      | .andLike a b cc => .andLike a b cc (erase l) (erase r)

def gateTags : TaggedFormula → List Nat
  | .var _ => []
  | .gate q _ l r => q :: (gateTags l ++ gateTags r)

def wireOcc : TaggedFormula → Wire → Nat
  | .var i, w => if Wire.inp i.1 = w then 1 else 0
  | .gate q _ l r, w =>
      (if Wire.gate q = w then 1 else 0) +
        wireOcc l w + wireOcc r w

def gateOcc (T : TaggedFormula) (q : Nat) : Nat :=
  wireOcc T (.gate q)

def inputOcc (T : TaggedFormula) (i : Fin 4) : Nat :=
  wireOcc T (.inp i.1)

theorem erase_eval
    (T : TaggedFormula) (x : Fin 4 → Bool) :
    BFormula.eval T.erase x = T.eval x := by
  induction T with
  | var i => rfl
  | gate q fn l r ihL ihR =>
      cases fn with
      | xorLike a =>
          simp [erase, BFormula.eval, eval, ihL, ihR]
      | andLike a b cc =>
          simp [erase, BFormula.eval, eval, ihL, ihR]

theorem erase_leafCount
    (T : TaggedFormula) (i : Fin 4) :
    BFormula.leafCount T.erase i = T.inputOcc i := by
  induction T with
  | var j =>
      by_cases hji : j = i
      · subst j
        simp [erase, BFormula.leafCount, inputOcc, wireOcc]
      · have hval : j.1 ≠ i.1 := by
          intro h
          apply hji
          apply Fin.ext
          exact h
        simp [erase, BFormula.leafCount, inputOcc, wireOcc, hji, hval]
  | gate q fn l r ihL ihR =>
      cases fn <;>
        simp [erase, BFormula.leafCount, inputOcc, wireOcc,
          ihL, ihR]

theorem gateOcc_eq_filter_gateTags
    (T : TaggedFormula) (k : Nat) :
    T.gateOcc k =
      (T.gateTags.filter (fun q => q == k)).length := by
  induction T with
  | var i =>
      simp [gateOcc, wireOcc, gateTags]
  | gate q fn l r ihL ihR =>
      change l.wireOcc (.gate k) = _ at ihL
      change r.wireOcc (.gate k) = _ at ihR
      by_cases hqk : q = k
      · subst q
        simp [gateOcc, wireOcc, gateTags, List.filter_append]
        omega
      · simp [gateOcc, wireOcc, gateTags, hqk,
          List.filter_append]
        omega

end TaggedFormula

inductive Source4Before (q : Nat) : Wire → Prop
  | inp (i : Nat) (hi : i < 4) :
      Source4Before q (.inp i)
  | gate (k : Nat) (hk : k < q) :
      Source4Before q (.gate k)

def wireIndicator (u w : Wire) : Nat :=
  if u = w then 1 else 0

def operandMultiplicity (gd : GateDef) (w : Wire) : Nat :=
  wireIndicator gd.lhs w + wireIndicator gd.rhs w

private theorem lawful_beq_comm {α : Type} [BEq α] [LawfulBEq α]
    (u v : α) :
    (u == v) = (v == u) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have huv : u = v := beq_iff_eq.mp h
    subst v
    simp
  · intro h
    have huv : v = u := beq_iff_eq.mp h
    subst v
    simp

theorem filter_eq_single_length_le_one
    (xs : List Wire)
    (hnd : xs.Nodup)
    (a : Wire) :
    (xs.filter (fun w => w == a)).length ≤ 1 := by
  induction xs with
  | nil =>
      simp
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hndxs⟩
      by_cases hxa : x = a
      · subst x
        have hzero :
            (xs.filter (fun w => w == a)).length = 0 := by
          apply filter_length_zero_of_forall_false
          intro w hw
          have hwa : w ≠ a := by
            intro hwa
            subst w
            exact hxnot hw
          simp [hwa]
        simp [hzero]
      · have htail := ih hndxs
        simp [hxa, htail]

theorem graphReduced_two_sources_mem_distinct
    (c : Circuit)
    (hred : GraphReduced 4 c)
    {q : Nat} (hq : q < c.length) :
    let gd := c.getD q GATE_DEFAULT
    gd.lhs ∈ sourceWires 4 c ∧
    gd.rhs ∈ sourceWires 4 c ∧
    gd.lhs ≠ gd.rhs := by
  let gd := c.getD q GATE_DEFAULT
  have htwo :
      ((sourceWires 4 c).filter
        (fun w => refsWireB gd w)).length = 2 := by
    simpa [sourceReadCount, gd] using hred.two_sources q hq
  have hnd : (sourceWires 4 c).Nodup :=
    sourceWires_nodup 4 c

  have hlmem : gd.lhs ∈ sourceWires 4 c := by
    by_cases hmem : gd.lhs ∈ sourceWires 4 c
    · exact hmem
    have hnot : gd.lhs ∉ sourceWires 4 c := hmem
    have heq :
        (sourceWires 4 c).filter
            (fun w => refsWireB gd w) =
          (sourceWires 4 c).filter
            (fun w => w == gd.rhs) := by
      apply List.filter_congr
      intro w hw
      have hwl : w ≠ gd.lhs := by
        intro h
        subst w
        exact hnot hw
      have hlw : gd.lhs ≠ w := hwl.symm
      calc
        refsWireB gd w = (gd.rhs == w) := by
          simp [refsWireB, hlw]
        _ = (w == gd.rhs) := lawful_beq_comm _ _
    have hle :=
      filter_eq_single_length_le_one
        (sourceWires 4 c) hnd gd.rhs
    rw [heq] at htwo
    omega

  have hrmem : gd.rhs ∈ sourceWires 4 c := by
    by_cases hmem : gd.rhs ∈ sourceWires 4 c
    · exact hmem
    have hnot : gd.rhs ∉ sourceWires 4 c := hmem
    have heq :
        (sourceWires 4 c).filter
            (fun w => refsWireB gd w) =
          (sourceWires 4 c).filter
            (fun w => w == gd.lhs) := by
      apply List.filter_congr
      intro w hw
      have hwr : w ≠ gd.rhs := by
        intro h
        subst w
        exact hnot hw
      have hrw : gd.rhs ≠ w := hwr.symm
      calc
        refsWireB gd w = (gd.lhs == w) := by
          simp [refsWireB, hrw]
        _ = (w == gd.lhs) := lawful_beq_comm _ _
    have hle :=
      filter_eq_single_length_le_one
        (sourceWires 4 c) hnd gd.lhs
    rw [heq] at htwo
    omega

  have hne : gd.lhs ≠ gd.rhs := by
    intro heqLR
    have heq :
        (sourceWires 4 c).filter
            (fun w => refsWireB gd w) =
          (sourceWires 4 c).filter
            (fun w => w == gd.lhs) := by
      apply List.filter_congr
      intro w hw
      calc
        refsWireB gd w = (gd.lhs == w) := by
          simp [refsWireB, heqLR]
        _ = (w == gd.lhs) := lawful_beq_comm _ _
    have hle :=
      filter_eq_single_length_le_one
        (sourceWires 4 c) hnd gd.lhs
    rw [heq] at htwo
    omega

  exact ⟨hlmem, hrmem, hne⟩

theorem source4Before_of_mem_refOk
    (c : Circuit)
    {q : Nat}
    {w : Wire}
    (hmem : w ∈ sourceWires 4 c)
    (href : wireRefOk q w) :
    Source4Before q w := by
  cases hw : w with
  | inp i =>
      have hi : i < 4 := by
        simpa [sourceWires, hw] using hmem
      exact Source4Before.inp i hi
  | gate k =>
      have hk : k < q := by
        rw [hw] at href
        simpa [wireRefOk] using href
      exact Source4Before.gate k hk
  | const b =>
      simp [sourceWires, hw] at hmem

theorem graphReduced4_sources_valid_distinct
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    {q : Nat} (hq : q < c.length) :
    Source4Before q (c.getD q GATE_DEFAULT).lhs ∧
    Source4Before q (c.getD q GATE_DEFAULT).rhs ∧
    (c.getD q GATE_DEFAULT).lhs ≠
      (c.getD q GATE_DEFAULT).rhs := by
  obtain ⟨hlmem, hrmem, hne⟩ :=
    graphReduced_two_sources_mem_distinct c hred hq
  have href :=
    WFFrom_getD_local 0 c hwf q hq
  have hrefL : wireRefOk q (c.getD q GATE_DEFAULT).lhs := by
    simpa using href.1
  have hrefR : wireRefOk q (c.getD q GATE_DEFAULT).rhs := by
    simpa using href.2
  exact
    ⟨source4Before_of_mem_refOk c hlmem hrefL,
      source4Before_of_mem_refOk c hrmem hrefR,
      hne⟩

theorem operandMultiplicity_eq_bitNat_refs
    (gd : GateDef)
    (hne : gd.lhs ≠ gd.rhs)
    (w : Wire) :
    operandMultiplicity gd w = bitNat (refsWireB gd w) := by
  unfold operandMultiplicity wireIndicator refsWireB bitNat
  by_cases hl : gd.lhs = w
  · have hr : gd.rhs ≠ w := by
      intro h
      apply hne
      exact hl.trans h.symm
    simp [hl, hr]
  · by_cases hr : gd.rhs = w
    · simp [hl, hr]
    · simp [hl, hr]

inductive TaggedUnroll (c : Circuit) : Wire → TaggedFormula → Prop
  | input (i : Nat) (hi : i < 4) :
      TaggedUnroll c (.inp i) (.var ⟨i, hi⟩)
  | gate
      (q : Nat) (hq : q < c.length)
      {L R : TaggedFormula}
      (hL : TaggedUnroll c (c.getD q GATE_DEFAULT).lhs L)
      (hR : TaggedUnroll c (c.getD q GATE_DEFAULT).rhs R) :
      TaggedUnroll c (.gate q)
        (.gate q (c.getD q GATE_DEFAULT).fn L R)

def lift4 (x : Fin 4 → Bool) : Nat → Bool :=
  fun i => if h : i < 4 then x ⟨i, h⟩ else false

theorem taggedUnroll_gate_exists
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c) :
    ∀ q : Nat, q < c.length →
      ∃ T : TaggedFormula, TaggedUnroll c (.gate q) T := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
      intro hq
      obtain ⟨hLsrc, hRsrc, _hne⟩ :=
        graphReduced4_sources_valid_distinct c hwf hred hq
      have build :
          ∀ w : Wire,
            Source4Before q w →
            ∃ T : TaggedFormula, TaggedUnroll c w T := by
        intro w hs
        cases hs with
        | inp i hi =>
            exact ⟨.var ⟨i, hi⟩, TaggedUnroll.input i hi⟩
        | gate k hk =>
            have hkC : k < c.length := Nat.lt_trans hk hq
            exact ih k hk hkC
      obtain ⟨L, hL⟩ := build _ hLsrc
      obtain ⟨R, hR⟩ := build _ hRsrc
      exact
        ⟨.gate q (c.getD q GATE_DEFAULT).fn L R,
          TaggedUnroll.gate q hq hL hR⟩

theorem TaggedUnroll.eval_eq_computedWire
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {w : Wire} {T : TaggedFormula}
    (h : TaggedUnroll c w T) :
    ∀ x : Fin 4 → Bool,
      T.eval x =
        computedWireFrom (lift4 x) [] c w := by
  induction h with
  | input i hi =>
      intro x
      simp [TaggedFormula.eval, computedWireFrom, getWire,
        lift4, hi]
  | gate q hq hL hR ihL ihR =>
      intro x
      rw [TaggedFormula.eval, ihL x, ihR x]
      exact
        (computedWireFrom_gate_eval
          c hwf (lift4 x) hq).symm

theorem TaggedUnroll.gateTags_lt
    (c : Circuit)
    {w : Wire} {T : TaggedFormula}
    (h : TaggedUnroll c w T) :
    ∀ q : Nat, q ∈ T.gateTags → q < c.length := by
  induction h with
  | input i hi =>
      intro q hq
      simp [TaggedFormula.gateTags] at hq
  | gate p hp hL hR ihL ihR =>
      intro q hq
      simp only [TaggedFormula.gateTags, List.mem_cons,
        List.mem_append] at hq
      rcases hq with rfl | hq | hq
      · exact hp
      · exact ihL q hq
      · exact ihR q hq

def readerTagCount
    (c : Circuit) (T : TaggedFormula) (w : Wire) : Nat :=
  (T.gateTags.filter
    (fun q => refsWireB (c.getD q GATE_DEFAULT) w)).length

theorem readerTagCount_gate
    (c : Circuit)
    (q : Nat) (fn : GateFn)
    (L R : TaggedFormula)
    (w : Wire) :
    readerTagCount c (.gate q fn L R) w =
      bitNat (refsWireB (c.getD q GATE_DEFAULT) w) +
        readerTagCount c L w + readerTagCount c R w := by
  simp only [readerTagCount, TaggedFormula.gateTags,
    List.filter_cons, List.filter_append]
  cases h : refsWireB (c.getD q GATE_DEFAULT) w <;>
    simp [bitNat, Nat.add_assoc] <;> omega

theorem taggedUnroll_occurrence_raw
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    {w : Wire} {T : TaggedFormula}
    (h : TaggedUnroll c w T)
    (target : Wire) :
    T.wireOcc target =
      wireIndicator w target + readerTagCount c T target := by
  induction h with
  | input i hi =>
      simp [TaggedFormula.wireOcc, wireIndicator, readerTagCount,
        TaggedFormula.gateTags]
  | gate q hq hL hR ihL ihR =>
      obtain ⟨_hLsrc, _hRsrc, hne⟩ :=
        graphReduced4_sources_valid_distinct c hwf hred hq
      have hmult :=
        operandMultiplicity_eq_bitNat_refs
          (c.getD q GATE_DEFAULT) hne target
      rw [TaggedFormula.wireOcc, ihL, ihR,
        readerTagCount_gate]
      unfold operandMultiplicity at hmult
      unfold wireIndicator at hmult ⊢
      omega

theorem sum_map_congr_mem
    {α : Type}
    (xs : List α)
    (f g : α → Nat)
    (h : ∀ x, x ∈ xs → f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      have ha := h a (by simp)
      have htail : ∀ x, x ∈ xs → f x = g x := by
        intro x hx
        exact h x (by simp [hx])
      simp [ha, ih htail]

theorem filter_eq_nat_length_one
    (xs : List Nat)
    (hnd : xs.Nodup)
    {a : Nat}
    (ha : a ∈ xs) :
    (xs.filter (fun x => x == a)).length = 1 := by
  induction xs with
  | nil =>
      simp at ha
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hndxs⟩
      by_cases hxa : x = a
      · subst x
        have hanot : a ∉ xs := hxnot
        have hzero :
            (xs.filter (fun y => y == a)).length = 0 := by
          apply filter_length_zero_of_forall_false
          intro y hy
          have hya : y ≠ a := by
            intro h
            subst y
            exact hanot hy
          simp [hya]
        simp [hzero]
      · have haxs : a ∈ xs := by
          rcases List.mem_cons.mp ha with heq | htail
          · exact False.elim (hxa heq.symm)
          · exact htail
        have htail := ih hndxs haxs
        simp [hxa, htail]

theorem range_filter_reader_indicator
    (n t : Nat)
    (ht : t < n)
    (p : Nat → Bool) :
    ((List.range n).filter
      (fun q => p q && (q == t))).length = bitNat (p t) := by
  cases hpt : p t with
  | false =>
      have hzero :
          ((List.range n).filter
            (fun q => p q && (q == t))).length = 0 := by
        apply filter_length_zero_of_forall_false
        intro q hq
        by_cases hqt : q = t
        · subst q
          simp [hpt]
        · have hbeq : (q == t) = false := by
            cases hb : q == t with
            | false => rfl
            | true => exact False.elim (hqt (beq_iff_eq.mp hb))
          simp [hbeq]
      simpa [bitNat, hpt] using hzero
  | true =>
      have heq :
          (List.range n).filter
              (fun q => p q && (q == t)) =
            (List.range n).filter
              (fun q => q == t) := by
        apply List.filter_congr
        intro q hq
        by_cases hqt : q = t
        · subst q
          simp [hpt]
        · simp [hqt]
      rw [heq]
      have hone :=
        filter_eq_nat_length_one
          (List.range n)
          List.nodup_range
          (a := t)
          (by simp [ht])
      simpa [bitNat, hpt] using hone

theorem tag_filter_length_eq_weighted_counts
    (tags : List Nat)
    (n : Nat)
    (hbound : ∀ t, t ∈ tags → t < n)
    (p : Nat → Bool) :
    (tags.filter p).length =
      ((List.range n).map
        (fun q =>
          (tags.filter (fun t => t == q)).length *
            bitNat (p q))).sum := by
  let P : Nat → Nat → Bool :=
    fun q t => p q && (q == t)
  have hswap :=
    sum_filter_count_swap (List.range n) tags P

  have hleft :
      ((List.range n).map
        (fun q =>
          (tags.filter (fun t => P q t)).length)).sum =
      ((List.range n).map
        (fun q =>
          (tags.filter (fun t => t == q)).length *
            bitNat (p q))).sum := by
    apply sum_map_congr_mem
    intro q hq
    cases hpq : p q with
    | false =>
        have hzero :
            (tags.filter (fun _ => false)).length = 0 := by
          apply filter_length_zero_of_forall_false
          intro t ht
          rfl
        simp [P, hpq, bitNat, hzero]
    | true =>
        simp only [P, hpq, Bool.true_and, bitNat, ite_true, Nat.mul_one]
        apply congrArg List.length
        apply List.filter_congr
        intro t ht
        exact lawful_beq_comm q t

  have hright :
      (tags.map
        (fun t =>
          ((List.range n).filter
            (fun q => P q t)).length)).sum =
      (tags.map (fun t => bitNat (p t))).sum := by
    apply sum_map_congr_mem
    intro t htmem
    have ht := hbound t htmem
    simpa [P] using
      range_filter_reader_indicator n t ht p

  calc
    (tags.filter p).length =
        (tags.map (fun t => bitNat (p t))).sum :=
      filter_length_eq_sum_bitNat tags p
    _ =
        (tags.map
          (fun t =>
            ((List.range n).filter
              (fun q => P q t)).length)).sum := hright.symm
    _ =
        ((List.range n).map
          (fun q =>
            (tags.filter (fun t => P q t)).length)).sum := hswap.symm
    _ =
        ((List.range n).map
          (fun q =>
            (tags.filter (fun t => t == q)).length *
              bitNat (p q))).sum := hleft

theorem readerTagCount_eq_weighted_gateOcc
    (c : Circuit)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (target : Wire) :
    readerTagCount c T target =
      ((List.range c.length).map
        (fun q =>
          T.gateOcc q *
            bitNat
              (refsWireB
                (c.getD q GATE_DEFAULT) target))).sum := by
  have hweight :=
    tag_filter_length_eq_weighted_counts
      T.gateTags c.length
      (TaggedUnroll.gateTags_lt c hT)
      (fun q => refsWireB (c.getD q GATE_DEFAULT) target)
  unfold readerTagCount
  calc
    (T.gateTags.filter
      (fun q => refsWireB (c.getD q GATE_DEFAULT) target)).length =
        ((List.range c.length).map
          (fun q =>
            (T.gateTags.filter (fun t => t == q)).length *
              bitNat
                (refsWireB
                  (c.getD q GATE_DEFAULT) target))).sum := hweight
    _ =
        ((List.range c.length).map
          (fun q =>
            T.gateOcc q *
              bitNat
                (refsWireB
                  (c.getD q GATE_DEFAULT) target))).sum := by
      apply sum_map_congr_mem
      intro q hq
      rw [TaggedFormula.gateOcc_eq_filter_gateTags]

/-- Generic form of the two occurrence-equation theorems below, matching
    the `taggedUnroll_occurrence_raw` / `taggedUnroll_*_occurrence_raw`
    pattern already used above. -/
private theorem taggedUnroll_occurrence_equation_wire
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (target : Wire) :
    T.wireOcc target =
      wireIndicator w target +
      ((List.range c.length).map
        (fun q =>
          T.gateOcc q *
            bitNat
              (refsWireB
                (c.getD q GATE_DEFAULT) target))).sum := by
  rw [taggedUnroll_occurrence_raw c hwf hred hT target]
  rw [readerTagCount_eq_weighted_gateOcc c hT target]

def readersOfWire (c : Circuit) (w : Wire) : List Nat :=
  (List.range c.length).filter
    (fun q => refsWireB (c.getD q GATE_DEFAULT) w)

theorem weighted_bit_sum_eq_filter_sum
    {α : Type}
    (xs : List α)
    (f : α → Nat)
    (p : α → Bool) :
    (xs.map (fun x => f x * bitNat (p x))).sum =
      ((xs.filter p).map f).sum := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      rw [ih]
      cases h : p a <;> simp [bitNat]

/-- Generic form of the two occurrence-readers theorems below. -/
private theorem taggedUnroll_occurrence_readers_wire
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (target : Wire) :
    T.wireOcc target =
      wireIndicator w target +
        ((readersOfWire c target).map T.gateOcc).sum := by
  rw [taggedUnroll_occurrence_equation_wire c hwf hred hT target]
  have hsum :=
    weighted_bit_sum_eq_filter_sum
      (List.range c.length)
      T.gateOcc
      (fun q => refsWireB (c.getD q GATE_DEFAULT) target)
  simpa [readersOfWire] using congrArg
    (fun z => wireIndicator w target + z) hsum

theorem taggedUnroll_gate_occurrence_readers
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (k : Nat) :
    T.gateOcc k =
      wireIndicator w (.gate k) +
        ((readersOfWire c (.gate k)).map
          T.gateOcc).sum :=
  taggedUnroll_occurrence_readers_wire c hwf hred hT (.gate k)

theorem taggedUnroll_input_occurrence_readers
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    {w : Wire} {T : TaggedFormula}
    (hT : TaggedUnroll c w T)
    (i : Fin 4) :
    T.inputOcc i =
      wireIndicator w (.inp i.1) +
        ((readersOfWire c (.inp i.1)).map
          T.gateOcc).sum :=
  taggedUnroll_occurrence_readers_wire c hwf hred hT (.inp i.1)

theorem reader_mem_lt_length
    (c : Circuit) {w : Wire} {q : Nat}
    (h : q ∈ readersOfWire c w) :
    q < c.length := by
  have h' :
      q < c.length ∧
        refsWireB (c.getD q GATE_DEFAULT) w = true := by
    simpa [readersOfWire] using h
  exact h'.1

theorem gate_reader_gt
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {k q : Nat}
    (h : q ∈ readersOfWire c (.gate k)) :
    k < q := by
  have hq : q < c.length := reader_mem_lt_length c h
  have hrefData :
      q < c.length ∧
        refsWireB (c.getD q GATE_DEFAULT) (.gate k) = true := by
    simpa [readersOfWire] using h
  have hrefTrue :
      refsWireB (c.getD q GATE_DEFAULT) (.gate k) = true :=
    hrefData.2
  have hread :
      (c.getD q GATE_DEFAULT).lhs = .gate k ∨
      (c.getD q GATE_DEFAULT).rhs = .gate k := by
    simpa [refsWireB] using hrefTrue
  have href := WFFrom_getD_local 0 c hwf q hq
  rcases hread with hl | hr
  · have hL := href.1
    rw [hl] at hL
    simpa [wireRefOk] using hL
  · have hR := href.2
    rw [hr] at hR
    simpa [wireRefOk] using hR

theorem exists_eq_singleton_of_length_one
    {α : Type}
    (xs : List α)
    (h : xs.length = 1) :
    ∃ a : α, xs = [a] := by
  cases xs with
  | nil =>
      simp at h
  | cons a xs =>
      cases xs with
      | nil =>
          exact ⟨a, rfl⟩
      | cons b bs =>
          simp at h

theorem readers_gate_length_eq_outDeg
    (c : Circuit) (k : Nat) :
    (readersOfWire c (.gate k)).length = gateOutDeg c k := by rfl

theorem readers_input_length_eq_outDeg
    (c : Circuit) (i : Nat) :
    (readersOfWire c (.inp i)).length = inpOutDeg c i := by rfl

theorem output_unroll_last_gate_occ_eq_one
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    (_hpos : 0 < c.length)
    {T : TaggedFormula}
    (hT : TaggedUnroll c (.gate (c.length - 1)) T) :
    T.gateOcc (c.length - 1) = 1 := by
  let last := c.length - 1
  have hrec :=
    taggedUnroll_gate_occurrence_readers
      c hwf hred hT last
  have hdeg0 : gateOutDeg c last = 0 := by
    dsimp [last]
    exact gateOutDeg_last_eq_zero c hwf
  have hreadLen : (readersOfWire c (.gate last)).length = 0 := by
    rw [readers_gate_length_eq_outDeg, hdeg0]
  have hreadNil : readersOfWire c (.gate last) = [] := by
    cases hs : readersOfWire c (.gate last) with
    | nil => rfl
    | cons q qs => simp [hs] at hreadLen
  simpa [last, wireIndicator, hreadNil] using hrec

theorem output_unroll_all_gate_occ_eq_one
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    (hpos : 0 < c.length)
    {T : TaggedFormula}
    (hT : TaggedUnroll c (.gate (c.length - 1)) T)
    (hgate :
      ∀ k, k + 1 < c.length → gateOutDeg c k = 1) :
    ∀ k, k < c.length → T.gateOcc k = 1 := by
  let last := c.length - 1

  have hlastOcc : T.gateOcc last = 1 := by
    dsimp [last]
    exact output_unroll_last_gate_occ_eq_one c hwf hred hpos hT

  have haux :
      ∀ fuel : Nat,
        ∀ k : Nat,
          k < c.length →
          c.length - k = fuel →
          T.gateOcc k = 1 := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
        intro k hk hfuel
        by_cases hklast : k + 1 = c.length
        · have hkEq : k = last := by
            dsimp [last]
            omega
          simpa [hkEq] using hlastOcc
        · have hkInternal : k + 1 < c.length := by omega
          have hdeg1 : gateOutDeg c k = 1 :=
            hgate k hkInternal
          have hreadLen :
              (readersOfWire c (.gate k)).length = 1 := by
            rw [readers_gate_length_eq_outDeg, hdeg1]
          obtain ⟨q, hreadEq⟩ :=
            exists_eq_singleton_of_length_one
              (readersOfWire c (.gate k)) hreadLen
          have hqmem : q ∈ readersOfWire c (.gate k) := by
            rw [hreadEq]
            simp
          have hqC : q < c.length :=
            reader_mem_lt_length c hqmem
          have hkq : k < q :=
            gate_reader_gt c hwf hqmem
          have hfuelQ' : c.length - q < fuel := by omega
          have hqOcc : T.gateOcc q = 1 :=
            ih (c.length - q) hfuelQ' q hqC rfl
          have hrec :=
            taggedUnroll_gate_occurrence_readers
              c hwf hred hT k
          have hrootNe : last ≠ k := by
            dsimp [last]
            omega
          rw [hreadEq] at hrec
          simpa [last, wireIndicator, hrootNe, hqOcc] using hrec

  intro k hk
  exact haux (c.length - k) k hk rfl

theorem sum_map_eq_length_of_all_one
    {α : Type}
    (xs : List α)
    (f : α → Nat)
    (h : ∀ x, x ∈ xs → f x = 1) :
    (xs.map f).sum = xs.length := by
  induction xs with
  | nil =>
      rfl
  | cons a xs ih =>
      have ha := h a (by simp)
      have htail : ∀ x, x ∈ xs → f x = 1 := by
        intro x hx
        exact h x (by simp [hx])
      simp [ha, ih htail, Nat.add_comm]

theorem output_unroll_input_occ_eq_outDeg
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    (hpos : 0 < c.length)
    {T : TaggedFormula}
    (hT : TaggedUnroll c (.gate (c.length - 1)) T)
    (hgate :
      ∀ k, k + 1 < c.length → gateOutDeg c k = 1) :
    ∀ i : Fin 4, T.inputOcc i = inpOutDeg c i.1 := by
  have hall :=
    output_unroll_all_gate_occ_eq_one
      c hwf hred hpos hT hgate
  intro i
  have hrec :=
    taggedUnroll_input_occurrence_readers
      c hwf hred hT i
  have hone :
      ∀ q, q ∈ readersOfWire c (.inp i.1) →
        T.gateOcc q = 1 := by
    intro q hq
    exact hall q (reader_mem_lt_length c hq)
  have hsum :=
    sum_map_eq_length_of_all_one
      (readersOfWire c (.inp i.1))
      T.gateOcc hone
  have hlen := readers_input_length_eq_outDeg c i.1
  calc
    T.inputOcc i =
        ((readersOfWire c (.inp i.1)).map T.gateOcc).sum := by
      simpa [wireIndicator] using hrec
    _ = (readersOfWire c (.inp i.1)).length := hsum
    _ = inpOutDeg c i.1 := hlen

theorem output_unroll_eval_eq_circuitOutput
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hpos : 0 < c.length)
    {T : TaggedFormula}
    (hT : TaggedUnroll c (.gate (c.length - 1)) T) :
    ∀ x : Fin 4 → Bool,
      T.eval x = circuitOutput c (lift4 x) := by
  intro x
  have heval := TaggedUnroll.eval_eq_computedWire c hwf hT x
  have hout := output_eq_getD_last c (lift4 x) hpos
  calc
    T.eval x =
        computedWireFrom (lift4 x) [] c (.gate (c.length - 1)) := heval
    _ =
        (runCircuitAux (lift4 x) [] c).getD
          (c.length - 1) false := by rfl
    _ = circuitOutput c (lift4 x) := hout.symm

theorem formula_of_six_gate_fanout_one
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hred : GraphReduced 4 c)
    (hlen : c.length = 6)
    (hgate :
      ∀ k, k + 1 < c.length → gateOutDeg c k = 1) :
    ∃ F : BFormula (Fin 4),
      (∀ x : Fin 4 → Bool,
        BFormula.eval F x = circuitOutput c (lift4 x)) ∧
      (∀ i : Fin 4,
        BFormula.leafCount F i = inpOutDeg c i.1) := by
  have hpos : 0 < c.length := by omega
  have hlast : c.length - 1 < c.length := by omega
  obtain ⟨T, hT⟩ :=
    taggedUnroll_gate_exists c hwf hred (c.length - 1) hlast
  refine ⟨T.erase, ?_, ?_⟩
  · intro x
    rw [TaggedFormula.erase_eval]
    exact output_unroll_eval_eq_circuitOutput c hwf hpos hT x
  · intro i
    rw [TaggedFormula.erase_leafCount]
    exact
      output_unroll_input_occ_eq_outDeg
        c hwf hred hpos hT hgate i

end L4FormulaUnrollBridge
