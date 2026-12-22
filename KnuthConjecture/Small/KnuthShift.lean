import KnuthConjecture.Small.KnuthCofactorParity

set_option autoImplicit false
namespace KnuthShift
open KnuthMenu KnuthMenuLemmas KnuthCofactorParity L4GraphReducedMinimal

def shiftIn (v x : Nat → Bool) : Nat → Bool := fun i => xor (x i) (v i)

/-- Change carried by a wire, given the changes `pd` of earlier gates. -/
def wireDelta (v : Nat → Bool) (pd : List Bool) : Wire → Bool
  | .inp i => v i
  | .gate j => pd.getD j false
  | .const _ => false

/-- An XOR gate passes the changes on; an AND gate is recorded as unchanged. -/
def fnDelta : GateFn → Bool → Bool → Bool
  | .xorLike _, du, dw => xor du dw
  | .andLike _ _ _, _, _ => false

def gateDelta (v : Nat → Bool) (pd : List Bool) (gd : GateDef) : Bool :=
  fnDelta gd.fn (wireDelta v pd gd.lhs) (wireDelta v pd gd.rhs)

def runDelta (v : Nat → Bool) : List Bool → Circuit → List Bool
  | _, [] => []
  | pd, gd :: rest => gateDelta v pd gd :: runDelta v (pd ++ [gateDelta v pd gd]) rest

/-- No operand of an AND gate changes. -/
def AndBlind (v : Nat → Bool) (c : Circuit) : Prop :=
  ∀ gd ∈ c, ∀ a b cc : Bool, gd.fn = .andLike a b cc →
    wireDelta v (runDelta v [] c) gd.lhs = false ∧ wireDelta v (runDelta v [] c) gd.rhs = false

theorem getD_snoc {α : Type} (l : List α) (a d : α) (j : Nat) :
    (l ++ [a]).getD j d = if j < l.length then l.getD j d else if j = l.length then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split
  · rename_i h
    rw [List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_append_right (by omega)]
    split
    · rename_i he
      subst he
      simp
    · rename_i he
      have : j - l.length ≠ 0 := by omega
      obtain ⟨k, hk⟩ : ∃ k, j - l.length = k + 1 := ⟨j - l.length - 1, by omega⟩
      rw [hk]
      simp

theorem getWire_shift (v x : Nat → Bool) (pr prS pd : List Bool)
    (hrel : ∀ j, prS.getD j false = xor (pr.getD j false) (pd.getD j false)) (w : Wire) :
    getWire (shiftIn v x) prS w = xor (getWire x pr w) (wireDelta v pd w) := by
  cases w with
  | inp i => rfl
  | gate j => exact hrel j
  | const b => simp [getWire, wireDelta]

theorem evalGate_shift (fn : GateFn) (u du w dw : Bool)
    (hand : ∀ a b cc : Bool, fn = .andLike a b cc → du = false ∧ dw = false) :
    evalGate fn (xor u du) (xor w dw) = xor (evalGate fn u w) (fnDelta fn du dw) := by
  cases fn with
  | xorLike a =>
      simp only [evalGate]
      cases u <;> cases du <;> cases w <;> cases dw <;> cases a <;> rfl
  | andLike a b cc =>
      obtain ⟨h1, h2⟩ := hand a b cc rfl
      subst h1 h2
      simp [fnDelta]

/-- **Every gate changes by its recorded change**, for a well-formed
circuit whose AND gates are blind to the shift. `D` is the full list of
changes; the prefix `pd` agrees with it on the gates already computed. -/
theorem run_shift (v x : Nat → Bool) (D : List Bool) :
    ∀ (c : Circuit) (off : Nat) (pr prS pd : List Bool),
      WFFrom off c → pr.length = off → prS.length = off → pd.length = off →
      (∀ j, prS.getD j false = xor (pr.getD j false) (pd.getD j false)) →
      (∀ j, j < off → pd.getD j false = D.getD j false) →
      (∀ j, (runDelta v pd c).getD j false = D.getD (off + j) false) →
      (∀ gd ∈ c, ∀ a b cc : Bool, gd.fn = .andLike a b cc →
        wireDelta v D gd.lhs = false ∧ wireDelta v D gd.rhs = false) →
      ∀ j, (runCircuitAux (shiftIn v x) prS c).getD j false =
        xor ((runCircuitAux x pr c).getD j false) ((runDelta v pd c).getD j false)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, j => by simp [runCircuitAux, runDelta]
  | gd :: rest, off, pr, prS, pd, hwf, hpr, hprS, hpd, hrel, hagree, hD, hblind, j => by
      obtain ⟨hl, hr, hwfrest⟩ := hwf
      -- On earlier gates the prefix changes agree with `D`.
      have hwD : ∀ w : Wire, wireRefOk off w → wireDelta v pd w = wireDelta v D w := by
        intro w hw
        cases w with
        | inp i => rfl
        | gate k => exact hagree k hw
        | const b => rfl
      have hand : ∀ a b cc : Bool, gd.fn = .andLike a b cc →
          wireDelta v pd gd.lhs = false ∧ wireDelta v pd gd.rhs = false := by
        intro a b cc hfn
        obtain ⟨h1, h2⟩ := hblind gd (List.mem_cons_self) a b cc hfn
        exact ⟨by rw [hwD _ hl]; exact h1, by rw [hwD _ hr]; exact h2⟩
      have hv : evalGate gd.fn (getWire (shiftIn v x) prS gd.lhs)
            (getWire (shiftIn v x) prS gd.rhs) =
          xor (evalGate gd.fn (getWire x pr gd.lhs) (getWire x pr gd.rhs)) (gateDelta v pd gd) := by
        rw [getWire_shift v x pr prS pd hrel, getWire_shift v x pr prS pd hrel,
          evalGate_shift gd.fn _ _ _ _ hand]
        rfl
      have hhead : (runDelta v pd (gd :: rest)).getD 0 false = D.getD off false := by
        have := hD 0
        rwa [Nat.add_zero] at this
      have ih := run_shift v x D rest (off + 1)
        (pr ++ [evalGate gd.fn (getWire x pr gd.lhs) (getWire x pr gd.rhs)])
        (prS ++ [evalGate gd.fn (getWire (shiftIn v x) prS gd.lhs)
          (getWire (shiftIn v x) prS gd.rhs)])
        (pd ++ [gateDelta v pd gd]) hwfrest (by simp [hpr]) (by simp [hprS]) (by simp [hpd])
        (by
          intro k
          rw [getD_snoc, getD_snoc, getD_snoc, hpr, hprS, hpd]
          split
          · exact hrel k
          · split
            · exact hv
            · rfl)
        (by
          intro k hk
          rw [getD_snoc, hpd]
          split
          · rename_i hlt
            exact hagree k hlt
          · split
            · rename_i he
              subst he
              exact hhead
            · omega)
        (by
          intro k
          have := hD (k + 1)
          rw [show off + (k + 1) = off + 1 + k by omega] at this
          exact this)
        (fun g hg => hblind g (List.mem_cons_of_mem _ hg))
      cases j with
      | zero =>
          show evalGate gd.fn (getWire (shiftIn v x) prS gd.lhs) (getWire (shiftIn v x) prS gd.rhs) =
            xor (evalGate gd.fn (getWire x pr gd.lhs) (getWire x pr gd.rhs)) (gateDelta v pd gd)
          exact hv
      | succ k =>
          show (runCircuitAux (shiftIn v x) (prS ++ [evalGate gd.fn
              (getWire (shiftIn v x) prS gd.lhs) (getWire (shiftIn v x) prS gd.rhs)]) rest).getD k false =
            xor ((runCircuitAux x (pr ++ [evalGate gd.fn (getWire x pr gd.lhs)
              (getWire x pr gd.rhs)]) rest).getD k false)
              ((runDelta v (pd ++ [gateDelta v pd gd]) rest).getD k false)
          exact ih k

/-- **The output changes by a constant.** -/
theorem shift_output (v : Nat → Bool) (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hblind : AndBlind v c) (x : Nat → Bool) :
    circuitOutput c (shiftIn v x) =
      xor (circuitOutput c x) ((runDelta v [] c).getD (c.length - 1) false) := by
  rw [output_eq_getD_last c _ hpos, output_eq_getD_last c x hpos]
  exact run_shift v x (runDelta v [] c) c 0 [] [] [] hwf rfl rfl rfl (fun j => by simp)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun j => by rw [Nat.zero_add]) hblind
    (c.length - 1)

/-- Pairing `x` with `x ⊕ v`: a function changing by a constant under a
shift that is nonzero below `n` has zero top coefficient, except for the
one-variable antiperiod `x₀`. -/
theorem topCoeff_of_shift :
    ∀ (n : Nat) (f : (Nat → Bool) → Bool) (v : Nat → Bool) (e : Bool),
      (∃ i, i < n ∧ v i = true) →
      (∀ x, f (flipBelow n v x) = xor (f x) e) →
      topCoeff f n = (decide (n = 1) && e)
  | 0, _, _, _, ⟨i, hi, _⟩, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, f, v, e, hv, h => by
      have key : ∀ (b : Bool) (x : Nat → Bool),
          f (updAt (flipBelow n v x) n (xor b (v n))) = xor (f (updAt x n b)) e := by
        intro b x
        rw [← flipBelow_upd]
        exact h _
      change xor (topCoeff (fun x => f (updAt x n true)) n)
        (topCoeff (fun x => f (updAt x n false)) n) = _
      cases hvn : v n with
      | true =>
          have hfun : (fun x => f (updAt (flipBelow n v x) n true)) =
              (fun x => xor (f (updAt x n false)) e) := by
            funext x
            have := key false x
            rw [hvn] at this
            simpa using this
          have h1 : topCoeff (fun x => f (updAt x n true)) n =
              xor (topCoeff (fun x => f (updAt x n false)) n) (topCoeff (fun _ => e) n) := by
            rw [← topCoeff_flipBelow n (fun x => f (updAt x n true)) v]
            show topCoeff (fun x => f (updAt (flipBelow n v x) n true)) n = _
            rw [hfun, topCoeff_xor]
          rw [h1]
          by_cases hn : n = 0
          · subst hn
            cases e <;> simp [topCoeff]
          · rw [topCoeff_const n (by omega) e]
            have hd : decide (n + 1 = 1) = false := by
              apply decide_eq_false
              omega
            rw [hd]
            simp
      | false =>
          have hv' : ∃ i, i < n ∧ v i = true := by
            obtain ⟨i, hi, hvi⟩ := hv
            refine ⟨i, ?_, hvi⟩
            have hin : i ≠ n := fun he => by rw [he, hvn] at hvi; cases hvi
            omega
          have hb : ∀ b : Bool, topCoeff (fun x => f (updAt x n b)) n = (decide (n = 1) && e) := by
            intro b
            apply topCoeff_of_shift n _ v e hv'
            intro x
            have := key b x
            rw [hvn, Bool.xor_false] at this
            exact this
          rw [hb true, hb false]
          have hd : decide (n + 1 = 1) = false := by
            apply decide_eq_false
            obtain ⟨i, hi, _⟩ := hv'
            omega
          rw [hd]
          simp

/-- **`MOD₃` with `δ = 0` has no period and no antiperiod below `n ≥ 2`.** -/
theorem MOD3_no_shift (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) (v : Nat → Bool)
    (hv : ∃ i, i < n ∧ v i = true) (e : Bool)
    (h : ∀ x, MOD 3 r n (flipBelow n v x) = xor (MOD 3 r n x) e) : False := by
  have ht := TR_residue n (by omega) r
  change topCoeff (MOD 3 r n) n = _ at ht
  rw [topCoeff_of_shift n _ v e hv h] at ht
  have hn1 : n ≠ 1 := by omega
  simp [hn1, hδ] at ht

theorem shiftIn_eq_flipBelow (n : Nat) (v x : Nat → Bool) (hsupp : ∀ i, n ≤ i → v i = false) :
    shiftIn v x = flipBelow n v x := by
  funext i
  simp only [shiftIn, flipBelow]
  split
  · rfl
  · rw [hsupp i (by omega), Bool.xor_false]

/-- **Shift obstruction.** In a correct circuit for `MOD₃` with `δ = 0`,
every shift that is nonzero below `n` and zero above is seen by some AND
operand. -/
theorem shift_obstruction (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) (c : Circuit)
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    (v : Nat → Bool) (hv : ∃ i, i < n ∧ v i = true) (hsupp : ∀ i, n ≤ i → v i = false) :
    ¬ AndBlind v c := by
  intro hblind
  apply MOD3_no_shift n r hn hδ v hv ((runDelta v [] c).getD (c.length - 1) false)
  intro x
  rw [← shiftIn_eq_flipBelow n v x hsupp, ← hcomp, ← hcomp]
  exact shift_output v c hwf hpos hblind x

/-- `L · v` over the coordinates below `n`. -/
def dot : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => false
  | n + 1, L, v => xor (dot n L v) (L n && v n)

theorem dot_xor (L M v : Nat → Bool) :
    ∀ n, dot n (fun j => xor (L j) (M j)) v = xor (dot n L v) (dot n M v)
  | 0 => rfl
  | n + 1 => by
      simp only [dot]
      rw [dot_xor L M v n]
      cases L n <;> cases M n <;> cases v n <;> cases dot n L v <;> cases dot n M v <;> rfl

theorem dot_zero_coeff (L v : Nat → Bool) :
    ∀ n, (∀ j, j < n → L j = false) → dot n L v = false
  | 0, _ => rfl
  | n + 1, h => by
      simp only [dot]
      rw [dot_zero_coeff L v n (fun j hj => h j (by omega)), h n (by omega)]
      rfl

theorem dot_zero_arg (L v : Nat → Bool) :
    ∀ n, (∀ j, j < n → v j = false) → dot n L v = false
  | 0, _ => rfl
  | n + 1, h => by
      simp only [dot]
      rw [dot_zero_arg L v n (fun j hj => h j (by omega)), h n (by omega)]
      simp

theorem dot_congr (L v w : Nat → Bool) :
    ∀ n, (∀ i, i < n → v i = w i) → dot n L v = dot n L w
  | 0, _ => rfl
  | n + 1, h => by
      simp only [dot]
      rw [dot_congr L v w n (fun i hi => h i (by omega)), h n (by omega)]

theorem dot_single_lt (i : Nat) (v : Nat → Bool) :
    ∀ n, i < n → dot n (fun j => decide (j = i)) v = v i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
      simp only [dot]
      by_cases hin : i = n
      · subst hin
        rw [dot_zero_coeff _ v i (fun j hj => by simp; omega)]
        simp
      · rw [dot_single_lt i v n (by omega)]
        simp [Ne.symm hin]

theorem dot_single (n i : Nat) (v : Nat → Bool) (hsupp : ∀ k, n ≤ k → v k = false) :
    dot n (fun j => decide (j = i)) v = v i := by
  by_cases hi : i < n
  · exact dot_single_lt i v n hi
  · rw [hsupp i (by omega)]
    exact dot_zero_coeff _ v n (fun j hj => by simp; omega)

def wireMask (pm : List (Nat → Bool)) : Wire → Nat → Bool
  | .inp i => fun j => decide (j = i)
  | .gate k => pm.getD k (fun _ => false)
  | .const _ => fun _ => false

def fnMask : GateFn → (Nat → Bool) → (Nat → Bool) → Nat → Bool
  | .xorLike _, Ml, Mr => fun j => xor (Ml j) (Mr j)
  | .andLike _ _ _, _, _ => fun _ => false

def gateMask (pm : List (Nat → Bool)) (gd : GateDef) : Nat → Bool :=
  fnMask gd.fn (wireMask pm gd.lhs) (wireMask pm gd.rhs)

/-- Linear part of every gate: which inputs its XOR-cone collects. -/
def runMask : List (Nat → Bool) → Circuit → List (Nat → Bool)
  | _, [] => []
  | pm, gd :: rest => gateMask pm gd :: runMask (pm ++ [gateMask pm gd]) rest

theorem runMask_length : ∀ (c : Circuit) (pm : List (Nat → Bool)), (runMask pm c).length = c.length
  | [], _ => rfl
  | _ :: rest, pm => by simp [runMask, runMask_length rest]

theorem runMask_getD_and :
    ∀ (c : Circuit) (pm : List (Nat → Bool)) (k : Nat) (a b cc : Bool),
      (c.getD k GATE_DEFAULT).fn = .andLike a b cc → k < c.length →
      (runMask pm c).getD k (fun _ => false) = fun _ => false
  | [], _, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | gd :: rest, pm, 0, a, b, cc, hfn, _ => by
      simp only [List.getD_cons_zero] at hfn
      simp [runMask, gateMask, hfn, fnMask]
  | gd :: rest, pm, k + 1, a, b, cc, hfn, hk => by
      simp only [List.getD_cons_succ] at hfn
      simp only [runMask, List.getD_cons_succ]
      exact runMask_getD_and rest _ k a b cc hfn (by simpa using hk)

/-- Changes are the dot products of the linear parts with the shift. -/
theorem runDelta_eq_dot (n : Nat) (v : Nat → Bool) (hsupp : ∀ i, n ≤ i → v i = false) :
    ∀ (c : Circuit) (pd : List Bool) (pm : List (Nat → Bool)), pd.length = pm.length →
      (∀ j, pd.getD j false = dot n (pm.getD j (fun _ => false)) v) →
      ∀ j, (runDelta v pd c).getD j false = dot n ((runMask pm c).getD j (fun _ => false)) v
  | [], _, _, _, _, j => by simp [runDelta, runMask, dot_zero_coeff _ v n (fun _ _ => rfl)]
  | gd :: rest, pd, pm, hlen, hrel, j => by
      have hw : ∀ w : Wire, wireDelta v pd w = dot n (wireMask pm w) v := by
        intro w
        cases w with
        | inp i => exact (dot_single n i v hsupp).symm
        | gate k => exact hrel k
        | const b => exact (dot_zero_coeff _ v n (fun _ _ => rfl)).symm
      have hg : gateDelta v pd gd = dot n (gateMask pm gd) v := by
        unfold gateDelta gateMask
        rw [hw, hw]
        cases gd.fn with
        | xorLike a => exact (dot_xor _ _ v n).symm
        | andLike a b cc => exact (dot_zero_coeff _ v n (fun _ _ => rfl)).symm
      have ih := runDelta_eq_dot n v hsupp rest (pd ++ [gateDelta v pd gd])
        (pm ++ [gateMask pm gd]) (by simp [hlen]) (by
          intro k
          rw [getD_snoc, getD_snoc, hlen]
          split
          · exact hrel k
          · split
            · exact hg
            · exact (dot_zero_coeff _ v n (fun _ _ => rfl)).symm)
      cases j with
      | zero => exact hg
      | succ k => exact ih k

theorem exists_orth :
    ∀ (n : Nat) (Ls : List (Nat → Bool)), Ls.length < n →
      ∃ v : Nat → Bool, (∀ i, n ≤ i → v i = false) ∧ (∃ i, i < n ∧ v i = true) ∧
        ∀ L ∈ Ls, dot n L v = false
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, Ls, h => by
      by_cases hall : ∀ L ∈ Ls, L n = false
      · refine ⟨fun i => decide (i = n), ?_, ⟨n, by omega, by simp⟩, ?_⟩
        · intro i hi
          simp
          omega
        · intro L hL
          simp only [dot]
          rw [dot_zero_arg L _ n (fun j hj => by simp; omega), hall L hL]
          rfl
      · obtain ⟨L0, hL0, hL0n⟩ : ∃ L0 ∈ Ls, L0 n = true := by
          apply Classical.byContradiction
          intro hno
          apply hall
          intro L hL
          cases hLn : L n
          · rfl
          · exact absurd ⟨L, hL, hLn⟩ hno
        obtain ⟨s, t, rfl⟩ := List.append_of_mem hL0
        let red : (Nat → Bool) → Nat → Bool :=
          fun L => if L n then (fun j => xor (L j) (L0 j)) else L
        have hlen : ((s ++ t).map red).length < n := by
          simp only [List.length_append, List.length_cons, List.length_map] at h ⊢
          omega
        obtain ⟨v', hsupp', hnz', horth'⟩ := exists_orth n ((s ++ t).map red) hlen
        refine ⟨fun i => if i = n then dot n L0 v' else v' i, ?_, ?_, ?_⟩
        · intro i hi
          have hin : i ≠ n := by omega
          simp only [hin, ite_false]
          exact hsupp' i (by omega)
        · obtain ⟨i, hi, hvi⟩ := hnz'
          refine ⟨i, by omega, ?_⟩
          have hin : i ≠ n := by omega
          simp only [hin, ite_false]
          exact hvi
        · have hagree : dot n L0 (fun i => if i = n then dot n L0 v' else v' i) = dot n L0 v' :=
            dot_congr L0 _ v' n (fun i hi => by simp [show i ≠ n by omega])
          intro L hL
          have hL' : dot n L (fun i => if i = n then dot n L0 v' else v' i) = dot n L v' :=
            dot_congr L _ v' n (fun i hi => by simp [show i ≠ n by omega])
          simp only [dot, hL', ite_true]
          rcases List.mem_append.mp hL with hL | hL
          · have hmem : red L ∈ (s ++ t).map red :=
              List.mem_map_of_mem (List.mem_append.mpr (Or.inl hL))
            have hz := horth' _ hmem
            cases hLn : L n
            · simp only [red, hLn, Bool.false_eq_true, ite_false] at hz
              rw [hz]
              rfl
            · simp only [red, hLn, ite_true] at hz
              rw [dot_xor] at hz
              cases hd : dot n L v' <;> cases hd0 : dot n L0 v' <;> simp_all
          · rcases List.mem_cons.mp hL with rfl | hL
            · rw [hL0n]
              cases dot n L v' <;> rfl
            · have hmem : red L ∈ (s ++ t).map red :=
                List.mem_map_of_mem (List.mem_append.mpr (Or.inr hL))
              have hz := horth' _ hmem
              cases hLn : L n
              · simp only [red, hLn, Bool.false_eq_true, ite_false] at hz
                rw [hz]
                rfl
              · simp only [red, hLn, ite_true] at hz
                rw [dot_xor] at hz
                cases hd : dot n L v' <;> cases hd0 : dot n L0 v' <;> simp_all

/-- A wire that feeds an AND gate and counts as a port: an input or an
XOR gate. -/
def IsPort (c : Circuit) (w : Wire) : Prop :=
  (∃ i, w = .inp i) ∨ (∃ k s, k < c.length ∧ w = .gate k ∧ (c.getD k GATE_DEFAULT).fn = .xorLike s)

/-- The change of a wire is the dot product of its linear part with the shift. -/
theorem wireDelta_eq_dot (n : Nat) (v : Nat → Bool) (hsupp : ∀ i, n ≤ i → v i = false)
    (c : Circuit) (w : Wire) :
    wireDelta v (runDelta v [] c) w = dot n (wireMask (runMask [] c) w) v := by
  cases w with
  | inp i => exact (dot_single n i v hsupp).symm
  | gate k =>
      exact runDelta_eq_dot n v hsupp c [] [] rfl (fun j => by
        simp [dot_zero_coeff _ v n (fun _ _ => rfl)]) k
  | const b => exact (dot_zero_coeff _ v n (fun _ _ => rfl)).symm

/-- The linear part of an AND gate is zero. -/
theorem dot_and_gate (n : Nat) (v : Nat → Bool) (c : Circuit) {k : Nat} (hk : k < c.length)
    {a b cc : Bool} (hfn : (c.getD k GATE_DEFAULT).fn = .andLike a b cc) :
    dot n ((runMask [] c).getD k (fun _ => false)) v = false := by
  rw [runMask_getD_and c [] k a b cc hfn hk]
  exact dot_zero_coeff _ v n (fun _ _ => rfl)

/-- **Blind shifts.** A shift supported below `n` and orthogonal to the
linear part of every port of every AND gate is seen by no AND operand. -/
theorem andBlind_of_orth (n : Nat) (c : Circuit) (v : Nat → Bool)
    (hsupp : ∀ i, n ≤ i → v i = false)
    (horth : ∀ gd ∈ c, ∀ a b cc : Bool, gd.fn = .andLike a b cc →
      ∀ w, (gd.lhs = w ∨ gd.rhs = w) → IsPort c w → dot n (wireMask (runMask [] c) w) v = false) :
    AndBlind v c := by
  have hzero : ∀ w : Wire, ¬ IsPort c w → dot n (wireMask (runMask [] c) w) v = false := by
    intro w hw
    cases w with
    | inp i => exact absurd (Or.inl ⟨i, rfl⟩) hw
    | const b => exact dot_zero_coeff _ v n (fun _ _ => rfl)
    | gate k =>
        by_cases hk : k < c.length
        · cases hfn : (c.getD k GATE_DEFAULT).fn with
          | xorLike s => exact absurd (Or.inr ⟨k, s, hk, rfl, hfn⟩) hw
          | andLike a b cc => exact dot_and_gate n v c hk hfn
        · show dot n ((runMask [] c).getD k (fun _ => false)) v = false
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [runMask_length]; omega)]
          exact dot_zero_coeff _ v n (fun _ _ => rfl)
  have hport : ∀ gd ∈ c, ∀ a b cc : Bool, gd.fn = .andLike a b cc →
      ∀ w, (gd.lhs = w ∨ gd.rhs = w) → wireDelta v (runDelta v [] c) w = false := by
    intro gd hgd a b cc hfn w hw
    rw [wireDelta_eq_dot n v hsupp]
    by_cases hp : IsPort c w
    · exact horth gd hgd a b cc hfn w hw hp
    · exact hzero w hp
  intro gd hgd a b cc hfn
  exact ⟨hport gd hgd a b cc hfn _ (Or.inl rfl), hport gd hgd a b cc hfn _ (Or.inr rfl)⟩

/-- **Port bound (R9).** In a correct circuit for `MOD₃` with `δ = 0` and
`n ≥ 2`, any list containing every port of every AND gate has at least `n`
entries: the linear parts of the ports span all `n` directions. -/
theorem ports_rank (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) (c : Circuit)
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    (Ws : List Wire)
    (hcover : ∀ gd ∈ c, ∀ a b cc : Bool, gd.fn = .andLike a b cc →
      ∀ w, (gd.lhs = w ∨ gd.rhs = w) → IsPort c w → w ∈ Ws) :
    n ≤ Ws.length := by
  apply Classical.byContradiction
  intro hlt
  obtain ⟨v, hsupp, hnz, horth⟩ :=
    exists_orth n (Ws.map (wireMask (runMask [] c))) (by simp; omega)
  exact shift_obstruction n r hn hδ c hwf hpos hcomp v hnz hsupp
    (andBlind_of_orth n c v hsupp (fun gd hgd a b cc hfn w hw hp =>
      horth _ (List.mem_map_of_mem (hcover gd hgd a b cc hfn w hw hp))))

/-- The linear part of a gate, read off the full list of linear parts. -/
theorem runMask_getD_gate :
    ∀ (c : Circuit) (pm : List (Nat → Bool)), WFFrom pm.length c →
      ∀ q, q < c.length →
        (runMask pm c).getD q (fun _ => false) =
          gateMask (pm ++ runMask pm c) (c.getD q GATE_DEFAULT)
  | [], _, _, q, hq => absurd hq (Nat.not_lt_zero q)
  | gd :: rest, pm, hwf, 0, _ => by
      obtain ⟨hl, hr, _⟩ := hwf
      have hw : ∀ w : Wire, wireRefOk pm.length w →
          wireMask (pm ++ runMask pm (gd :: rest)) w = wireMask pm w := by
        intro w hw
        cases w with
        | inp i => rfl
        | const b => rfl
        | gate k =>
            show (pm ++ _).getD k _ = pm.getD k _
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hw]
      show gateMask pm gd = gateMask (pm ++ runMask pm (gd :: rest)) gd
      unfold gateMask
      rw [hw _ hl, hw _ hr]
  | gd :: rest, pm, hwf, q + 1, hq => by
      obtain ⟨_, _, hrest⟩ := hwf
      simp only [runMask, List.getD_cons_succ]
      rw [runMask_getD_gate rest (pm ++ [gateMask pm gd]) (by simpa using hrest) q
        (by simpa using hq), List.append_assoc]
      rfl

theorem range_filter_getD_length {α : Type} (p : α → Bool) (d : α) :
    ∀ l : List α, ((List.range l.length).filter (fun k => p (l.getD k d))).length =
      (l.filter p).length
  | [] => rfl
  | a :: l => by
      have hmap : (List.map Nat.succ (List.range l.length)).filter
          (fun k => p ((a :: l).getD k d)) =
          ((List.range l.length).filter (fun k => p (l.getD k d))).map Nat.succ := by
        rw [List.filter_map]
        rfl
      have ih := range_filter_getD_length p d l
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons, hmap,
        List.getD_cons_zero]
      by_cases hp : p a = true
      · rw [ite_eq_left hp, ite_eq_left hp, List.length_cons, List.length_cons, List.length_map, ih]
      · rw [ite_eq_right hp, ite_eq_right hp, List.length_map, ih]

end KnuthShift
