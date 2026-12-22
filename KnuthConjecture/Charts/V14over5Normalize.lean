import KnuthConjecture.Charts.V11over4Accounting
import KnuthConjecture.Charts.V14over5Skeleton

open ValidateWeightedGENormalization (referencesInput)

theorem nodup_length_le145 : ∀ (L M : List Nat), L.Nodup → (∀ a ∈ L, a ∈ M) →
    L.length ≤ M.length := by
  intro L
  induction L with
  | nil => intro M _ _; exact Nat.zero_le _
  | cons a L ih =>
    intro M hnd hsub
    have haM : a ∈ M := hsub a List.mem_cons_self
    have hrest : ∀ b ∈ L, b ∈ M.erase a := by
      intro b hb
      have hba : b ≠ a := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hsub b (List.mem_cons_of_mem _ hb))
    have h1 := ih (M.erase a) (List.nodup_cons.mp hnd).2 hrest
    rw [List.length_erase_of_mem haM] at h1
    have h2 : 0 < M.length := List.length_pos_of_mem haM
    simp only [List.length_cons]
    omega

theorem nodup_length_eq145 (L M : List Nat) (hL : L.Nodup) (hM : M.Nodup)
    (h : ∀ a, a ∈ L ↔ a ∈ M) : L.length = M.length :=
  Nat.le_antisymm (nodup_length_le145 L M hL (fun a ha => (h a).mp ha))
    (nodup_length_le145 M L hM (fun a ha => (h a).mpr ha))

theorem nodup_map_on145 (f : Nat → Nat) : ∀ L : List Nat, L.Nodup →
    (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons a L ih =>
    intro hnd hinj
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_cons.mp hnd).2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro h
    obtain ⟨b, hb, hbe⟩ := List.mem_map.mp h
    have : b = a := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hbe
    exact (List.nodup_cons.mp hnd).1 (this ▸ hb)

theorem length_filter_erase145 (L : List Nat) (p : Nat) (hp : p ∈ L) (P : Nat → Bool)
    (hP : P p = true) : ((L.erase p).filter P).length + 1 = (L.filter P).length := by
  induction L with
  | nil => cases hp
  | cons a L ih =>
    by_cases hap : a = p
    · subst hap
      rw [List.erase_cons_head, List.filter_cons_of_pos hP, List.length_cons]
    · have hpL : p ∈ L := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm hap
        · exact h
      rw [List.erase_cons_tail (by simpa using hap)]
      have := ih hpL
      cases hPa : P a
      · rw [List.filter_cons_of_neg (by simp [hPa]), List.filter_cons_of_neg (by simp [hPa])]
        exact this
      · rw [List.filter_cons_of_pos hPa, List.filter_cons_of_pos hPa, List.length_cons,
          List.length_cons]
        omega

theorem sum_map_zero145 (L : List Nat) (f : Nat → Nat) (h : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Splitting a sum by a key: each element is counted once, at its key. -/
theorem sum_indicator145 (keys : List Nat) (hk : keys.Nodup) (a : Nat) (ha : a ∈ keys) (v : Nat) :
    (keys.map (fun k => if a = k then v else 0)).sum = v := by
  induction keys with
  | nil => cases ha
  | cons b keys ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases hab : a = b
    · subst hab
      have hzero : (keys.map (fun k => if a = k then v else 0)).sum = 0 := by
        refine sum_map_zero145 _ _ (fun k hk' => ?_)
        have : a ≠ k := fun h => (List.nodup_cons.mp hk).1 (h ▸ hk')
        rw [ite_eq_right this]
      rw [ite_eq_left rfl, hzero]
      omega
    · have haK : a ∈ keys := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h hab
        · exact h
      rw [ite_eq_right hab, ih (List.nodup_cons.mp hk).2 haK]
      omega

theorem sum_map_add145 (L : List Nat) (f g : Nat → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_by_key145 (key : Nat → Nat) (f : Nat → Nat) (keys : List Nat) (hk : keys.Nodup) :
    ∀ L : List Nat, (∀ j ∈ L, key j ∈ keys) →
      (L.map f).sum =
        (keys.map (fun k => ((L.filter (fun j => decide (key j = k))).map f).sum)).sum := by
  intro L
  induction L with
  | nil =>
    intro _
    exact (sum_map_zero145 keys _ (fun _ _ => rfl)).symm
  | cons a L ih =>
    intro hmem
    have hsplit : keys.map (fun k => (((a :: L).filter (fun j => decide (key j = k))).map f).sum)
        = keys.map (fun k => (if key a = k then f a else 0)
          + ((L.filter (fun j => decide (key j = k))).map f).sum) := by
      apply List.map_congr_left
      intro k _
      by_cases h : key a = k
      · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons, ite_eq_left h]
      · rw [List.filter_cons_of_neg (by simp [h]), ite_eq_right h]
        omega
    rw [hsplit, sum_map_add145, sum_indicator145 keys hk (key a) (hmem a List.mem_cons_self),
      List.map_cons, List.sum_cons, ih (fun j hj => hmem j (List.mem_cons_of_mem _ hj))]

theorem sum_map_mod3_145 (L : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ L, f x % 3 = g x % 3) :
    (L.map f).sum % 3 = (L.map g).sum % 3 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_map_filter145 (L : List Nat) (P : Nat → Bool) (f : Nat → Nat) :
    (L.map (fun x => if P x then f x else 0)).sum = ((L.filter P).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hP : P a
    · rw [List.filter_cons_of_neg (by simp [hP])]
      simp [hP, ih]
    · rw [List.filter_cons_of_pos hP]
      simp [hP, ih]

/-- What every input of a circuit becomes: the constant `b` (`(none, b)`), or the input `j`,
    negated when `b` is true (`(some j, b)`). -/
abbrev Subst145 := Nat → Option Nat × Bool

/-- The old input values under a substitution. -/
def val145 (ρ : Subst145) (x : Nat → Bool) : Nat → Bool := fun i =>
  match ρ i with
  | (none, b) => b
  | (some j, b) => xor (x j) b

def subWire145 (ρ : Subst145) : Wire → Wire
  | .inp i =>
    match ρ i with
    | (none, b) => .const b
    | (some j, _) => .inp j
  | w => w

def negWire145 (ρ : Subst145) : Wire → Bool
  | .inp i =>
    match ρ i with
    | (none, _) => false
    | (some _, b) => b
  | _ => false

/-- Negating the operands of a gate is free in `B_2`. -/
def flipFn145 : GateFn → Bool → Bool → GateFn
  | .xorLike a, n1, n2 => .xorLike (xor a (xor n1 n2))
  | .andLike a b c, n1, n2 => .andLike (xor a n1) (xor b n2) c

def subGate145 (ρ : Subst145) (g : GateDef) : GateDef :=
  { fn := flipFn145 g.fn (negWire145 ρ g.lhs) (negWire145 ρ g.rhs),
    lhs := subWire145 ρ g.lhs, rhs := subWire145 ρ g.rhs }

/-- The circuit with the substitution applied at every input port; no gate is removed. -/
def subCircuit145 (ρ : Subst145) (c : Circuit) : Circuit := c.map (subGate145 ρ)

theorem evalGate_flip145 (f : GateFn) (u v n1 n2 : Bool) :
    evalGate (flipFn145 f n1 n2) u v = evalGate f (xor u n1) (xor v n2) := by
  cases f with
  | xorLike a =>
    show xor (xor u v) (xor a (xor n1 n2)) = xor (xor (xor u n1) (xor v n2)) a
    simp only [Bool.xor_comm, Bool.xor_left_comm]
  | andLike a b c =>
    show xor (and (xor u (xor a n1)) (xor v (xor b n2))) c
      = xor (and (xor (xor u n1) a) (xor (xor v n2) b)) c
    rw [Bool.xor_comm a n1, Bool.xor_comm b n2, ← Bool.xor_assoc, ← Bool.xor_assoc]

theorem getWire_sub145 (ρ : Subst145) (x : Nat → Bool) (prior : List Bool) (w : Wire) :
    xor (getWire x prior (subWire145 ρ w)) (negWire145 ρ w) = getWire (val145 ρ x) prior w := by
  cases w with
  | inp i =>
    simp only [subWire145, negWire145, val145, getWire]
    rcases h : ρ i with ⟨_ | j, b⟩ <;> simp
  | gate k => simp [subWire145, negWire145, getWire]
  | const b => simp [subWire145, negWire145, getWire]

theorem runCircuitAux_sub145 (ρ : Subst145) (x : Nat → Bool) :
    ∀ (c : Circuit) (prior : List Bool),
      runCircuitAux x prior (subCircuit145 ρ c) = runCircuitAux (val145 ρ x) prior c := by
  intro c
  induction c with
  | nil => intro _; rfl
  | cons g t ih =>
    intro prior
    have hv : evalGate (subGate145 ρ g).fn (getWire x prior (subGate145 ρ g).lhs)
        (getWire x prior (subGate145 ρ g).rhs)
        = evalGate g.fn (getWire (val145 ρ x) prior g.lhs) (getWire (val145 ρ x) prior g.rhs) := by
      show evalGate (flipFn145 g.fn (negWire145 ρ g.lhs) (negWire145 ρ g.rhs))
        (getWire x prior (subWire145 ρ g.lhs)) (getWire x prior (subWire145 ρ g.rhs)) = _
      rw [evalGate_flip145, getWire_sub145, getWire_sub145]
    have hcons : subCircuit145 ρ (g :: t) = subGate145 ρ g :: subCircuit145 ρ t := rfl
    rw [hcons]
    simp only [runCircuitAux, hv]
    rw [ih]

theorem circuitOutput_sub145 (ρ : Subst145) (c : Circuit) (x : Nat → Bool) :
    circuitOutput (subCircuit145 ρ c) x = circuitOutput c (val145 ρ x) := by
  unfold circuitOutput
  rw [runCircuitAux_sub145]

theorem subCircuit_length145 (ρ : Subst145) (c : Circuit) :
    (subCircuit145 ρ c).length = c.length := by
  simp [subCircuit145]

theorem wireRefOk_sub145 (ρ : Subst145) (off : Nat) (w : Wire) (h : wireRefOk off w) :
    wireRefOk off (subWire145 ρ w) := by
  cases w with
  | inp i =>
    simp only [subWire145]
    rcases ρ i with ⟨_ | j, b⟩ <;> exact trivial
  | gate k => exact h
  | const b => exact h

theorem WFFrom_sub145 (ρ : Subst145) : ∀ (c : Circuit) (off : Nat), WFFrom off c →
    WFFrom off (subCircuit145 ρ c) := by
  intro c
  induction c with
  | nil => intro _ _; exact trivial
  | cons g t ih =>
    intro off h
    exact ⟨wireRefOk_sub145 ρ off g.lhs h.1, wireRefOk_sub145 ρ off g.rhs h.2.1,
      ih (off + 1) h.2.2⟩

theorem subWire_eq_inp145 (ρ : Subst145) (w : Wire) (k : Nat)
    (h : subWire145 ρ w = Wire.inp k) : ∃ i b, w = Wire.inp i ∧ ρ i = (some k, b) := by
  cases w with
  | inp i =>
    simp only [subWire145] at h
    rcases hr : ρ i with ⟨_ | j, b⟩
    · rw [hr] at h
      exact absurd h (by simp)
    · rw [hr] at h
      simp only [Wire.inp.injEq] at h
      exact ⟨i, b, rfl, h ▸ hr⟩
  | gate j => exact absurd h (by simp [subWire145])
  | const j => exact absurd h (by simp [subWire145])

theorem subWire_inp145 (ρ : Subst145) (i k : Nat) (b : Bool) (h : ρ i = (some k, b)) :
    subWire145 ρ (Wire.inp i) = Wire.inp k := by
  simp only [subWire145, h]

theorem referencesInput_iff145 (c : Circuit) (i : Nat) :
    referencesInput c i = true ↔ ∃ g ∈ c, g.lhs = Wire.inp i ∨ g.rhs = Wire.inp i := by
  unfold referencesInput
  simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq]

theorem referencesInput_sub145 (ρ : Subst145) (c : Circuit) (k : Nat)
    (h : referencesInput (subCircuit145 ρ c) k = true) :
    ∃ i b, referencesInput c i = true ∧ ρ i = (some k, b) := by
  obtain ⟨g', hg', hr⟩ := (referencesInput_iff145 _ _).mp h
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  rcases hr with hr | hr
  · obtain ⟨i, b, hw, hρ⟩ := subWire_eq_inp145 ρ g.lhs k hr
    exact ⟨i, b, (referencesInput_iff145 _ _).mpr ⟨g, hg, Or.inl hw⟩, hρ⟩
  · obtain ⟨i, b, hw, hρ⟩ := subWire_eq_inp145 ρ g.rhs k hr
    exact ⟨i, b, (referencesInput_iff145 _ _).mpr ⟨g, hg, Or.inr hw⟩, hρ⟩

theorem referencesInput_sub_of145 (ρ : Subst145) (c : Circuit) (i k : Nat) (b : Bool)
    (hr : referencesInput c i = true) (hρ : ρ i = (some k, b)) :
    referencesInput (subCircuit145 ρ c) k = true := by
  obtain ⟨g, hg, h⟩ := (referencesInput_iff145 _ _).mp hr
  refine (referencesInput_iff145 _ _).mpr ⟨subGate145 ρ g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
  rcases h with h | h
  · left
    show subWire145 ρ g.lhs = _
    rw [h]
    exact subWire_inp145 ρ i k b hρ
  · right
    show subWire145 ρ g.rhs = _
    rw [h]
    exact subWire_inp145 ρ i k b hρ

/-- `reads + |K| ≤ reads` when every input of `K` is read and becomes a constant. -/
theorem reads_sub145 (ρ : Subst145) (c : Circuit) (S S' K : List Nat) (hS' : S'.Nodup)
    (hK : K.Nodup) (hcov : ∀ i, referencesInput c i = true → i ∈ S)
    (hKread : ∀ i ∈ K, referencesInput c i = true) (hKconst : ∀ i ∈ K, (ρ i).1 = none) :
    (S'.filter (referencesInput (subCircuit145 ρ c))).length + K.length
      ≤ (S.filter (referencesInput c)).length := by
  have hpre : ∀ k ∈ S'.filter (referencesInput (subCircuit145 ρ c)),
      ∃ i, referencesInput c i = true ∧ (ρ i).1 = some k := by
    intro k hk
    obtain ⟨i, b, h1, h2⟩ := referencesInput_sub145 ρ c k (List.mem_filter.mp hk).2
    exact ⟨i, h1, by rw [h2]⟩
  let g : Nat → Nat := fun k =>
    (S.find? (fun i => referencesInput c i && decide ((ρ i).1 = some k))).getD 0
  have hg : ∀ k ∈ S'.filter (referencesInput (subCircuit145 ρ c)),
      referencesInput c (g k) = true ∧ (ρ (g k)).1 = some k := by
    intro k hk
    obtain ⟨i, h1, h2⟩ := hpre k hk
    have hex : (S.find? (fun i => referencesInput c i && decide ((ρ i).1 = some k))).isSome :=
      List.find?_isSome.mpr ⟨i, hcov i h1, by simp [h1, h2]⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hex
    have := List.find?_some hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [g, hj, Option.getD_some]
    exact this
  have hnd1 : ((S'.filter (referencesInput (subCircuit145 ρ c))).map g).Nodup := by
    apply nodup_map_on145 g _ (hS'.filter _)
    intro a ha b hb hab
    have h1 := (hg a ha).2
    have h2 := (hg b hb).2
    rw [hab, h2] at h1
    exact (Option.some.inj h1).symm
  have hnd : ((S'.filter (referencesInput (subCircuit145 ρ c))).map g ++ K).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hK, ?_⟩
    intro a ha b hb hab
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have h1 := (hg k hk).2
    have h2 := hKconst b hb
    rw [← hab, h1] at h2
    exact Option.some_ne_none _ h2
  have hsub : ∀ a ∈ (S'.filter (referencesInput (subCircuit145 ρ c))).map g ++ K,
      a ∈ S.filter (referencesInput c) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact List.mem_filter.mpr ⟨hcov _ (hg k hk).1, (hg k hk).1⟩
    · exact List.mem_filter.mpr ⟨hcov _ (hKread a ha), hKread a ha⟩
  have := nodup_length_le145 _ _ hnd hsub
  rwa [List.length_append, List.length_map] at this

/-- The combination of the chart directions with coefficients `v`, at the coordinate `i`. -/
def lin145 (F : List Nat) (dir : Nat → Nat → Bool) (v : Nat → Bool) (i : Nat) : Bool :=
  F.foldr (fun p acc => xor (v p && dir p i) acc) false

/-- The point of the coset with coefficients `v`. -/
def pt145 (F : List Nat) (dir : Nat → Nat → Bool) (x0 v : Nat → Bool) : Nat → Bool :=
  fun i => xor (x0 i) (lin145 F dir v i)

theorem lin145_cons (a : Nat) (F : List Nat) (dir : Nat → Nat → Bool) (v : Nat → Bool) (i : Nat) :
    lin145 (a :: F) dir v i = xor (v a && dir a i) (lin145 F dir v i) := rfl

theorem spanShift_map145 (F : List Nat) (dir : Nat → Nat → Bool) (v : Nat → Bool) :
    spanShift (chartDirs F dir) (F.map v) = fun i => lin145 F dir v i := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    funext i
    have h : spanShift (chartDirs (a :: F) dir) ((a :: F).map v) i
        = (if v a then xor (dir a i) (spanShift (chartDirs F dir) (F.map v) i)
           else spanShift (chartDirs F dir) (F.map v) i) := rfl
    rw [h, ih, lin145_cons]
    cases v a <;> simp

theorem pt145_mem (F : List Nat) (dir : Nat → Nat → Bool) (x0 v : Nat → Bool) :
    CosetPts x0 (chartDirs F dir) (pt145 F dir x0 v) :=
  ⟨F.map v, by funext i; simp only [pt145, spanShift_map145]⟩

theorem lin145_congr (F : List Nat) (dir : Nat → Nat → Bool) (v w : Nat → Bool) (i : Nat)
    (h : ∀ p ∈ F, (v p && dir p i) = (w p && dir p i)) : lin145 F dir v i = lin145 F dir w i := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [lin145_cons, lin145_cons, h a List.mem_cons_self,
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem lin145_zero (F : List Nat) (dir : Nat → Nat → Bool) (v : Nat → Bool) (i : Nat)
    (h : ∀ p ∈ F, dir p i = false) : lin145 F dir v i = false := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [lin145_cons, h a List.mem_cons_self, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    simp

theorem lin145_col (F : List Nat) (dir : Nat → Nat → Bool) (v : Nat → Bool) (i j : Nat)
    (h : ∀ p ∈ F, dir p i = dir p j) : lin145 F dir v i = lin145 F dir v j := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [lin145_cons, lin145_cons, h a List.mem_cons_self,
      ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

theorem chart_sub145 (F F' : List Nat) (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir)
    (hnd : F'.Nodup) (hsub : ∀ p ∈ F', p ∈ F) : DirectionChart F' dir :=
  ⟨hnd, fun i hi j hj => hchart.coordinate i (hsub i hi) j (hsub j hj)⟩

theorem lin145_pivot (F : List Nat) (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir)
    (v : Nat → Bool) (q : Nat) (hq : q ∈ F) : lin145 F dir v q = v q := by
  induction F with
  | nil => cases hq
  | cons a F ih =>
    have hF : DirectionChart F dir := chart_sub145 (a :: F) F dir hchart
      (List.nodup_cons.mp hchart.nodup).2 (fun p hp => List.mem_cons_of_mem _ hp)
    rw [lin145_cons]
    rcases List.mem_cons.mp hq with h | h
    · subst h
      have hzero : lin145 F dir v q = false := by
        apply lin145_zero
        intro p hp
        have hpq : p ≠ q := fun e => (List.nodup_cons.mp hchart.nodup).1 (e ▸ hp)
        rw [hchart.coordinate p (List.mem_cons_of_mem _ hp) q List.mem_cons_self,
          unitDir_ne p q hpq]
      rw [hzero, hchart.coordinate q List.mem_cons_self q List.mem_cons_self, unitDir_self]
      simp
    · have haq : a ≠ q := fun e => (List.nodup_cons.mp hchart.nodup).1 (e ▸ h)
      rw [ih hF h, hchart.coordinate a List.mem_cons_self q (List.mem_cons_of_mem _ h),
        unitDir_ne a q haq]
      simp

/-- The unit coefficient at a pivot `q` of a duplicate-free list gives the direction of `q`. -/
theorem lin145_unit (F : List Nat) (dir : Nat → Nat → Bool) (hF : F.Nodup) (q i : Nat)
    (hq : q ∈ F) : lin145 F dir (fun p => decide (p = q)) i = dir q i := by
  induction F with
  | nil => cases hq
  | cons a F ih =>
    rw [lin145_cons]
    rcases List.mem_cons.mp hq with h | h
    · subst h
      have hzero : lin145 F dir (fun p => decide (p = q)) i = false := by
        have : lin145 F dir (fun p => decide (p = q)) i = lin145 F dir (fun _ => false) i := by
          apply lin145_congr
          intro p hp
          have hpq : p ≠ q := fun e => (List.nodup_cons.mp hF).1 (e ▸ hp)
          simp [hpq]
        rw [this]
        clear this ih
        induction F with
        | nil => rfl
        | cons b F ih2 =>
          rw [lin145_cons, ih2 (List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hF).1
            (List.mem_cons_of_mem _ h), (List.nodup_cons.mp (List.nodup_cons.mp hF).2).2⟩)
            List.mem_cons_self]
          simp
      rw [hzero]
      simp
    · have haq : a ≠ q := fun e => (List.nodup_cons.mp hF).1 (e ▸ h)
      rw [ih (List.nodup_cons.mp hF).2 h]
      simp [haq]

/-- A point of a chart coset is determined by its pivot values. -/
theorem coset_pt145 (F : List Nat) (dir : Nat → Nat → Bool) (hchart : DirectionChart F dir)
    (x0 y : Nat → Bool) (hy : CosetPts x0 (chartDirs F dir) y) :
    y = pt145 F dir x0 (fun p => xor (y p) (x0 p)) := by
  apply coset_unique_a1 F dir hchart x0 y _ hy (pt145_mem _ _ _ _)
  intro j hj
  show y j = xor (x0 j) (lin145 F dir (fun p => xor (y p) (x0 p)) j)
  rw [lin145_pivot F dir hchart _ j hj, Bool.xor_comm (y j), ← Bool.xor_assoc, Bool.xor_self,
    Bool.false_xor]

/-- If one coset lies in another, every combination of its directions is one of the other's. -/
theorem lin_of_subset145 (F F' : List Nat) (dir dir' : Nat → Nat → Bool)
    (hchart : DirectionChart F dir)
    (hsub : ∀ y, CosetPts (fun _ => false) (chartDirs F' dir') y →
      CosetPts (fun _ => false) (chartDirs F dir) y) (v : Nat → Bool) :
    ∃ w, ∀ i, lin145 F' dir' v i = lin145 F dir w i := by
  have h := hsub _ (pt145_mem F' dir' (fun _ => false) v)
  have h' := coset_pt145 F dir hchart _ _ h
  refine ⟨fun p => xor (pt145 F' dir' (fun _ => false) v p) false, fun i => ?_⟩
  have := congrFun h' i
  simpa only [pt145, Bool.false_xor] using this

/-- Whether the form of coordinate `i` vanishes on the domain. -/
def zeroCol145 (F : List Nat) (dir : Nat → Nat → Bool) (i : Nat) : Bool :=
  F.all (fun p => !dir p i)

/-- Whether coordinates `i` and `j` have the same form. -/
def colEq145 (F : List Nat) (dir : Nat → Nat → Bool) (i j : Nat) : Bool :=
  F.all (fun p => dir p i == dir p j)

theorem zeroCol_true145 (F : List Nat) (dir : Nat → Nat → Bool) (i : Nat) :
    zeroCol145 F dir i = true ↔ ∀ p ∈ F, dir p i = false := by
  simp [zeroCol145, List.all_eq_true]

theorem zeroCol_false145 (F : List Nat) (dir : Nat → Nat → Bool) (i : Nat) :
    zeroCol145 F dir i = false ↔ ∃ p ∈ F, dir p i = true := by
  simp [zeroCol145, List.all_eq_false]

theorem colEq_true145 (F : List Nat) (dir : Nat → Nat → Bool) (i j : Nat) :
    colEq145 F dir i j = true ↔ ∀ p ∈ F, dir p i = dir p j := by
  simp [colEq145, List.all_eq_true]

theorem colEq_refl145 (F : List Nat) (dir : Nat → Nat → Bool) (i : Nat) :
    colEq145 F dir i i = true := by
  rw [colEq_true145]
  exact fun _ _ => rfl

theorem colEq_symm145 {F : List Nat} {dir : Nat → Nat → Bool} {i j : Nat}
    (h : colEq145 F dir i j = true) : colEq145 F dir j i = true := by
  rw [colEq_true145] at h ⊢
  exact fun p hp => (h p hp).symm

theorem colEq_trans145 {F : List Nat} {dir : Nat → Nat → Bool} {i j k : Nat}
    (h : colEq145 F dir i j = true) (h' : colEq145 F dir j k = true) :
    colEq145 F dir i k = true := by
  rw [colEq_true145] at h h' ⊢
  exact fun p hp => (h p hp).trans (h' p hp)

theorem zeroCol_lin145 (F : List Nat) (dir : Nat → Nat → Bool) (hF : F.Nodup) (i : Nat) :
    zeroCol145 F dir i = true ↔ ∀ v, lin145 F dir v i = false := by
  rw [zeroCol_true145]
  constructor
  · intro h v
    exact lin145_zero F dir v i h
  · intro h p hp
    have := h (fun q => decide (q = p))
    rwa [lin145_unit F dir hF p i hp] at this

theorem colEq_lin145 (F : List Nat) (dir : Nat → Nat → Bool) (hF : F.Nodup) (i j : Nat) :
    colEq145 F dir i j = true ↔ ∀ v, lin145 F dir v i = lin145 F dir v j := by
  rw [colEq_true145]
  constructor
  · intro h v
    exact lin145_col F dir v i j h
  · intro h p hp
    have := h (fun q => decide (q = p))
    rwa [lin145_unit F dir hF p i hp, lin145_unit F dir hF p j hp] at this

/-- Two charts of one coset agree on which forms vanish. -/
theorem zeroCol_same145 (F F' : List Nat) (dir dir' : Nat → Nat → Bool)
    (hchart : DirectionChart F dir) (hchart' : DirectionChart F' dir')
    (hsame : ∀ x0 y, CosetPts x0 (chartDirs F' dir') y ↔ CosetPts x0 (chartDirs F dir) y)
    (i : Nat) : zeroCol145 F' dir' i = zeroCol145 F dir i := by
  rw [Bool.eq_iff_iff, zeroCol_lin145 F' dir' hchart'.nodup, zeroCol_lin145 F dir hchart.nodup]
  constructor
  · intro h v
    obtain ⟨w, hw⟩ := lin_of_subset145 F' F dir' dir hchart'
      (fun y hy => (hsame _ y).mpr hy) v
    rw [hw i]
    exact h w
  · intro h v
    obtain ⟨w, hw⟩ := lin_of_subset145 F F' dir dir' hchart
      (fun y hy => (hsame _ y).mp hy) v
    rw [hw i]
    exact h w

theorem colEq_same145 (F F' : List Nat) (dir dir' : Nat → Nat → Bool)
    (hchart : DirectionChart F dir) (hchart' : DirectionChart F' dir')
    (hsame : ∀ x0 y, CosetPts x0 (chartDirs F' dir') y ↔ CosetPts x0 (chartDirs F dir) y)
    (i j : Nat) : colEq145 F' dir' i j = colEq145 F dir i j := by
  rw [Bool.eq_iff_iff, colEq_lin145 F' dir' hchart'.nodup, colEq_lin145 F dir hchart.nodup]
  constructor
  · intro h v
    obtain ⟨w, hw⟩ := lin_of_subset145 F' F dir' dir hchart'
      (fun y hy => (hsame _ y).mpr hy) v
    rw [hw i, hw j]
    exact h w
  · intro h v
    obtain ⟨w, hw⟩ := lin_of_subset145 F F' dir dir' hchart
      (fun y hy => (hsame _ y).mp hy) v
    rw [hw i, hw j]
    exact h w

/-- Every pivot outside `K` has a direction vanishing on `K`. -/
def Max145 (F : List Nat) (dir : Nat → Nat → Bool) (K : List Nat) : Prop :=
  ∀ p ∈ F, p ∉ K → ∀ k ∈ K, dir p k = false

/-- Pivots can be exchanged into `K` until every pivot outside `K` vanishes on `K`, keeping
    the property for a subset `K0` that already has it. -/
theorem exists_max145 (K0 K : List Nat) (hsub : ∀ k ∈ K0, k ∈ K) :
    ∀ (n : Nat) (F : List Nat) (dir : Nat → Nat → Bool),
      (F.filter (fun p => decide (p ∉ K))).length = n → DirectionChart F dir → Max145 F dir K0 →
      ∃ (F' : List Nat) (dir' : Nat → Nat → Bool), DirectionChart F' dir' ∧
        (∀ x0 y, CosetPts x0 (chartDirs F' dir') y ↔ CosetPts x0 (chartDirs F dir) y) ∧
        F'.length = F.length ∧ (∀ p ∈ F', p ∈ F ∨ p ∈ K) ∧ Max145 F' dir' K ∧
        Max145 F' dir' K0 := by
  intro n
  induction n with
  | zero =>
    intro F dir hn hchart h0
    refine ⟨F, dir, hchart, fun _ _ => Iff.rfl, rfl, fun p hp => Or.inl hp, ?_, h0⟩
    intro p hp hpK
    have : p ∈ F.filter (fun p => decide (p ∉ K)) := List.mem_filter.mpr ⟨hp, by simpa using hpK⟩
    rw [List.length_eq_zero_iff.mp hn] at this
    cases this
  | succ n ih =>
    intro F dir hn hchart h0
    by_cases hM : Max145 F dir K
    · exact ⟨F, dir, hchart, fun _ _ => Iff.rfl, rfl, fun p hp => Or.inl hp, hM, h0⟩
    have hex : ∃ p ∈ F, p ∉ K ∧ ∃ k ∈ K, dir p k = true := by
      refine Classical.byContradiction (fun h => hM (fun p hp hpK k hk => ?_))
      cases hd : dir p k
      · rfl
      · exact absurd ⟨p, hp, hpK, k, hk, hd⟩ h
    obtain ⟨p, hp, hpK, k, hk, hpk⟩ := hex
    have hkF : k ∉ F := by
      intro h
      have hpk' : p ≠ k := fun e => hpK (e ▸ hk)
      rw [hchart.coordinate p hp k h, unitDir_ne p k hpk'] at hpk
      exact Bool.false_ne_true hpk
    have hchart1 : DirectionChart (k :: F.erase p) (exchangeDirection dir p k) :=
      directionChart_exchange F dir hchart p k hp hkF hpk
    have hmeas : ((k :: F.erase p).filter (fun q => decide (q ∉ K))).length = n := by
      rw [List.filter_cons_of_neg (by simpa using hk)]
      have := length_filter_erase145 F p hp (fun q => decide (q ∉ K)) (by simpa using hpK)
      omega
    have hpK0 : p ∉ K0 := fun h => hpK (hsub p h)
    have h01 : Max145 (k :: F.erase p) (exchangeDirection dir p k) K0 := by
      intro i hi hiK0 k0 hk0
      rcases List.mem_cons.mp hi with h | h
      · subst h
        have : exchangeDirection dir p i i = dir p := by
          unfold exchangeDirection
          rw [ite_eq_left rfl]
        rw [this]
        exact h0 p hp hpK0 k0 hk0
      · have hiF : i ∈ F := List.mem_of_mem_erase h
        have hik : i ≠ k := fun e => hkF (e ▸ hiF)
        unfold exchangeDirection pivotDirection
        rw [ite_eq_right hik]
        have h1 := h0 i hiF hiK0 k0 hk0
        have h2 := h0 p hp hpK0 k0 hk0
        split
        · show xor (dir i k0) (dir p k0) = false
          rw [h1, h2]
          rfl
        · exact h1
    obtain ⟨F', dir', hc', hs', hl', hm', hMax, hMax0⟩ := ih _ _ hmeas hchart1 h01
    refine ⟨F', dir', hc', ?_, ?_, ?_, hMax, hMax0⟩
    · intro x0 y
      rw [hs', exchangeCoset_iff F dir p k hp hkF]
    · rw [hl', List.length_cons, List.length_erase_of_mem hp]
      have : 0 < F.length := List.length_pos_of_mem hp
      omega
    · intro q hq
      rcases hm' q hq with h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (h ▸ hk)
        · exact Or.inl (List.mem_of_mem_erase h)
      · exact Or.inr h

/-- A state after a section: the chart and the target of a normal state, without the demands
    on the forms. -/
structure State145.Pre (σ : State145) : Prop where
  wf : WF σ.c
  Snodup : σ.S.Nodup
  Renodup : σ.Re.Nodup
  realSub : ∀ i ∈ σ.Re, i ∈ σ.S
  covers : ∀ k, referencesInput σ.c k = true → k ∈ σ.S
  chart : DirectionChart σ.Fp σ.dir
  pivotsSub : ∀ p ∈ σ.Fp, p ∈ σ.S
  correct : CorrectOnCoset σ.sign σ.r σ.Re σ.c σ.x0 (chartDirs σ.Fp σ.dir)

theorem State145.Normal.pre {σ : State145} (h : σ.Normal) : σ.Pre :=
  ⟨h.wf, h.Snodup, h.Renodup, h.realSub, h.covers, h.chart, h.pivotsSub, h.correct⟩

/-- The domain of a state. -/
def State145.Dom (σ : State145) (y : Nat → Bool) : Prop :=
  CosetPts σ.x0 (chartDirs σ.Fp σ.dir) y

theorem State145.Pre.output {σ : State145} (h : σ.Pre) {y : Nat → Bool} (hy : σ.Dom y) :
    circuitOutput σ.c y = GMOD3 σ.sign σ.r σ.Re y :=
  (CorrectOnCoset_iff_pts _ _ _ _ _ _).mp h.correct y hy

theorem State145.accepting_dom (σ : State145) :
    σ.Accepting ↔ ∃ y, σ.Dom y ∧ circuitOutput σ.c y = true := by
  constructor
  · rintro ⟨mask, h⟩
    exact ⟨σ.point mask, ⟨mask, rfl⟩, h⟩
  · rintro ⟨y, ⟨mask, hy⟩, h⟩
    refine ⟨mask, ?_⟩
    have : σ.point mask = y := hy.symm
    rw [this]
    exact h

/-- The coordinates with the same form as `i`. -/
def cls145 (σ : State145) (i : Nat) : List Nat := σ.S.filter (colEq145 σ.Fp σ.dir i)

/-- The representative of the class of `i`: its pivot, if there is one. -/
def rep145 (σ : State145) (i : Nat) : Nat :=
  ((cls145 σ i).filter (fun j => decide (j ∈ σ.Fp)) ++ cls145 σ i).headD i

/-- The coordinates whose form does not vanish. -/
def nz145 (σ : State145) : List Nat := σ.S.filter (fun i => !zeroCol145 σ.Fp σ.dir i)

/-- One representative for every class of a nonvanishing form. -/
def reps145 (σ : State145) : List Nat := (nz145 σ).filter (fun i => decide (rep145 σ i = i))

/-- The coefficient of a coordinate, as a residue mod 3. -/
def coeff145 (sign : Nat → Bool) (j : Nat) : Nat := if sign j then 2 else 1

/-- The phase of `j` against its representative. -/
def kappa145 (σ : State145) (j : Nat) : Bool := xor (σ.x0 j) (σ.x0 (rep145 σ j))

/-- The coefficient `j` contributes to its representative. -/
def gam145 (σ : State145) (j : Nat) : Nat :=
  if kappa145 σ j then 2 * coeff145 σ.sign j else coeff145 σ.sign j

/-- The real members of the class represented by `k`. -/
def mem145 (σ : State145) (k : Nat) : List Nat :=
  σ.Re.filter (fun j => !zeroCol145 σ.Fp σ.dir j && decide (rep145 σ j = k))

/-- The coefficient of the merged class represented by `k`. -/
def mcoef145 (σ : State145) (k : Nat) : Nat := ((mem145 σ k).map (gam145 σ)).sum

/-- The constant that the merges and removals move into the residue. -/
def mconst145 (σ : State145) : Nat :=
  (σ.Re.map (fun j => if zeroCol145 σ.Fp σ.dir j
    then (if σ.x0 j then coeff145 σ.sign j else 0)
    else (if kappa145 σ j then coeff145 σ.sign j else 0))).sum

/-- The substitution of the merge: constants for vanishing forms, the representative (with its
    phase) for the others. -/
def cleanSub145 (σ : State145) : Subst145 := fun i =>
  if i ∈ σ.S then
    (if zeroCol145 σ.Fp σ.dir i then (none, σ.x0 i) else (some (rep145 σ i), kappa145 σ i))
  else (some i, false)

/-- Constant coordinates removed and equal forms merged, their coefficients added. -/
def clean145 (σ : State145) : State145 :=
  { c := subCircuit145 (cleanSub145 σ) σ.c
    sign := fun k => decide (mcoef145 σ k % 3 = 2)
    r := σ.r + 2 * mconst145 σ
    x0 := σ.x0
    S := reps145 σ
    Re := (reps145 σ).filter (fun k => decide (mcoef145 σ k % 3 ≠ 0))
    Fp := σ.Fp
    dir := σ.dir }

theorem mem_cls145 (σ : State145) (i j : Nat) :
    j ∈ cls145 σ i ↔ j ∈ σ.S ∧ colEq145 σ.Fp σ.dir i j = true :=
  List.mem_filter

theorem cls_self145 (σ : State145) {i : Nat} (hi : i ∈ σ.S) : i ∈ cls145 σ i :=
  (mem_cls145 σ i i).mpr ⟨hi, colEq_refl145 _ _ _⟩

theorem rep_mem_cls145 (σ : State145) {i : Nat} (hi : i ∈ σ.S) : rep145 σ i ∈ cls145 σ i := by
  unfold rep145
  have hne : (cls145 σ i).filter (fun j => decide (j ∈ σ.Fp)) ++ cls145 σ i ≠ [] := by
    intro h
    have := (List.append_eq_nil_iff.mp h).2
    exact absurd (cls_self145 σ hi) (this ▸ List.not_mem_nil)
  cases hl : (cls145 σ i).filter (fun j => decide (j ∈ σ.Fp)) ++ cls145 σ i with
  | nil => exact absurd hl hne
  | cons a t =>
    have ha : a ∈ (cls145 σ i).filter (fun j => decide (j ∈ σ.Fp)) ++ cls145 σ i := by
      rw [hl]
      exact List.mem_cons_self
    rcases List.mem_append.mp ha with h | h
    · exact (List.mem_filter.mp h).1
    · exact h

theorem rep_colEq145 (σ : State145) {i : Nat} (hi : i ∈ σ.S) :
    rep145 σ i ∈ σ.S ∧ colEq145 σ.Fp σ.dir i (rep145 σ i) = true :=
  (mem_cls145 σ i _).mp (rep_mem_cls145 σ hi)

theorem cls_congr145 (σ : State145) {i j : Nat} (h : colEq145 σ.Fp σ.dir i j = true) :
    cls145 σ i = cls145 σ j := by
  apply List.filter_congr
  intro x _
  rw [Bool.eq_iff_iff]
  exact ⟨fun h' => colEq_trans145 (colEq_symm145 h) h', fun h' => colEq_trans145 h h'⟩

theorem rep_congr145 (σ : State145) {i j : Nat} (hi : i ∈ σ.S)
    (h : colEq145 σ.Fp σ.dir i j = true) : rep145 σ i = rep145 σ j := by
  have hc := cls_congr145 σ h
  have hne : (cls145 σ i).filter (fun x => decide (x ∈ σ.Fp)) ++ cls145 σ i ≠ [] := by
    intro h'
    have := (List.append_eq_nil_iff.mp h').2
    exact absurd (cls_self145 σ hi) (this ▸ List.not_mem_nil)
  unfold rep145
  rw [← hc]
  cases hl : (cls145 σ i).filter (fun x => decide (x ∈ σ.Fp)) ++ cls145 σ i with
  | nil => exact absurd hl hne
  | cons a t => rfl

theorem rep_idem145 (σ : State145) {i : Nat} (hi : i ∈ σ.S) :
    rep145 σ (rep145 σ i) = rep145 σ i :=
  (rep_congr145 σ (rep_colEq145 σ hi).1 (colEq_symm145 (rep_colEq145 σ hi).2))

theorem pivot_col145 {σ : State145} (hchart : DirectionChart σ.Fp σ.dir) {i j : Nat}
    (hi : i ∈ σ.Fp) (hj : j ∈ σ.Fp) (h : colEq145 σ.Fp σ.dir i j = true) : j = i := by
  refine Classical.byContradiction (fun hne => ?_)
  have := (colEq_true145 _ _ _ _).mp h j hj
  rw [hchart.coordinate j hj i hi, hchart.coordinate j hj j hj, unitDir_ne j i hne,
    unitDir_self] at this
  exact Bool.false_ne_true this

theorem rep_pivot145 {σ : State145} (hchart : DirectionChart σ.Fp σ.dir) {i : Nat}
    (hi : i ∈ σ.Fp) (hiS : i ∈ σ.S) : rep145 σ i = i := by
  unfold rep145
  have hmem : i ∈ (cls145 σ i).filter (fun j => decide (j ∈ σ.Fp)) :=
    List.mem_filter.mpr ⟨cls_self145 σ hiS, by simpa using hi⟩
  cases hl : (cls145 σ i).filter (fun j => decide (j ∈ σ.Fp)) with
  | nil => rw [hl] at hmem; cases hmem
  | cons a t =>
    have ha : a ∈ (cls145 σ i).filter (fun j => decide (j ∈ σ.Fp)) := by
      rw [hl]
      exact List.mem_cons_self
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
    exact pivot_col145 hchart hi (of_decide_eq_true h2) ((mem_cls145 σ i a).mp h1).2

theorem zeroCol_congr145 (F : List Nat) (dir : Nat → Nat → Bool) {i j : Nat}
    (h : colEq145 F dir i j = true) : zeroCol145 F dir i = zeroCol145 F dir j := by
  rw [Bool.eq_iff_iff, zeroCol_true145, zeroCol_true145]
  rw [colEq_true145] at h
  exact ⟨fun h' p hp => (h p hp) ▸ h' p hp, fun h' p hp => (h p hp).symm ▸ h' p hp⟩

theorem mem_nz145 (σ : State145) (i : Nat) :
    i ∈ nz145 σ ↔ i ∈ σ.S ∧ zeroCol145 σ.Fp σ.dir i = false := by
  unfold nz145
  rw [List.mem_filter]
  simp

theorem mem_reps145 (σ : State145) (k : Nat) :
    k ∈ reps145 σ ↔ k ∈ nz145 σ ∧ rep145 σ k = k := by
  unfold reps145
  rw [List.mem_filter]
  simp

theorem rep_mem_reps145 (σ : State145) {i : Nat} (hi : i ∈ nz145 σ) : rep145 σ i ∈ reps145 σ := by
  obtain ⟨hiS, hnz⟩ := (mem_nz145 σ i).mp hi
  obtain ⟨hrS, hr⟩ := rep_colEq145 σ hiS
  refine (mem_reps145 σ _).mpr ⟨(mem_nz145 σ _).mpr ⟨hrS, ?_⟩, rep_idem145 σ hiS⟩
  rw [← zeroCol_congr145 _ _ hr]
  exact hnz

theorem reps_nodup145 {σ : State145} (h : σ.S.Nodup) : (reps145 σ).Nodup :=
  (h.filter _).filter _

/-- On the domain, a vanishing form is constant and equal forms differ by their phase. -/
theorem dom_zeroCol145 {σ : State145} (hchart : DirectionChart σ.Fp σ.dir) {y : Nat → Bool}
    (hy : σ.Dom y) {i : Nat} (h : zeroCol145 σ.Fp σ.dir i = true) : y i = σ.x0 i := by
  have hp := coset_pt145 σ.Fp σ.dir hchart σ.x0 y hy
  rw [hp]
  show xor (σ.x0 i) (lin145 σ.Fp σ.dir _ i) = σ.x0 i
  rw [(zeroCol_lin145 _ _ hchart.nodup i).mp h, Bool.xor_false]

theorem dom_colEq145 {σ : State145} (hchart : DirectionChart σ.Fp σ.dir) {y : Nat → Bool}
    (hy : σ.Dom y) {i j : Nat} (h : colEq145 σ.Fp σ.dir i j = true) :
    y i = xor (y j) (xor (σ.x0 i) (σ.x0 j)) := by
  have hp := coset_pt145 σ.Fp σ.dir hchart σ.x0 y hy
  have e : lin145 σ.Fp σ.dir (fun p => xor (y p) (σ.x0 p)) i
      = lin145 σ.Fp σ.dir (fun p => xor (y p) (σ.x0 p)) j :=
    (colEq_lin145 _ _ hchart.nodup i j).mp h _
  have hi : y i = xor (σ.x0 i) (lin145 σ.Fp σ.dir (fun p => xor (y p) (σ.x0 p)) i) :=
    congrFun hp i
  have hj : y j = xor (σ.x0 j) (lin145 σ.Fp σ.dir (fun p => xor (y p) (σ.x0 p)) j) :=
    congrFun hp j
  rw [hi, hj, e]
  generalize lin145 σ.Fp σ.dir (fun p => xor (y p) (σ.x0 p)) j = L
  generalize σ.x0 i = a
  generalize σ.x0 j = b
  rw [show xor (xor b L) (xor a b) = xor a (xor L (xor b b)) by
      simp only [Bool.xor_comm, Bool.xor_left_comm], Bool.xor_self,
    Bool.xor_false]

theorem val_cleanSub145 {σ : State145} (hchart : DirectionChart σ.Fp σ.dir) {y : Nat → Bool}
    (hy : σ.Dom y) {i : Nat} (hi : i ∈ σ.S) : val145 (cleanSub145 σ) y i = y i := by
  unfold val145 cleanSub145
  rw [ite_eq_left hi]
  cases hz : zeroCol145 σ.Fp σ.dir i
  · simp only [Bool.false_eq_true, ite_false]
    exact (dom_colEq145 hchart hy (rep_colEq145 σ hi).2).symm
  · simp only [ite_true]
    exact (dom_zeroCol145 hchart hy hz).symm

theorem output_clean145 {σ : State145} (h : σ.Pre) {y : Nat → Bool} (hy : σ.Dom y) :
    circuitOutput (clean145 σ).c y = circuitOutput σ.c y := by
  show circuitOutput (subCircuit145 (cleanSub145 σ) σ.c) y = _
  rw [circuitOutput_sub145]
  unfold circuitOutput
  rw [runCircuitAux_congr_of_refs (val145 (cleanSub145 σ) y) y σ.c
    (fun k hk => val_cleanSub145 h.chart hy (h.covers k hk))]

theorem coeff_ne145 (sign : Nat → Bool) (j : Nat) : coeff145 sign j % 3 ≠ 0 := by
  unfold coeff145
  split <;> omega

theorem gam_ne145 (σ : State145) (j : Nat) : gam145 σ j % 3 ≠ 0 := by
  have := coeff_ne145 σ.sign j
  unfold gam145
  split <;> omega

theorem ite_not_add145 (b : Bool) (c : Nat) :
    (if !b then c else 0) + (if b then c else 0) = c := by
  cases b <;> simp

theorem ite_mul145 (b : Bool) (k c : Nat) :
    (if b then k * c else 0) = k * (if b then c else 0) := by
  cases b <;> simp

/-- `c [b + k] = c [k] + c (-1)^k [b]` over `F_3`. -/
theorem ite_xor145 (b k : Bool) (c : Nat) :
    (if xor b k then c else 0) % 3
      = ((if k then c else 0) + (if b then (if k then 2 * c else c) else 0)) % 3 := by
  cases k
  · simp
  · have h1 := ite_not_add145 b c
    have h2 := ite_mul145 b 2 c
    rw [Bool.xor_true]
    simp only [ite_true]
    omega

theorem wsum_clean145 {σ : State145} (h : σ.Pre) {y : Nat → Bool} (hy : σ.Dom y) :
    wsumOver σ.sign σ.Re y % 3 =
      (mconst145 σ + ((reps145 σ).map (fun k => if y k then mcoef145 σ k else 0)).sum) % 3 := by
  have hsplit : (σ.Re.map (fun j => wcontrib σ.sign j y)).sum % 3 =
      (σ.Re.map (fun j => (if zeroCol145 σ.Fp σ.dir j
          then (if σ.x0 j then coeff145 σ.sign j else 0)
          else (if kappa145 σ j then coeff145 σ.sign j else 0))
        + (if !zeroCol145 σ.Fp σ.dir j then (if y (rep145 σ j) then gam145 σ j else 0)
          else 0))).sum % 3 := by
    apply sum_map_mod3_145
    intro j hj
    have hjS := h.realSub j hj
    unfold wcontrib
    cases hz : zeroCol145 σ.Fp σ.dir j
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      have e := dom_colEq145 h.chart hy (rep_colEq145 σ hjS).2
      have e' : y j = xor (y (rep145 σ j)) (kappa145 σ j) := e
      rw [e']
      exact ite_xor145 (y (rep145 σ j)) (kappa145 σ j) (coeff145 σ.sign j)
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [dom_zeroCol145 h.chart hy hz]
      rfl
  have hreg : (σ.Re.map (fun j => if !zeroCol145 σ.Fp σ.dir j
        then (if y (rep145 σ j) then gam145 σ j else 0) else 0)).sum
      = ((reps145 σ).map (fun k => if y k then mcoef145 σ k else 0)).sum := by
    rw [sum_map_filter145 σ.Re (fun j => !zeroCol145 σ.Fp σ.dir j)
      (fun j => if y (rep145 σ j) then gam145 σ j else 0)]
    rw [sum_by_key145 (rep145 σ) _ (reps145 σ) (reps_nodup145 h.Snodup)
      (σ.Re.filter (fun j => !zeroCol145 σ.Fp σ.dir j))]
    · congr 1
      apply List.map_congr_left
      intro k _
      have hf : (σ.Re.filter (fun j => !zeroCol145 σ.Fp σ.dir j)).filter
          (fun j => decide (rep145 σ j = k)) = mem145 σ k := by
        unfold mem145
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        exact Bool.and_comm _ _
      rw [hf]
      have : (mem145 σ k).map (fun j => if y (rep145 σ j) then gam145 σ j else 0)
          = (mem145 σ k).map (fun j => if y k then gam145 σ j else 0) := by
        apply List.map_congr_left
        intro j hj
        have := (List.mem_filter.mp hj).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        rw [this.2]
      rw [this]
      unfold mcoef145
      cases y k
      · simp only [Bool.false_eq_true, ite_false]
        induction mem145 σ k with
        | nil => rfl
        | cons _ _ ih => simpa using ih
      · simp
    · intro j hj
      obtain ⟨hjR, hz⟩ := List.mem_filter.mp hj
      exact rep_mem_reps145 σ ((mem_nz145 σ j).mpr ⟨h.realSub j hjR, by simpa using hz⟩)
  unfold wsumOver
  rw [hsplit, sum_map_add145, hreg]
  rfl

theorem wsum_cleanRe145 (σ : State145) (y : Nat → Bool) :
    wsumOver (clean145 σ).sign (clean145 σ).Re y % 3 =
      ((reps145 σ).map (fun k => if y k then mcoef145 σ k else 0)).sum % 3 := by
  have h1 : (wsumOver (clean145 σ).sign (clean145 σ).Re y)
      = (((reps145 σ).filter (fun k => decide (mcoef145 σ k % 3 ≠ 0))).map
          (fun k => wcontrib (clean145 σ).sign k y)).sum := rfl
  rw [h1, ← sum_map_filter145 (reps145 σ) (fun k => decide (mcoef145 σ k % 3 ≠ 0))]
  apply sum_map_mod3_145
  intro k _
  by_cases hm : mcoef145 σ k % 3 = 0
  · rw [ite_eq_right (by simpa using hm)]
    split <;> omega
  · rw [ite_eq_left (by simpa using hm)]
    unfold wcontrib
    show (if y k then (if decide (mcoef145 σ k % 3 = 2) then 2 else 1) else 0) % 3 = _
    cases y k
    · rfl
    · by_cases h2 : mcoef145 σ k % 3 = 2
      · simp [h2]
      · have h1 : mcoef145 σ k % 3 = 1 := by omega
        simp [h1]

theorem clean145_pre {σ : State145} (h : σ.Pre) : (clean145 σ).Pre := by
  refine ⟨WFFrom_sub145 _ _ _ h.wf, reps_nodup145 h.Snodup, (reps_nodup145 h.Snodup).filter _,
    fun i hi => (List.mem_filter.mp hi).1, ?_, h.chart, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, b, hr, hρ⟩ := referencesInput_sub145 _ _ k hk
    have hiS := h.covers i hr
    unfold cleanSub145 at hρ
    rw [ite_eq_left hiS] at hρ
    cases hz : zeroCol145 σ.Fp σ.dir i
    · rw [hz] at hρ
      simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq, Option.some.injEq] at hρ
      show k ∈ reps145 σ
      rw [← hρ.1]
      exact rep_mem_reps145 σ ((mem_nz145 σ i).mpr ⟨hiS, hz⟩)
    · rw [hz] at hρ
      simp at hρ
  · intro p hp
    show p ∈ reps145 σ
    have hpS := h.pivotsSub p hp
    have hz : zeroCol145 σ.Fp σ.dir p = false := by
      rw [zeroCol_false145]
      exact ⟨p, hp, by rw [h.chart.coordinate p hp p hp, unitDir_self]⟩
    exact (mem_reps145 σ p).mpr ⟨(mem_nz145 σ p).mpr ⟨hpS, hz⟩, rep_pivot145 h.chart hp hpS⟩
  · refine (CorrectOnCoset_iff_pts _ _ _ _ _ _).mpr (fun y hy => ?_)
    have hy' : σ.Dom y := hy
    rw [output_clean145 h hy', h.output hy']
    unfold GMOD3
    rw [decide_eq_decide]
    have h1 := wsum_clean145 h hy'
    have h2 := wsum_cleanRe145 σ y
    show wsumOver σ.sign σ.Re y % 3 = σ.r % 3 ↔
      wsumOver (clean145 σ).sign (clean145 σ).Re y % 3 = (σ.r + 2 * mconst145 σ) % 3
    omega

theorem clean145_nonzero {σ : State145} (k : Nat) (hk : k ∈ (clean145 σ).S) :
    ∃ p ∈ (clean145 σ).Fp, (clean145 σ).dir p k = true :=
  (zeroCol_false145 _ _ _).mp ((mem_nz145 σ k).mp ((mem_reps145 σ k).mp hk).1).2

theorem clean145_distinct {σ : State145} (i : Nat) (hi : i ∈ (clean145 σ).S) (j : Nat)
    (hj : j ∈ (clean145 σ).S) (hij : i ≠ j) :
    ∃ p ∈ (clean145 σ).Fp, (clean145 σ).dir p i ≠ (clean145 σ).dir p j := by
  refine Classical.byContradiction (fun hne => hij ?_)
  have hc : colEq145 σ.Fp σ.dir i j = true := by
    rw [colEq_true145]
    intro p hp
    exact Classical.byContradiction (fun h => hne ⟨p, hp, h⟩)
  have hiS : i ∈ σ.S := ((mem_nz145 σ i).mp ((mem_reps145 σ i).mp hi).1).1
  have h1 := ((mem_reps145 σ i).mp hi).2
  have h2 := ((mem_reps145 σ j).mp hj).2
  rw [← h1, ← h2]
  exact rep_congr145 σ hiS hc

theorem reads_clean145 {σ : State145} (h : σ.Pre) (K : List Nat) (hK : K.Nodup)
    (hKread : ∀ i ∈ K, referencesInput σ.c i = true)
    (hKzero : ∀ i ∈ K, zeroCol145 σ.Fp σ.dir i = true) :
    reads145 (clean145 σ) + K.length ≤ reads145 σ := by
  refine reads_sub145 (cleanSub145 σ) σ.c σ.S (reps145 σ) K (reps_nodup145 h.Snodup) hK
    h.covers hKread ?_
  intro i hi
  unfold cleanSub145
  rw [ite_eq_left (h.covers i (hKread i hi)), ite_eq_left (hKzero i hi)]

/-- Cut the domain by `ell y = b`, eliminating the pivot `p`. -/
def sect145 (σ : State145) (ell : (Nat → Bool) → Bool) (p : Nat) (b : Bool) : State145 :=
  { σ with Fp := σ.Fp.erase p, dir := pivotDirection ell σ.dir p,
           x0 := pivotBase ell σ.dir p b σ.x0 }

theorem sect145_dom {σ : State145} (hchart : DirectionChart σ.Fp σ.dir)
    {ell : (Nat → Bool) → Bool} (hlin : BoolLinearForm ell) {p : Nat} (hp : p ∈ σ.Fp)
    (hpell : ell (σ.dir p) = true) (b : Bool) (y : Nat → Bool) :
    (sect145 σ ell p b).Dom y ↔ σ.Dom y ∧ ell y = b :=
  pivot_exact_a4 hlin σ.Fp σ.dir hchart p hp hpell b σ.x0 y

theorem sect145_pre {σ : State145} (h : σ.Pre) (ell : (Nat → Bool) → Bool) {p : Nat}
    (hp : p ∈ σ.Fp) (b : Bool) : (sect145 σ ell p b).Pre :=
  ⟨h.wf, h.Snodup, h.Renodup, h.realSub, h.covers, directionChart_pivot σ.Fp σ.dir h.chart p hp,
    fun q hq => h.pivotsSub q (List.mem_of_mem_erase hq),
    CorrectOnCoset.pivot _ _ _ _ ell σ.Fp σ.dir p hp b σ.x0 h.correct⟩
