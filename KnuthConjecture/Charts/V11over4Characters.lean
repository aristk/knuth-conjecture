import KnuthConjecture.Foundations.GateEliminationClassify

/-- Inner product over F_2, in the shape of `spanShift`. -/
def dotB : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | u :: us, v :: vs => if v then xor u (dotB us vs) else dotB us vs

/-- All masks of length `k`. -/
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allMasks k).map (fun m => false :: m) ++ (allMasks k).map (fun m => true :: m)

def signZ (b : Bool) : Int := if b then -1 else 1
def bitZ (b : Bool) : Int := if b then 1 else 0
def chiZ (w m : List Bool) : Int := signZ (dotB w m)

theorem dotB_nil_right (u : List Bool) : dotB u [] = false := by
  cases u <;> rfl

theorem spanShift_eq_dotB (G : List (Nat → Bool)) (mask : List Bool) (i : Nat) :
    spanShift G mask i = dotB (G.map (fun g => g i)) mask := by
  induction G generalizing mask with
  | nil => simp [spanShift, dotB]
  | cons g gs ih =>
    cases mask with
    | nil => simp [spanShift, dotB_nil_right]
    | cons m ms =>
      cases m <;> simp [spanShift, dotB, ih]

theorem mem_allMasks_length {k : Nat} {m : List Bool} (h : m ∈ allMasks k) : m.length = k := by
  induction k generalizing m with
  | zero => simp [allMasks] at h; subst h; rfl
  | succ k ih =>
    simp only [allMasks, List.mem_append, List.mem_map] at h
    rcases h with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩ <;> simp [ih hm']

theorem length_mem_allMasks (m : List Bool) : m ∈ allMasks m.length := by
  induction m with
  | nil => simp [allMasks]
  | cons x xs ih =>
    cases x <;> simp [allMasks, ih]

theorem signZ_xor (a b : Bool) : signZ (xor a b) = signZ a * signZ b := by
  cases a <;> cases b <;> rfl

theorem signZ_pm (b : Bool) : signZ b = 1 ∨ signZ b = -1 := by
  cases b <;> simp [signZ]

theorem chiZ_pm (w m : List Bool) : chiZ w m = 1 ∨ chiZ w m = -1 := signZ_pm _

theorem sum_map_add_int {α : Type} (L : List α) (f g : α → Int) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_left_int {α : Type} (L : List α) (c : Int) (f : α → Int) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_map_zero_int {α : Type} (L : List α) : (L.map (fun _ => (0 : Int))).sum = 0 := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

theorem sum_chiZ_allMasks (u : List Bool) (k : Nat) (hu : u.length = k) :
    ((allMasks k).map (chiZ u)).sum = if u.any id then 0 else 2 ^ k := by
  induction k generalizing u with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp hu
    subst this
    simp [allMasks, chiZ, dotB, signZ]
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons x us =>
      have hus : us.length = k := by simpa using hu
      have ih' := ih us hus
      have e0 : ((allMasks k).map (fun m => false :: m)).map (chiZ (x :: us))
          = (allMasks k).map (chiZ us) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro m _
        simp [Function.comp, chiZ, dotB]
      have e1 : ((allMasks k).map (fun m => true :: m)).map (chiZ (x :: us))
          = (allMasks k).map (fun m => signZ x * chiZ us m) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro m _
        simp [Function.comp, chiZ, dotB, signZ_xor]
      simp only [allMasks, List.map_append, List.sum_append, e0, e1, sum_map_mul_left_int, ih']
      cases x
      · have e : (false :: us).any id = us.any id := by simp
        rw [e]
        by_cases h : us.any id = true
        · simp [h, signZ]
        · simp [h, signZ, Int.pow_succ]
          omega
      · have e : (true :: us).any id = true := by simp
        rw [e]
        by_cases h : us.any id = true
        · simp [h, signZ]
        · simp [h, signZ]
          omega

theorem pm_mul4_int (sx sy sp sq : Int) (hx : sx = 1 ∨ sx = -1) (hy : sy = 1 ∨ sy = -1) :
    sx * sp * (sy * sq) = sx * sy * (sp * sq) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Int.neg_mul, Int.mul_neg]

theorem chiZ_mul (w v m : List Bool) (hw : w.length = v.length) :
    chiZ w m * chiZ v m = chiZ (List.zipWith xor w v) m := by
  induction w generalizing v m with
  | nil =>
    have : v = [] := List.length_eq_zero_iff.mp (by simpa using hw.symm)
    subst this
    simp [chiZ, dotB, signZ]
  | cons x ws ih =>
    cases v with
    | nil => simp at hw
    | cons y vs =>
      have hl : ws.length = vs.length := by simpa using hw
      cases m with
      | nil => simp [chiZ, dotB, dotB_nil_right, signZ]
      | cons z ms =>
        have ih' := ih vs ms hl
        simp only [chiZ] at ih' ⊢
        cases z
        · simpa [dotB] using ih'
        · simp only [List.zipWith_cons_cons, dotB, ite_true, signZ_xor]
          rw [← ih']
          exact pm_mul4_int _ _ _ _ (signZ_pm x) (signZ_pm y)

theorem bitZ_signZ_mul (a : Int) (b x : Bool) :
    a * (signZ b * signZ x) = a - 2 * (a * bitZ (xor b x)) := by
  cases b <;> cases x <;> simp [signZ, bitZ] <;> omega

/-- Pointwise expansion of the weighted sum in characters. -/
theorem sum_sign_expand (idx : List Nat) (col : Nat → List Bool) (a : Nat → Int)
    (b : Nat → Bool) (m : List Bool) :
    (idx.map (fun i => a i * signZ (b i) * chiZ (col i) m)).sum
      = (idx.map a).sum - 2 * (idx.map (fun i => a i * bitZ (xor (b i) (dotB (col i) m)))).sum := by
  induction idx with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have := bitZ_signZ_mul (a i) (b i) (dotB (col i) m)
    simp only [chiZ]
    rw [Int.mul_assoc]
    omega

theorem two_pow_mod3 (k : Nat) : (2 : Int) ^ k % 3 = 1 ∨ (2 : Int) ^ k % 3 = 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; omega
