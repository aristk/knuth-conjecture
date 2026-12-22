import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Charts.V11over4Characters

theorem nodup_length_le_gen145 {α : Type} [DecidableEq α] : ∀ (L M : List α), L.Nodup →
    (∀ a ∈ L, a ∈ M) → L.length ≤ M.length := by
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

theorem perm_of_nodup_subset145 {α : Type} [DecidableEq α] : ∀ (L M : List α), L.Nodup →
    (∀ a ∈ L, a ∈ M) → M.length ≤ L.length → L.Perm M := by
  intro L
  induction L with
  | nil =>
    intro M _ _ hlen
    have : M = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this
    exact List.Perm.refl _
  | cons a L ih =>
    intro M hnd hsub hlen
    have haM : a ∈ M := hsub a List.mem_cons_self
    have hrest : ∀ b ∈ L, b ∈ M.erase a := by
      intro b hb
      have hba : b ≠ a := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hsub b (List.mem_cons_of_mem _ hb))
    have hlen' : (M.erase a).length ≤ L.length := by
      rw [List.length_erase_of_mem haM]
      simp only [List.length_cons] at hlen
      omega
    have h1 := ih (M.erase a) (List.nodup_cons.mp hnd).2 hrest hlen'
    exact (List.Perm.cons a h1).trans (List.perm_cons_erase haM).symm

theorem nodup_map_on_gen145 {α β : Type} (f : α → β) : ∀ L : List α, L.Nodup →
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

theorem int_sum_perm145 : ∀ {l₁ l₂ : List Int}, l₁.Perm l₂ → l₁.sum = l₂.sum := by
  intro l₁ l₂ h
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sum_map_perm_int145 {α : Type} (f : α → Int) {L M : List α} (h : L.Perm M) :
    (L.map f).sum = (M.map f).sum :=
  int_sum_perm145 (h.map f)

theorem mem_allMasks_iff145 {k : Nat} {m : List Bool} : m ∈ allMasks k ↔ m.length = k :=
  ⟨mem_allMasks_length, fun h => h ▸ length_mem_allMasks m⟩

theorem length_allMasks145 : ∀ k, (allMasks k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [allMasks, List.length_append, List.length_map, length_allMasks145 k, Nat.pow_succ]
    omega

theorem nodup_allMasks145 : ∀ k, (allMasks k).Nodup
  | 0 => by simp [allMasks]
  | k + 1 => by
    have ih := nodup_allMasks145 k
    simp only [allMasks]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_on_gen145 _ _ ih (fun a _ b _ h => by simpa using h)
    · exact nodup_map_on_gen145 _ _ ih (fun a _ b _ h => by simpa using h)
    · intro a ha b hb
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
      simp

/-- The zero vector of `F_2^n`. -/
def zerosM145 (n : Nat) : List Bool := List.replicate n false

/-- The sum of two vectors of `F_2^n`. -/
def xorM145 (a b : List Bool) : List Bool := List.zipWith xor a b

theorem length_zerosM145 (n : Nat) : (zerosM145 n).length = n := by simp [zerosM145]

theorem zerosM_succ145 (n : Nat) : zerosM145 (n + 1) = false :: zerosM145 n := rfl

theorem xorM_cons145 (x y : Bool) (xs ys : List Bool) :
    xorM145 (x :: xs) (y :: ys) = xor x y :: xorM145 xs ys := rfl

theorem length_xorM145 {a b : List Bool} (h : a.length = b.length) :
    (xorM145 a b).length = a.length := by
  unfold xorM145
  rw [List.length_zipWith]
  omega

theorem xorM_comm145 : ∀ (a b : List Bool), xorM145 a b = xorM145 b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    rw [xorM_cons145, xorM_cons145, Bool.xor_comm, xorM_comm145 xs ys]

theorem xorM_assoc145 : ∀ (a b c : List Bool),
    xorM145 (xorM145 a b) c = xorM145 a (xorM145 b c)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    rw [xorM_cons145, xorM_cons145, xorM_cons145, xorM_cons145, Bool.xor_assoc,
      xorM_assoc145 xs ys zs]

theorem xorM_zerosM145 : ∀ (a : List Bool) (n : Nat), a.length = n → xorM145 a (zerosM145 n) = a
  | [], 0, _ => rfl
  | [], n + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | x :: xs, n + 1, h => by
    have h' : xs.length = n := by simpa using h
    rw [zerosM_succ145, xorM_cons145, Bool.xor_false, xorM_zerosM145 xs n h']

theorem xorM_self145 : ∀ (a : List Bool), xorM145 a a = zerosM145 a.length
  | [] => rfl
  | x :: xs => by
    rw [xorM_cons145, Bool.xor_self, List.length_cons, zerosM_succ145, xorM_self145 xs]

theorem eq_of_xorM_zeros145 : ∀ (a b : List Bool), a.length = b.length →
    xorM145 a b = zerosM145 a.length → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, h0 => by
    have h' : xs.length = ys.length := by simpa using h
    rw [xorM_cons145, List.length_cons, zerosM_succ145] at h0
    have h1 := List.cons.inj h0
    have hxy : x = y := by
      cases x <;> cases y <;> simp at h1 ⊢
    rw [hxy, eq_of_xorM_zeros145 xs ys h' h1.2]

theorem xorM_cancel145 : ∀ (b c d : List Bool), b.length = c.length → c.length = d.length →
    xorM145 (xorM145 b c) (xorM145 b d) = xorM145 c d
  | [], [], [], _, _ => rfl
  | [], [], _ :: _, _, h => by simp at h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    have h1' : xs.length = ys.length := by simpa using h1
    have h2' : ys.length = zs.length := by simpa using h2
    rw [xorM_cons145, xorM_cons145, xorM_cons145, xorM_cons145, xorM_cancel145 xs ys zs h1' h2']
    simp [Bool.xor_comm,Bool.xor_left_comm]

theorem dotB_xorM145 : ∀ (a b y : List Bool), a.length = b.length →
    dotB (xorM145 a b) y = xor (dotB a y) (dotB b y) := by
  intro a
  induction a with
  | nil =>
    intro b y h
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst hb
    cases y <;> rfl
  | cons x xs ih =>
    intro b y h
    cases b with
    | nil => simp at h
    | cons x' bs =>
      have h' : xs.length = bs.length := by simpa using h
      cases y with
      | nil => simp [dotB_nil_right]
      | cons v vs =>
        have ih' := ih bs vs h'
        rw [xorM_cons145]
        cases v <;> simp only [dotB,ite_true,Bool.false_eq_true,ite_false,ih'] <;> bool_ring

theorem dotB_comm145 : ∀ (a b : List Bool), a.length = b.length → dotB a b = dotB b a
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    have ih := dotB_comm145 xs ys h'
    cases x <;> cases y <;> simp [dotB, ih]

theorem dotB_zerosM145 : ∀ (n : Nat) (y : List Bool), dotB (zerosM145 n) y = false
  | 0, y => by cases y <;> rfl
  | n + 1, [] => rfl
  | n + 1, v :: vs => by
    rw [zerosM_succ145]
    cases v <;> simp [dotB, dotB_zerosM145 n vs]

theorem dotB_zerosM_right145 : ∀ (a : List Bool) (n : Nat), dotB a (zerosM145 n) = false
  | [], n => by cases n <;> rfl
  | x :: xs, 0 => rfl
  | x :: xs, n + 1 => by
    rw [zerosM_succ145]
    simp [dotB, dotB_zerosM_right145 xs n]

/-- The unit vector `e_j` of `F_2^n`. -/
def unitM145 : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, 0 => true :: zerosM145 n
  | n + 1, j + 1 => false :: unitM145 n j

theorem length_unitM145 : ∀ n j, (unitM145 n j).length = n
  | 0, _ => rfl
  | n + 1, 0 => by simp [unitM145, length_zerosM145]
  | n + 1, j + 1 => by simp [unitM145, length_unitM145 n j]

theorem dotB_unitM145 : ∀ (n j : Nat) (y : List Bool), y.length = n →
    dotB (unitM145 n j) y = y.getD j false
  | 0, j, y, h => by
    have : y = [] := List.eq_nil_of_length_eq_zero h
    subst this
    simp [unitM145, dotB]
  | n + 1, j, [], h => by simp at h
  | n + 1, 0, v :: vs, h => by
    cases v <;> simp [unitM145, dotB, dotB_zerosM145]
  | n + 1, j + 1, v :: vs, h => by
    have h' : vs.length = n := by simpa using h
    cases v <;> simp [unitM145, dotB, dotB_unitM145 n j vs h']

/-- The combination of the rows `B` (vectors of `F_2^n`) with the coefficients `x`. -/
def comb145 (n : Nat) : List (List Bool) → List Bool → List Bool
  | [], _ => zerosM145 n
  | _ :: _, [] => zerosM145 n
  | b :: bs, x :: xs => if x then xorM145 b (comb145 n bs xs) else comb145 n bs xs

theorem comb_cons_false145 (n : Nat) (b : List Bool) (bs : List (List Bool)) (xs : List Bool) :
    comb145 n (b :: bs) (false :: xs) = comb145 n bs xs := rfl

theorem comb_cons_true145 (n : Nat) (b : List Bool) (bs : List (List Bool)) (xs : List Bool) :
    comb145 n (b :: bs) (true :: xs) = xorM145 b (comb145 n bs xs) := rfl

theorem length_comb145 (n : Nat) : ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) →
    ∀ x, (comb145 n B x).length = n := by
  intro B
  induction B with
  | nil => intro _ x; exact length_zerosM145 n
  | cons b bs ih =>
    intro hB x
    have hb : b.length = n := hB b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    cases x with
    | nil => exact length_zerosM145 n
    | cons p xs =>
      cases p
      · exact ih hbs xs
      · show (xorM145 b (comb145 n bs xs)).length = n
        rw [length_xorM145 (by rw [hb, ih hbs xs])]
        exact hb

theorem comb_xorM145 (n : Nat) : ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) →
    ∀ x x' : List Bool, x.length = B.length → x'.length = B.length →
    comb145 n B (xorM145 x x') = xorM145 (comb145 n B x) (comb145 n B x') := by
  intro B
  induction B with
  | nil =>
    intro _ x x' hx hx'
    have e := xorM_self145 (zerosM145 n)
    rw [length_zerosM145] at e
    exact e.symm
  | cons b bs ih =>
    intro hB x x' hx hx'
    have hb : b.length = n := hB b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    cases x with
    | nil => simp at hx
    | cons p xs =>
      cases x' with
      | nil => simp at hx'
      | cons q xs' =>
        have hxs : xs.length = bs.length := by simpa using hx
        have hxs' : xs'.length = bs.length := by simpa using hx'
        have ih' := ih hbs xs xs' hxs hxs'
        have hC : (comb145 n bs xs).length = n := length_comb145 n bs hbs xs
        have hC' : (comb145 n bs xs').length = n := length_comb145 n bs hbs xs'
        rw [xorM_cons145]
        cases p <;> cases q
        · simp only [Bool.xor_false, comb_cons_false145]
          exact ih'
        · simp only [Bool.false_xor, comb_cons_false145, comb_cons_true145]
          rw [ih', ← xorM_assoc145 (comb145 n bs xs) b, xorM_comm145 (comb145 n bs xs) b,
            xorM_assoc145]
        · simp only [Bool.xor_false, comb_cons_false145, comb_cons_true145]
          rw [ih', xorM_assoc145]
        · simp only [Bool.xor_self, comb_cons_true145, comb_cons_false145]
          rw [ih', xorM_cancel145 b _ _ (by rw [hb, hC]) (by rw [hC, hC'])]

theorem comb_zerosM145 (n : Nat) : ∀ (B : List (List Bool)),
    comb145 n B (zerosM145 B.length) = zerosM145 n
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, zerosM_succ145, comb_cons_false145]
    exact comb_zerosM145 n bs

/-- The inner product with a combination is the inner product of the coefficients with the
    inner products of the rows. -/
theorem dotB_comb145 (n : Nat) : ∀ (B : List (List Bool)), (∀ b ∈ B, b.length = n) →
    ∀ (x y : List Bool), x.length = B.length → y.length = n →
    dotB (comb145 n B x) y = dotB x (B.map (fun b => dotB b y)) := by
  intro B
  induction B with
  | nil =>
    intro _ x y hx _
    have : x = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
    subst this
    simp [comb145, dotB_zerosM145, dotB]
  | cons b bs ih =>
    intro hB x y hx hy
    have hb : b.length = n := hB b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.length = n := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    cases x with
    | nil => simp at hx
    | cons p xs =>
      have hxs : xs.length = bs.length := by simpa using hx
      have ih' := ih hbs xs y hxs hy
      have hC : (comb145 n bs xs).length = n := length_comb145 n bs hbs xs
      rw [List.map_cons]
      cases p
      · rw [comb_cons_false145, ih']
        cases hd : dotB b y <;> simp [dotB]
      · rw [comb_cons_true145, dotB_xorM145 b _ y (by rw [hb, hC]), ih']
        cases hd : dotB b y <;> simp [dotB]

theorem comb_append145 (n : Nat) : ∀ (B1 B2 : List (List Bool)),
    (∀ b ∈ B2, b.length = n) → ∀ (x1 x2 : List Bool), x1.length = B1.length →
    comb145 n (B1 ++ B2) (x1 ++ x2) = xorM145 (comb145 n B1 x1) (comb145 n B2 x2) := by
  intro B1
  induction B1 with
  | nil =>
    intro B2 hB2 x1 x2 hx
    have : x1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hx)
    subst this
    show comb145 n B2 x2 = xorM145 (zerosM145 n) (comb145 n B2 x2)
    rw [xorM_comm145, xorM_zerosM145 _ n (length_comb145 n B2 hB2 x2)]
  | cons b bs ih =>
    intro B2 hB2 x1 x2 hx
    cases x1 with
    | nil => simp at hx
    | cons p xs =>
      have hxs : xs.length = bs.length := by simpa using hx
      have ih' := ih B2 hB2 xs x2 hxs
      show comb145 n (b :: (bs ++ B2)) (p :: (xs ++ x2)) = _
      cases p
      · rw [comb_cons_false145, ih', comb_cons_false145]
      · rw [comb_cons_true145, ih', comb_cons_true145, xorM_assoc145]

theorem comb_zeros_prefix145 (n : Nat) (E B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (x : List Bool) :
    comb145 n (E ++ B) (zerosM145 E.length ++ x) = comb145 n B x := by
  rw [comb_append145 n E B hB _ _ (length_zerosM145 _), comb_zerosM145, xorM_comm145,
    xorM_zerosM145 _ n (length_comb145 n B hB x)]

/-- The rows `B` are independent: only the zero combination vanishes. -/
def Indep145 (n : Nat) (B : List (List Bool)) : Prop :=
  ∀ x ∈ allMasks B.length, comb145 n B x = zerosM145 n → x = zerosM145 B.length

theorem indep_nil145 (n : Nat) : Indep145 n [] := by
  intro x hx _
  have : x = [] := List.eq_nil_of_length_eq_zero (mem_allMasks_iff145.mp hx)
  subst this
  rfl

theorem comb_inj145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) {x x' : List Bool} (hx : x ∈ allMasks B.length)
    (hx' : x' ∈ allMasks B.length) (h : comb145 n B x = comb145 n B x') : x = x' := by
  have hl : x.length = B.length := mem_allMasks_iff145.mp hx
  have hl' : x'.length = B.length := mem_allMasks_iff145.mp hx'
  have h1 : xorM145 x x' ∈ allMasks B.length :=
    mem_allMasks_iff145.mpr (by rw [length_xorM145 (by rw [hl, hl']), hl])
  have h2 : comb145 n B (xorM145 x x') = zerosM145 n := by
    rw [comb_xorM145 n B hB x x' hl hl', h, xorM_self145, length_comb145 n B hB]
  have h3 := hI _ h1 h2
  exact eq_of_xorM_zeros145 x x' (by rw [hl, hl']) (by rw [h3, hl])

theorem indep_cons145 (n : Nat) (B : List (List Bool)) (w : List Bool)
    (hB : ∀ b ∈ B, b.length = n) (hw : w.length = n) (hI : Indep145 n B)
    (hnot : ¬ ∃ x ∈ allMasks B.length, comb145 n B x = w) : Indep145 n (w :: B) := by
  intro x hx h
  have hl : x.length = B.length + 1 := mem_allMasks_iff145.mp hx
  cases x with
  | nil => simp at hl
  | cons p xs =>
    have hxs : xs.length = B.length := by simpa using hl
    cases p
    · rw [comb_cons_false145] at h
      have := hI xs (mem_allMasks_iff145.mpr hxs) h
      rw [this, List.length_cons, zerosM_succ145]
    · exfalso
      rw [comb_cons_true145] at h
      have hC := length_comb145 n B hB xs
      have := eq_of_xorM_zeros145 w (comb145 n B xs) (by rw [hw, hC]) (by rw [h, hw])
      exact hnot ⟨xs, mem_allMasks_iff145.mpr hxs, this.symm⟩

/-- Whether `w` is a combination of the rows `B`. -/
def inSpan145 (n : Nat) (B : List (List Bool)) (w : List Bool) : Bool :=
  (allMasks B.length).any (fun x => comb145 n B x == w)

theorem inSpan_iff145 (n : Nat) (B : List (List Bool)) (w : List Bool) :
    inSpan145 n B w = true ↔ ∃ x ∈ allMasks B.length, comb145 n B x = w := by
  unfold inSpan145
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, beq_iff_eq.mp h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, beq_iff_eq.mpr h⟩

/-- Keep a vector exactly when it is not yet a combination of the kept ones. -/
def greedy145 (n : Nat) : List (List Bool) → List (List Bool) → List (List Bool)
  | acc, [] => acc
  | acc, w :: ws =>
    if inSpan145 n acc w then greedy145 n acc ws else greedy145 n (w :: acc) ws

theorem greedy_cons_pos145 (n : Nat) (acc : List (List Bool)) (w : List Bool)
    (ws : List (List Bool)) (h : inSpan145 n acc w = true) :
    greedy145 n acc (w :: ws) = greedy145 n acc ws := by
  simp only [greedy145]
  rw [ite_eq_left h]

theorem greedy_cons_neg145 (n : Nat) (acc : List (List Bool)) (w : List Bool)
    (ws : List (List Bool)) (h : ¬ inSpan145 n acc w = true) :
    greedy145 n acc (w :: ws) = greedy145 n (w :: acc) ws := by
  simp only [greedy145]
  rw [ite_eq_right h]

theorem greedy_eq145 (n : Nat) : ∀ (L acc : List (List Bool)),
    ∃ E, greedy145 n acc L = E ++ acc ∧ ∀ e ∈ E, e ∈ L := by
  intro L
  induction L with
  | nil => intro acc; exact ⟨[], rfl, fun e he => by simp at he⟩
  | cons w ws ih =>
    intro acc
    by_cases h : inSpan145 n acc w = true
    · obtain ⟨E, hE, hs⟩ := ih acc
      refine ⟨E, ?_, fun e he => List.mem_cons_of_mem _ (hs e he)⟩
      rw [greedy_cons_pos145 n acc w ws h]
      exact hE
    · obtain ⟨E, hE, hs⟩ := ih (w :: acc)
      refine ⟨E ++ [w], ?_, fun e he => ?_⟩
      · rw [greedy_cons_neg145 n acc w ws h, hE]
        simp
      · rcases List.mem_append.mp he with he | he
        · exact List.mem_cons_of_mem _ (hs e he)
        · rw [List.mem_singleton.mp he]
          exact List.mem_cons_self

theorem span_prefix145 (n : Nat) (E B : List (List Bool)) (w : List Bool)
    (hB : ∀ b ∈ B, b.length = n) (hs : ∃ x ∈ allMasks B.length, comb145 n B x = w) :
    ∃ x ∈ allMasks (E ++ B).length, comb145 n (E ++ B) x = w := by
  obtain ⟨x, hx, h⟩ := hs
  refine ⟨zerosM145 E.length ++ x, ?_, ?_⟩
  · rw [mem_allMasks_iff145, List.length_append, length_zerosM145, List.length_append,
      mem_allMasks_iff145.mp hx]
  · rw [comb_zeros_prefix145 n E B hB x, h]

theorem greedy_span145 (n : Nat) : ∀ (L acc : List (List Bool)), (∀ b ∈ acc, b.length = n) →
    (∀ w ∈ L, w.length = n) →
    ∀ w ∈ L, ∃ x ∈ allMasks (greedy145 n acc L).length, comb145 n (greedy145 n acc L) x = w := by
  intro L
  induction L with
  | nil => intro acc _ _ w hw; simp at hw
  | cons v vs ih =>
    intro acc hacc hL w hw
    have hv : v.length = n := hL v List.mem_cons_self
    have hvs : ∀ u ∈ vs, u.length = n := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    by_cases h : inSpan145 n acc v = true
    · obtain ⟨E, hE, _⟩ := greedy_eq145 n vs acc
      have hg : greedy145 n acc (v :: vs) = greedy145 n acc vs :=
        greedy_cons_pos145 n acc v vs h
      rw [hg]
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [hE]
        exact span_prefix145 n E acc w hacc ((inSpan_iff145 n acc w).mp h)
      · exact ih acc hacc hvs w hw
    · obtain ⟨E, hE, _⟩ := greedy_eq145 n vs (v :: acc)
      have hg : greedy145 n acc (v :: vs) = greedy145 n (v :: acc) vs :=
        greedy_cons_neg145 n acc v vs h
      rw [hg]
      have hacc' : ∀ b ∈ v :: acc, b.length = n := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hv
        · exact hacc b hb
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [hE]
        refine span_prefix145 n E (w :: acc) w hacc' ⟨true :: zerosM145 acc.length, ?_, ?_⟩
        · rw [mem_allMasks_iff145]
          simp [length_zerosM145]
        · rw [comb_cons_true145, comb_zerosM145, xorM_zerosM145 _ n hv]
      · exact ih (v :: acc) hacc' hvs w hw

theorem greedy_indep145 (n : Nat) : ∀ (L acc : List (List Bool)), (∀ b ∈ acc, b.length = n) →
    (∀ w ∈ L, w.length = n) → Indep145 n acc → Indep145 n (greedy145 n acc L) := by
  intro L
  induction L with
  | nil => intro acc _ _ hI; exact hI
  | cons v vs ih =>
    intro acc hacc hL hI
    have hv : v.length = n := hL v List.mem_cons_self
    have hvs : ∀ u ∈ vs, u.length = n := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    by_cases h : inSpan145 n acc v = true
    · rw [greedy_cons_pos145 n acc v vs h]
      exact ih acc hacc hvs hI
    · rw [greedy_cons_neg145 n acc v vs h]
      have hacc' : ∀ b ∈ v :: acc, b.length = n := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hv
        · exact hacc b hb
      exact ih (v :: acc) hacc' hvs
        (indep_cons145 n acc v hacc hv hI (fun hs => h ((inSpan_iff145 n acc v).mpr hs)))

theorem length_le_of_indep145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) : B.length ≤ n := by
  have hnd : ((allMasks B.length).map (comb145 n B)).Nodup :=
    nodup_map_on_gen145 _ _ (nodup_allMasks145 _)
      (fun a ha b hb h => comb_inj145 n B hB hI ha hb h)
  have hsub : ∀ a ∈ (allMasks B.length).map (comb145 n B), a ∈ allMasks n := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact mem_allMasks_iff145.mpr (length_comb145 n B hB x)
  have h := nodup_length_le_gen145 _ _ hnd hsub
  rw [List.length_map, length_allMasks145, length_allMasks145] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h

/-- Only the zero vector is orthogonal to all the rows `B`. -/
def Ann0_145 (n : Nat) (B : List (List Bool)) : Prop :=
  ∀ y ∈ allMasks n, (∀ b ∈ B, dotB b y = false) → y = zerosM145 n

theorem dotB_xorM_right145 (a y y' : List Bool) (h : y.length = y'.length)
    (ha : a.length = y.length) :
    dotB a (xorM145 y y') = xor (dotB a y) (dotB a y') := by
  have hl : a.length = (xorM145 y y').length := by rw [length_xorM145 h, ha]
  rw [dotB_comm145 a _ hl, dotB_xorM145 y y' a h, dotB_comm145 y a ha.symm,
    dotB_comm145 y' a (by rw [← h, ha])]

theorem phi_inj145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hA : Ann0_145 n B) {y y' : List Bool} (hy : y ∈ allMasks n) (hy' : y' ∈ allMasks n)
    (h : B.map (fun b => dotB b y) = B.map (fun b => dotB b y')) : y = y' := by
  have hl : y.length = n := mem_allMasks_iff145.mp hy
  have hl' : y'.length = n := mem_allMasks_iff145.mp hy'
  have hm : xorM145 y y' ∈ allMasks n :=
    mem_allMasks_iff145.mpr (by rw [length_xorM145 (by rw [hl, hl']), hl])
  have h1 := List.map_eq_map_iff.mp h
  have h2 : xorM145 y y' = zerosM145 n := by
    refine hA _ hm (fun b hb => ?_)
    rw [dotB_xorM_right145 b y y' (by rw [hl, hl']) (by rw [hB b hb, hl]), h1 b hb,
      Bool.xor_self]
  exact eq_of_xorM_zeros145 y y' (by rw [hl, hl']) (by rw [h2, hl])

theorem length_ge_of_ann0_145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hA : Ann0_145 n B) : n ≤ B.length := by
  have hnd : ((allMasks n).map (fun y => B.map (fun b => dotB b y))).Nodup :=
    nodup_map_on_gen145 _ _ (nodup_allMasks145 _)
      (fun a ha b hb h => phi_inj145 n B hB hA ha hb h)
  have hsub : ∀ a ∈ (allMasks n).map (fun y => B.map (fun b => dotB b y)),
      a ∈ allMasks B.length := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact mem_allMasks_iff145.mpr (by simp)
  have h := nodup_length_le_gen145 _ _ hnd hsub
  rw [List.length_map, length_allMasks145, length_allMasks145] at h
  exact (Nat.pow_le_pow_iff_right (by decide)).mp h

theorem comb_perm145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) :
    ((allMasks n).map (comb145 n B)).Perm (allMasks n) := by
  have hI' : ∀ a ∈ allMasks n, ∀ b ∈ allMasks n, comb145 n B a = comb145 n B b → a = b := by
    intro a ha b hb h
    rw [← hlen] at ha hb
    exact comb_inj145 n B hB hI ha hb h
  refine perm_of_nodup_subset145 _ _ (nodup_map_on_gen145 _ _ (nodup_allMasks145 _) hI')
    (fun a ha => ?_) (by simp)
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact mem_allMasks_iff145.mpr (length_comb145 n B hB x)

theorem phi_perm145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hA : Ann0_145 n B) (hlen : B.length = n) :
    ((allMasks n).map (fun y => B.map (fun b => dotB b y))).Perm (allMasks n) := by
  refine perm_of_nodup_subset145 _ _ (nodup_map_on_gen145 _ _ (nodup_allMasks145 _)
    (fun a ha b hb h => phi_inj145 n B hB hA ha hb h)) (fun a ha => ?_) (by simp)
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
  exact mem_allMasks_iff145.mpr (by simp [hlen])

/-- The standard basis of `F_2^n`. -/
def unitsM145 (n : Nat) : List (List Bool) := (List.range n).map (unitM145 n)

theorem map_dotB_zero145 {B : List (List Bool)} {y : List Bool}
    (h : ∀ b ∈ B, dotB b y = false) : B.map (fun b => dotB b y) = zerosM145 B.length := by
  induction B with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, h b List.mem_cons_self,
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), List.length_cons, zerosM_succ145]

theorem ann0_of_units145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hspan : ∀ j, j < n → ∃ x ∈ allMasks B.length, comb145 n B x = unitM145 n j) :
    Ann0_145 n B := by
  intro y hy hann
  have hyl : y.length = n := mem_allMasks_iff145.mp hy
  have hall : ∀ j, j < n → y.getD j false = false := by
    intro j hj
    obtain ⟨x, hx, hxe⟩ := hspan j hj
    have hxl : x.length = B.length := mem_allMasks_iff145.mp hx
    have e1 := dotB_unitM145 n j y hyl
    rw [← hxe, dotB_comb145 n B hB x y hxl hyl, map_dotB_zero145 hann,
      dotB_zerosM_right145] at e1
    exact e1.symm
  apply List.ext_getElem (by rw [hyl, length_zerosM145])
  intro j h1 h2
  have h3 := hall j (by omega)
  have h4 : y.getD j false = y[j] := by simp [List.getD_eq_getElem?_getD, h1]
  rw [h4] at h3
  rw [h3]
  simp [zerosM145]

theorem exists_basis145 (n : Nat) (V : List (List Bool)) (hV : ∀ v ∈ V, v.length = n) :
    ∃ C : List (List Bool),
      (∀ b ∈ C ++ greedy145 n [] V, b.length = n) ∧
      (C ++ greedy145 n [] V).length = n ∧
      Indep145 n (C ++ greedy145 n [] V) ∧
      Ann0_145 n (C ++ greedy145 n [] V) ∧
      Indep145 n (greedy145 n [] V) ∧
      (∀ b ∈ greedy145 n [] V, b.length = n) ∧
      (∀ v ∈ V, ∃ x ∈ allMasks (greedy145 n [] V).length,
        comb145 n (greedy145 n [] V) x = v) := by
  have hU : ∀ u ∈ unitsM145 n, u.length = n := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact length_unitM145 n j
  obtain ⟨E0, hE0, hE0s⟩ := greedy_eq145 n V []
  have hrowsV : ∀ b ∈ greedy145 n [] V, b.length = n := by
    intro b hb
    rw [hE0, List.append_nil] at hb
    exact hV b (hE0s b hb)
  have hIV : Indep145 n (greedy145 n [] V) :=
    greedy_indep145 n V [] (by simp) hV (indep_nil145 n)
  obtain ⟨C, hC, hCs⟩ := greedy_eq145 n (unitsM145 n) (greedy145 n [] V)
  have hrows : ∀ b ∈ C ++ greedy145 n [] V, b.length = n := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hU b (hCs b hb)
    · exact hrowsV b hb
  have hI : Indep145 n (C ++ greedy145 n [] V) := by
    rw [← hC]
    exact greedy_indep145 n _ _ hrowsV hU hIV
  have hann : Ann0_145 n (C ++ greedy145 n [] V) := by
    refine ann0_of_units145 n _ hrows (fun j hj => ?_)
    have hmem : unitM145 n j ∈ unitsM145 n :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have := greedy_span145 n (unitsM145 n) (greedy145 n [] V) hrowsV hU _ hmem
    rw [hC] at this
    exact this
  refine ⟨C, hrows, ?_, hI, hann, hIV, hrowsV, ?_⟩
  · exact Nat.le_antisymm (length_le_of_indep145 n _ hrows hI)
      (length_ge_of_ann0_145 n _ hrows hann)
  · intro v hv
    exact greedy_span145 n V [] (by simp) hV v hv
