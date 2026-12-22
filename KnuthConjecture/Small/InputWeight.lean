import KnuthConjecture.Foundations.ModInSkn

set_option autoImplicit false

/-! # Weights of restrictions on independent bits

Changing one coordinate changes the weight by the difference of the
two bits. Reordering the coordinates preserves the weight. -/

theorem upd_self (x : Nat → Bool) (i : Nat) : upd x i (x i) = x := by
  funext k; unfold upd; by_cases h : k = i
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

/-- Replacing one coordinate changes the weight by the difference of the two bits. -/
theorem popcountBelow_upd_lt : ∀ (n i : Nat), i < n → ∀ (v : Bool) (x : Nat → Bool),
    popcountBelow n (upd x i v) + (if x i then 1 else 0)
      = popcountBelow n x + (if v then 1 else 0)
  | 0, _, hi, _, _ => absurd hi (by omega)
  | Nat.succ m, i, hi, v, x => by
      rw [popcountBelow_succ, popcountBelow_succ]
      by_cases him : i = m
      · subst i
        rw [popcountBelow_upd_ge m m (by omega) v x]
        have hv : (upd x m v) m = v := by unfold upd; rw [ite_eq_left rfl]
        rw [hv]
        omega
      · have hne : ¬ (m = i) := fun h => him h.symm
        have hm : (upd x i v) m = x m := by unfold upd; rw [ite_eq_right hne]
        have ih := popcountBelow_upd_lt m i (by omega) v x
        rw [hm]
        omega

/-- Exchanging two values preserves the weight. -/
theorem popcountBelow_upd_swap (N a b : Nat) (ha : a < N) (hb : b < N)
    (hab : a ≠ b) (u v : Bool) (x : Nat → Bool) :
    popcountBelow N (upd (upd x a u) b v) = popcountBelow N (upd (upd x a v) b u) := by
  have hba : ¬ (b = a) := fun h => hab h.symm
  have hxb : ∀ w : Bool, (upd x a w) b = x b := by
    intro w; unfold upd; rw [ite_eq_right hba]
  have h1 := popcountBelow_upd_lt N b hb v (upd x a u)
  have h2 := popcountBelow_upd_lt N a ha u x
  have h3 := popcountBelow_upd_lt N b hb u (upd x a v)
  have h4 := popcountBelow_upd_lt N a ha v x
  rw [hxb u] at h1
  rw [hxb v] at h3
  omega

namespace KnuthMenuLemmas

theorem popcountBelow_false (m : Nat) : popcountBelow m (fun _ => false) = 0 := by
  simp [popcountBelow]

/-- Flipping any coordinate below `m` changes `MOD 3 r m` at a suitable point. -/
theorem MOD3_essential (r m j : Nat) (hm : 2 ≤ m) (hj : j < m) :
    ∃ x y : Nat → Bool, (∀ k, k ≠ j → x k = y k) ∧ MOD 3 r m x ≠ MOD 3 r m y := by
  let k : Nat := if j = 0 then 1 else 0
  have hk : k < m := by simp only [k]; split <;> omega
  have hkj : k ≠ j := by simp only [k]; split <;> omega
  let z : Nat → Bool := if r % 3 = 2 then upd (fun _ => false) k true else fun _ => false
  have hzj : z j = false := by
    simp only [z]; split <;> simp [upd, Ne.symm hkj]
  have hPz : popcountBelow m z = if r % 3 = 2 then 1 else 0 := by
    simp only [z]
    split
    · have h := popcountBelow_upd_lt m k hk true (fun _ => false)
      simp only [popcountBelow_false] at h
      simpa using h
    · exact popcountBelow_false m
  refine ⟨upd z j false, upd z j true, fun t ht => by simp [upd, ht], ?_⟩
  have hx : popcountBelow m (upd z j false) = popcountBelow m z := by
    have h := popcountBelow_upd_lt m j hj false z
    simpa [hzj] using h
  have hy : popcountBelow m (upd z j true) = popcountBelow m z + 1 := by
    have h := popcountBelow_upd_lt m j hj true z
    simpa [hzj] using h
  unfold MOD
  rw [hx, hy, hPz]
  intro h
  have h' := decide_eq_decide.mp h
  split at h' <;> omega

theorem MOD3_not_const (r m : Nat) (hm : 2 ≤ m) : ∀ b : Bool, ∃ x, MOD 3 r m x ≠ b := by
  intro b
  obtain ⟨x, y, _, hxy⟩ := MOD3_essential r m 0 hm (by omega)
  by_cases hx : MOD 3 r m x = b
  · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
  · exact ⟨x, hx⟩

theorem MOD3_not_proj (r m : Nat) (hm : 2 ≤ m) :
    ∀ (i : Nat) (s : Bool), ∃ x, MOD 3 r m x ≠ xor (x i) s := by
  intro i s
  obtain ⟨j, hj, hij⟩ : ∃ j, j < m ∧ i ≠ j := by
    by_cases hi : i = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
  obtain ⟨x, y, hagree, hxy⟩ := MOD3_essential r m j hm hj
  by_cases hx : MOD 3 r m x = xor (x i) s
  · refine ⟨y, fun hy => hxy ?_⟩
    rw [hx, hy, hagree i hij]
  · exact ⟨x, hx⟩

end KnuthMenuLemmas

namespace KnuthBits

def digit (b : Bool) : Nat := if b then 1 else 0

theorem digit_le (b : Bool) : digit b ≤ 1 := by cases b <;> decide

theorem digit_flip (b : Bool) : digit (!b) + digit b = 1 := by cases b <;> rfl

theorem digit_xor (a b : Bool) : digit (xor a b) = (digit a + digit b) % 2 := by
  have := digit_le a
  cases b
  · rw [Bool.xor_false, show digit false = 0 from rfl]
    omega
  · rw [Bool.xor_true, show digit true = 1 from rfl]
    have := digit_flip a
    omega

variable {i j k l : Nat}

theorem perm_four (hi : i < 4) (hj : j < 4) (hk : k < 4) (hl : l < 4)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    (List.range 4).Perm [i,j,k,l] := by
  apply (List.perm_ext_iff_of_nodup List.nodup_range (by simp [ij,ik,il,jk,jl,kl])).mpr
  intro n
  simp
  omega

theorem sum_four (f : Nat → Nat) (p : (List.range 4).Perm [i,j,k,l]) :
    f 0 + f 1 + f 2 + f 3 = f i + f j + f k + f l := by
  have e := p.foldr_eq' (f := fun a b => f a + b) (fun _ _ _ _ _ => Nat.add_left_comm ..) 0
  simp only [show List.range 4 = [0,1,2,3] from rfl, List.foldr_cons, List.foldr_nil] at e
  omega

theorem count_four (x : Nat → Bool) (p : (List.range 4).Perm [i,j,k,l]) :
    popcountBelow 4 x = digit (x i) + digit (x j) + digit (x k) + digit (x l) := by
  unfold popcountBelow
  rw [p.countP_eq]
  simp only [List.countP_cons, List.countP_nil, digit]
  omega

end KnuthBits
