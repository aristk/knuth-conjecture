import KnuthConjecture.Network.SixGrid
import KnuthConjecture.Network.EvenLimit

set_option autoImplicit false

/-! # When the product is positive, only the two constant words are accepted -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α : Type}

def ones (L : List (α → Bool)) (x : α) : Nat := (L.filter (fun h => h x)).length

theorem ones.sum (L : List (α → Bool)) (x : α) :
    (L.map (fun h => signZ (h x))).sum = (L.length : Int) - 2 * ones L x := by
  induction L with
  | nil => simp [ones]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases e : a x <;> simp [ones,e,signZ] <;> omega

theorem ones.parity (L : List (α → Bool)) (x : α) :
    product false L x = decide (ones L x % 2 = 1) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have e : product false (a :: L) x = xor (a x) (product false L x) := by
      simp [product]
    rw [e,ih,Bool.eq_iff_iff]
    cases d : a x <;> simp only [Bool.true_xor,Bool.false_xor,Bool.not_eq_true',
      decide_eq_true_iff,decide_eq_false_iff_not] <;> simp [ones,d] <;> omega

theorem checkSix.weight (p c : Bool) (x : Quint) :
    checkSix p c x = true ↔ (c.toNat + ones (six p) x) % 3 = 0 := by
  rw [checkSix,sumTest,decide_eq_true_iff,ones.sum,show (six p).length = 6 from rfl]
  cases c <;> simp <;> omega

theorem checkSix.parity (p : Bool) (x : Quint) :
    ones (six p) x % 2 = p.toNat := by
  have v : product false (six p) x = p := by
    simp [product,extra,six]
  rw [ones.parity] at v
  cases p <;> simp at v ⊢ <;> omega

theorem pure_all (b) (l) (m : l ∈ six false) : l (pure b) = b := by
  simp only [six,quint,pull,quad,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · cases b <;> rfl
  all_goals rfl

theorem pure_ext (b : Bool) (x : Quint) (h : ∀ l ∈ quint, l x = b) : x = pure b :=
  Prod.ext (h Q (by simp [quint])) (Prod.ext (h (W ∘ Prod.snd) (by simp [quint,pull,quad]))
    (Prod.ext (h (A ∘ Prod.snd) (by simp [quint,pull,quad]))
      (Prod.ext (h (B ∘ Prod.snd) (by simp [quint,pull,quad]))
        (h (C ∘ Prod.snd) (by simp [quint,pull,quad])))))

theorem pure_only (x : Quint) (h : checkSix false false x = true) :
    x = pure false ∨ x = pure true := by
  rw [checkSix.weight,Bool.toNat_false] at h
  have par := checkSix.parity false x
  have le : ones (six false) x ≤ 6 := List.length_filter_le _ (six false)
  have ex : ones (six false) x = 0 ∨ ones (six false) x = (six false).length := by
    rw [Bool.toNat_false] at par
    change _ = _ ∨ _ = 6
    omega
  unfold ones at ex
  rcases ex with z|a
  · left
    apply pure_ext
    intro l hl
    exact Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp
      (List.length_eq_zero_iff.mp z) l (List.mem_cons_of_mem _ hl))
  exact .inr (pure_ext _ _ (fun l hl =>
    List.length_filter_eq_length_iff.mp a _ (List.mem_cons_of_mem _ hl)))

end KnuthNet.Restriction
