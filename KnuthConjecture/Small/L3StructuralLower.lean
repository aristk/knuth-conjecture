import KnuthConjecture.Small.L4R1Complete
import KnuthConjecture.Small.ThreeGateCount
import KnuthConjecture.Foundations.MOD3AcountBound

set_option autoImplicit false

/-! # Three inputs

Fixing any bit leaves both others essential. All three weights of any
input pair give different conditions on the remaining bit. The same
three-gate argument therefore applies to every residue. -/

namespace L3StructuralLower
open L4GraphReducedMinimal
open ThreeFaces

def bitN (b : Bool) : Nat := if b then 1 else 0

/-- `MOD 3 r 3` as a function of three bits. -/
def m3 (r : Nat) (a b c : Bool) : Bool :=
  decide ((bitN a + bitN b + bitN c) % 3 = r % 3)

theorem popcountBelow_three (x : Nat → Bool) :
    popcountBelow 3 x = bitN (x 0) + bitN (x 1) + bitN (x 2) := by
  simp only [popcountBelow, show List.range 3 = [0, 1, 2] from rfl,
    List.countP_cons, List.countP_nil, bitN]
  omega

/-- The point with coordinates `s, p, q` set to `c, u, v`. -/
def pt (s p : Nat) (c u v : Bool) : Nat → Bool :=
  fun k => if k = s then c else if k = p then u else v

theorem MOD_pt (r s p q : Nat) (hs : s < 3) (hp : p < 3) (hq : q < 3)
    (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q) (c u v : Bool) :
    MOD 3 r 3 (pt s p c u v) = m3 r c u v := by
  have perm : (List.range 3).Perm [s,p,q] := by
    apply (List.perm_ext_iff_of_nodup List.nodup_range (by simp [hsp,hsq,hpq])).mpr
    intro i
    simp
    omega
  unfold MOD m3 popcountBelow
  rw [perm.countP_eq]
  simp only [List.countP_cons,List.countP_nil,pt,ite_true,ite_eq_right hsp.symm,
    ite_eq_right hsq.symm,ite_eq_right hpq.symm,bitN]
  congr 2
  omega

theorem pt_s (s p : Nat) (c u v : Bool) : pt s p c u v s = c := by
  simp [pt]

theorem pt_p (s p : Nat) (hsp : s ≠ p) (c u v : Bool) : pt s p c u v p = u := by
  simp [pt, Ne.symm hsp]

theorem pt_q (s p q : Nat) (hsq : s ≠ q) (hpq : p ≠ q) (c u v : Bool) :
    pt s p c u v q = v := by
  simp [pt, Ne.symm hsq, Ne.symm hpq]

/-- Adding the last bit separates any two distinct residues. -/
theorem distinguish (r a b : Nat) (ne : a % 3 ≠ b % 3) :
    ∃ c : Bool, decide ((bitN c + a) % 3 = r % 3) ≠ decide ((bitN c + b) % 3 = r % 3) := by
  by_cases e : (a % 3 = r % 3 ↔ b % 3 = r % 3)
  · refine ⟨true,fun h => ?_⟩
    have := Bool.eq_iff_iff.mp h
    simp [bitN] at this
    omega
  refine ⟨false,fun h => e ?_⟩
  simpa [bitN] using Bool.eq_iff_iff.mp h

theorem m3_sens_u (r : Nat) (c : Bool) : ∃ v, m3 r c false v ≠ m3 r c true v := by
  obtain ⟨v,hv⟩ := distinguish r (bitN c) (bitN c + 1) (by omega)
  refine ⟨v,?_⟩
  simpa [m3,bitN,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using hv

theorem summarize (r : Nat) (σ T : Binary)
    (h : ∀ c u v, m3 r c u v = σ c (T u v)) : False := by
  have inj (u v a b : Bool) (diff : (bitN u + bitN v) % 3 ≠ (bitN a + bitN b) % 3) :
      T u v ≠ T a b := by
    obtain ⟨c,hc⟩ := distinguish r _ _ diff
    intro eq
    apply hc
    simpa only [m3,Nat.add_assoc] using (h c u v).trans
      ((congrArg (σ c) eq).trans (h c a b).symm)
  have lo := inj false false true false (by decide)
  have hi := inj true true true false (by decide)
  exact inj false false true true (by decide)
    ((Bool.eq_not_of_ne lo).trans (Bool.eq_not_of_ne hi).symm)

theorem clip_mod (r : Nat) : MOD 3 r 3 ∘ clip = MOD 3 r 3 := by
  funext x
  simp [MOD,popcountBelow_three,clip]

theorem sensitive (r : Nat) : Sensitive (MOD 3 r 3) := by
  constructor
  intro i k hi hk ik b
  let j := 3 - i - k
  have hj : j < 3 := by unfold j; omega
  have kj : k ≠ j := by unfold j; omega
  have ij : i ≠ j := by unfold j; omega
  obtain ⟨v,hv⟩ := m3_sens_u r b
  refine ⟨pt k i b false v,pt_s _ _ _ _ _,?_⟩
  have write (t) : updAt (pt k i b false v) i t = pt k i b t v := by
    funext l
    by_cases h : l = i <;> simp [h,updAt,pt,ik]
  rw [diff,write,write,MOD_pt _ _ _ _ hk hi hj ik.symm kj ij,
    MOD_pt _ _ _ _ hk hi hj ik.symm kj ij,Bool.eq_not_of_ne hv.symm,Bool.not_xor_self]

theorem separated (r : Nat) : Separated (MOD 3 r 3) := by
  have h := sensitive r
  refine ⟨h,?_⟩
  rintro ⟨g,t,⟨i,j,hi,hj,U,hu⟩,⟨k,hk,V,hv⟩,T,ht⟩
  by_cases ij : i = j
  · subst j
    exact h.not_two ⟨i,k,hi,hk,fun a b => T (U a a) (V b),by simp [ht,hu,hv]⟩
  by_cases ik : i = k
  · subst k
    exact h.not_two ⟨i,j,hi,hj,fun a b => T (U a b) (V a),by simp [ht,hu,hv]⟩
  by_cases jk : j = k
  · subst k
    exact h.not_two ⟨i,j,hi,hj,fun a b => T (U a b) (V b),by simp [ht,hu,hv]⟩
  apply summarize r (fun c y => T y (V c)) U
  intro c u v
  have hx := ht (pt k i c u v)
  rw [hu,hv,MOD_pt r k i j hk hi hj (Ne.symm ik) (Ne.symm jk) ij,
    pt_s,pt_p _ _ (Ne.symm ik),pt_q _ _ _ (Ne.symm jk) ij] at hx
  exact hx

theorem on_cube {r : Nat} {c : Circuit} (h : ∀ x, circuitOutput c x = MOD 3 r 3 x) :
    Separated (circuitOutput c ∘ clip) := by
  rw [funext h,clip_mod]
  exact separated r

/-- All three residues need at least three gates. -/
theorem lower_ge_three (r : Nat) (_hr : r < 3) {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r 3 x) : 3 ≤ c.length :=
  Nat.le_of_not_gt (fun lt => (on_cube hcomp).not_short (short hwf lt))

/-- The noncritical test has degree three, so a three-gate circuit would
need two ANDs in addition to the two XORs. -/
theorem lower_ge_four (r : Nat) (hr : r = 1 ∨ r = 2) {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r 3 x) : 4 ≤ c.length := by
  have three := lower_ge_three r (by omega) hwf hcomp
  by_cases len : c.length = 3
  · have x := xor_bound hwf len (on_cube hcomp)
    have top : TR r 3 = true := by rcases hr with rfl|rfl <;> rfl
    have a := Acount_ge_of_computes_MOD3 c hwf 3 r (by decide) top hcomp
    have := Xcount_Acount_length c
    omega
  omega

theorem lengthMinimal_ge_three (r : Nat) (hr : r < 3) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 3) c) : 3 ≤ c.length :=
  lower_ge_three r hr hmin.wf hmin.computes

theorem lengthMinimal_ge_four (r : Nat) (hr : r = 1 ∨ r = 2) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 3) c) : 4 ≤ c.length :=
  lower_ge_four r hr hmin.wf hmin.computes

theorem lower_r0_wf {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 0 3 x) : 3 ≤ c.length :=
  lower_ge_three 0 (by omega) hwf hcomp

theorem lower_r1_wf {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 1 3 x) : 4 ≤ c.length :=
  lower_ge_four 1 (Or.inl rfl) hwf hcomp

theorem lower_r2_wf {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 2 3 x) : 4 ≤ c.length :=
  lower_ge_four 2 (Or.inr rfl) hwf hcomp

end L3StructuralLower
