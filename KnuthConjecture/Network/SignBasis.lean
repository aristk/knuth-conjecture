import KnuthConjecture.Network.SignTable
import KnuthConjecture.Network.Independent

set_option autoImplicit false

/-! # Evaluating signed characters on a coordinate basis -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {B A L : List Nat} {q : Nat} {x y : Bits} {b c : Bool}

/-- All assignments to these coordinates occur in the chart. -/
def FreeOn (σ : State145) (B : List Nat) : Prop :=
  ∀ w : Bits, ∃ x, σ.Dom x ∧ ∀ j ∈ B, x j = w j

theorem freeOn_of_ann (h : Ann0_145 σ.Fp.length (B.map (form σ)))
    (hl : B.length = σ.Fp.length) : FreeOn σ B := by
  intro w
  have hm : ∀ t ∈ B.map (form σ), t.length = σ.Fp.length := by
    intro t ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    exact length_form37 _ _ _
  obtain ⟨v, _, he⟩ := phi_surj145 _ _ hm h (by simp [hl])
    (y' := B.map fun j => xor (σ.x0 j) (w j)) (mem_allMasks_iff145.mpr (by simp [hl]))
  simp only [phi145, List.map_map, List.map_inj_left, Function.comp_def] at he
  exact ⟨σ.point v, ⟨v, rfl⟩, fun j hj => by
    rw [State145.point, spanShift_chart37, he j hj]; simp⟩

theorem Relates.sub (hr : Relates σ (q :: A)) (hb : σ.Re.Perm (q :: B)) :
    ∀ j ∈ A, j ∈ B := by
  intro j hj
  apply (List.mem_cons.mp (hb.mem_iff.mp (hr.real j (List.mem_cons_of_mem _ hj)))).resolve_left
  intro h
  exact (List.nodup_cons.mp hr.nd).1 (h ▸ hj)

/-- Deleting any term of the single relation leaves a basis. -/
theorem Relates.basis (hr : Relates σ (q :: A)) (hi : Inst37 σ)
    (hb : σ.Re.Perm (q :: B)) (hl : B.length = σ.Fp.length) : FreeOn σ B := by
  apply freeOn_of_ann _ hl
  intro v hv hz
  have he (j) (hj : j ∈ B) : dotB (form σ j) v = false :=
    hz _ (List.mem_map.mpr ⟨j, hj, rfl⟩)
  have he' : dotB (form σ q) v = false := by
    let z := spanShift (chartDirs σ.Fp σ.dir) v
    have hs : Shift σ z := ⟨v, by funext i; simp [z]⟩
    have hm : parityOver A z = false := par_zero (fun j hj => by
      rw [show z j = dotB (form σ j) v from spanShift_chart37 _ _ _ _, he j (hr.sub hb _ hj)])
    have eh : xor (z q) (parityOver A z) = false := hr.direction hs
    rw [hm, Bool.xor_false] at eh
    exact (spanShift_chart37 _ _ _ _).symm.trans eh
  have hc := inst11_of_inst37 hi
  apply full hc hi.noAux v hv
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((mem_freq hc t).mp ht)
  rcases List.mem_cons.mp (hb.mem_iff.mp hj) with rfl | hj'
  · exact he'
  exact he _ hj'

theorem Relates.balanced (hr : Relates σ (q :: A)) (hi : Inst37 σ)
    (hb : σ.Re.Perm (q :: B)) (hl : B.length = σ.Fp.length)
    (hc : bias σ % 3 = 0) (ho : A.length % 2 = 1) : Balanced σ := by
  obtain ⟨x, hx, hx'⟩ := hr.basis hi hb hl (fun _ => false)
  obtain ⟨y, hy, hy'⟩ := hr.basis hi hb hl (fun _ => true)
  let z := xorDir x y
  have hf (j) (hj : j ∈ B) : z j = true := by simp [z, xorDir, hx' j hj, hy' j hj]
  have hz : Shift σ z := difference_direction hx hy
  apply balanced_of_shift (inst11_of_inst37 hi) hc hz
  intro j hj
  rcases List.mem_cons.mp (hb.mem_iff.mp hj) with hj | hj
  · rw [hj, bxor_false145 (show xor (z q) (parityOver A z) = false from hr.direction hz)]
    rw [parityOver_filter145, List.filter_eq_self.mpr (fun k hk => hf _ (hr.sub hb k hk))]
    exact decide_eq_true ho
  exact hf j hj

/-- A common phase lets us normalize the bias to zero or one. -/
def Oriented (σ : State145) (b c : Bool) : Prop :=
  (if b then -bias σ else bias σ) % 3 = if c then 1 else 0

def oriented (σ : State145) (b : Bool) (x : Bits) : Bits := fun i => xor b (signBit σ x i)

theorem orientation (σ : State145) : ∃ b c, Oriented σ b c := by
  unfold Oriented
  by_cases h : bias σ % 3 = 0
  · exact ⟨false, false, h⟩
  by_cases h' : bias σ % 3 = 1
  · exact ⟨false, true, h'⟩
  exact ⟨true, true, by simp; omega⟩

theorem Oriented.zero (h : Oriented σ b false) : bias σ % 3 = 0 := by
  cases b <;> simp [Oriented] at h <;> omega

theorem Oriented.target (h : Oriented σ b c) (hi : Inst11 σ) (x : Bits) :
    target σ x = true ↔
      ((if c then 1 else 0 : Int) + (σ.Re.map (fun j => signZ (oriented σ b x j))).sum) % 3 = 0 := by
  have eq (R : List Nat) : (R.map (fun j => signZ (oriented σ b x j))).sum =
      if b then -(R.map (term σ x)).sum else (R.map (term σ x)).sum := by
    cases b
    · simp [oriented]; rfl
    induction R with
    | nil => simp
    | cons j R ih =>
      simp only [List.map_cons, List.sum_cons, ite_true] at ih ⊢
      rw [ih]
      unfold term oriented
      cases signBit σ x j <;> simp [signZ] <;> omega
  rw [target_iff hi, eq]
  unfold Oriented at h
  cases b <;> cases c <;> simp only [ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> omega

theorem Relates.oriented_eq (h : Relates σ L) (hx : σ.Dom x) (hy : σ.Dom y) :
    parityOver L (oriented σ b x) = parityOver L (oriented σ b y) := by
  unfold oriented
  rw [parityOver_xor L (fun _ => b), parityOver_xor L (fun _ => b), h.signs hx hy]

theorem FreeOn.oriented (h : FreeOn σ B) (b : Bool) (w : Bits) :
    ∃ x, σ.Dom x ∧ ∀ j ∈ B, KnuthChart.oriented σ b x j = w j := by
  obtain ⟨x, hx, he⟩ := h (fun j => xor (σ.sign j) (xor b (w j)))
  exact ⟨x, hx, fun j hj => by simp [KnuthChart.oriented, signBit, xorDir, he _ hj]⟩

#print axioms Relates.basis
#print axioms Oriented.target

theorem Relates.value (hr : Relates σ (q :: A)) (b : Bool) (hx : σ.Dom x) :
    oriented σ b x q = xor (parityOver (q :: A) (oriented σ b σ.x0))
      (parityOver A (oriented σ b x)) := by
  rw [hr.oriented_eq (base σ) hx]
  change _ = xor (xor (oriented σ b x q) (parityOver A (oriented σ b x))) _
  simp

theorem Relates.three_le (hr : Relates σ L) (hi : Inst37 σ) (hn : L ≠ []) : 3 ≤ L.length := by
  match L with
  | [] => contradiction
  | [j] =>
    obtain ⟨p, hp, he⟩ := hi.normal.nonzero j (hi.normal.realSub j (hr.real _ (by simp)))
    have eq := hr.zero p hp
    simp [parityOver, he] at eq
  | [i, j] =>
    have hne : i ≠ j := by simpa using hr.nd
    obtain ⟨p, hp, he⟩ := (inst11_of_inst37 hi).distinct i
      (hi.normal.realSub i (hr.real _ (by simp))) j (hi.normal.realSub j (hr.real _ (by simp))) hne
    exact (he (bxor_false145 (by simpa [parityOver] using hr.zero p hp))).elim
  | _ :: _ :: _ :: _ => simp

open TableSearch

/-- Each column is a signed coordinate. Once each row can be realized,
    the finite search applies to every gate of the actual program. -/
theorem Oriented.table (h : Oriented σ b c) (hi : Inst11 σ) (f : Nat → Nat)
    (hp : L.Perm (σ.Re.map f))
    (hr : ∀ i, i < 2048 → ∃ x, σ.Dom x ∧
      ∀ j ∈ σ.Re, oriented σ b x j = (f j).testBit i) :
    ∃ e : Samples σ.Dom (KnuthNet.target σ) (goal c L), ∀ j ∈ σ.Re, Shows e (coord j) (f j) := by
  have hh (i : Nat) : ∃ x, σ.Dom x ∧
      (i < 2048 → ∀ j ∈ σ.Re, oriented σ b x j = (f j).testBit i) := by
    by_cases h : i < 2048
    · obtain ⟨x, hx, hr'⟩ := hr i h
      exact ⟨x, hx, fun _ => hr'⟩
    exact ⟨_, base σ, fun he => (h he).elim⟩
  let row i := Classical.choose (hh i)
  have he (i) := (Classical.choose_spec (hh i)).1
  have hv (i) (hi : i < 2048) := (Classical.choose_spec (hh i)).2 hi
  refine ⟨samples c L row he (fun i hl => ?_), fun j hj => ⟨xor (σ.sign j) b, ?_⟩⟩
  · rw [h.target hi, total, sum_map_perm_int145 _ hp, List.map_map,
      List.map_congr_left (show ∀ j ∈ σ.Re,
        signZ (oriented σ b (row i) j) = signZ ((f j).testBit i) from
        fun j hj => congrArg signZ (hv i hl j hj))]
    rfl
  · intro i hl
    change row i j = _
    rw [← hv i hl j hj]
    change row i j = xor _ (oriented σ b (row i) j)
    simp [oriented, signBit, xorDir]

#print axioms Oriented.table

end KnuthChart
