import KnuthConjecture.Network.Relations

set_option autoImplicit false

/-! # The test as a sum of signed characters -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i p : Nat} {b : Bool} {x y : Bits}

def bias (σ : State145) : Int := spec σ (zerosM145 σ.Fp.length)
def signBit (σ : State145) (x : Bits) : Bits := xorDir σ.sign x
def term (σ : State145) (x : Bits) (i : Nat) := signZ (signBit σ x i)

theorem term_sum (σ : State145) (x : Bits) (L : List Nat) :
    (L.map (term σ x)).sum % 3 =
      ((L.map (wt37 σ.sign)).sum + (wsumOver σ.sign L x : Int)) % 3 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    unfold wsumOver at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    have eq : term σ x i % 3 = (wt37 σ.sign i + (wcontrib σ.sign i x : Int)) % 3 := by
      unfold term signBit xorDir wt37 wcontrib
      cases σ.sign i <;> cases x i <;> decide
    omega

theorem target_iff (hi : Inst11 σ) (x : Bits) :
    target σ x = true ↔ (bias σ + (σ.Re.map (term σ x)).sum) % 3 = 0 := by
  rw [bias, c0 hi, target, GMOD3, decide_eq_true_iff]
  have := term_sum σ x σ.Re
  omega

theorem signZ_not (x : Bool) : signZ (!x) = -signZ x := by
  cases x <;> rfl

theorem signBit_eq (σ : State145) (i : Nat) : signBit σ x i = signBit σ y i ↔ x i = y i := by
  simp [signBit, xorDir]

theorem Relates.signs {L : List Nat} (h : Relates σ L)
    (hx : σ.Dom x) (hy : σ.Dom y) : parityOver L (signBit σ x) = parityOver L (signBit σ y) := by
  unfold signBit xorDir
  rw [parityOver_xor, parityOver_xor, h.fixed.eq hx hy]

theorem primary_bias (h : Inst11 σ) (hi : i ∈ σ.Re) (hp : p ∈ σ.Fp)
    (ho : σ.dir p i = true) (b : Bool) :
    bias (cut11 σ (input11 i) p b) % 3 = (bias σ + signZ (xor (σ.sign i) b)) % 3 := by
  rw [bias, primary_coefficient h hi hp ho b, bias]
  cases he : σ.sign i <;> cases b <;> simp [wt37, signZ, he] <;> omega

/-- On an accepting input the sign opposite a rejecting face equals the bias. -/
theorem forced_sign (h : Inst37 σ) (hq : 10 < phi11 σ) (hi : i ∈ σ.Re)
    (ht : Isolated σ i) (hp : p ∈ σ.Fp) (ho : σ.dir p i = true)
    (hn : ¬(cut11 σ (input11 i) p b).Accepting)
    (hx : σ.Dom x) (ha : target σ x = true) : term σ x i % 3 = bias σ % 3 := by
  have hc := inst11_of_inst37 h
  have hl : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear i
  have hs := X11.netCutSub hc hl hp ho b
  have he : x i ≠ b := by
    intro e
    have hu := (cut_dom11 hc hl hp ho b x).mpr ⟨hx, e⟩
    exact hn ((accepts_point hs.inst).mpr ⟨_, hu, (restriction_of_sub hc hs x hu).2.trans ha⟩)
  obtain ⟨_, hz, hq'⟩ := primary_forms_at h ht hi hp ho b
  have hh := (rejecting_balanced hs.inst hz (by omega) hn).1
  change bias _ % 3 = 0 at hh
  rw [primary_bias hc hi hp ho b] at hh
  unfold term signBit xorDir
  rw [Bool.eq_not_of_ne he]
  cases hu : σ.sign i <;> cases b <;> simp [hu, signZ] at hh ⊢ <;> omega

private theorem three_equal (u v w : Bool) (hs : (signZ u + (signZ v + signZ w)) % 3 = 0) :
    u = v ∧ v = w := by
  constructor
  · apply Classical.byContradiction
    intro ne
    rw [Bool.eq_not_of_ne ne, signZ_not] at hs
    have := signZ_pm w
    omega
  apply Classical.byContradiction
  intro ne
  rw [Bool.eq_not_of_ne ne, signZ_not] at hs
  have := signZ_pm u
  omega

/-- Once two of the five signs are forced to equal the bias, the
    remaining three sum to zero. Their common value is determined by
    the five-term relation. -/
theorem five_unique (h : Inst37 σ) (hl : σ.Re.length = 5) (hr : Relates σ σ.Re)
    {j : Nat} (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (hne : i ≠ j)
    (hf : ∀ x, σ.Dom x → target σ x = true →
      term σ x i % 3 = bias σ % 3 ∧ term σ x j % 3 = bias σ % 3)
    (hx : σ.Dom x) (hax : target σ x = true) (hy : σ.Dom y) (hay : target σ y = true) :
    x = y := by
  have hj' := (List.mem_erase_of_ne hne.symm).mpr hj
  let L := (σ.Re.erase i).erase j
  have len : L.length = 3 := by simp only [L, List.length_erase_of_mem hj',
    List.length_erase_of_mem hi, hl]
  obtain ⟨u, v, w, he⟩ : ∃ u v w, L = [u,v,w] := by
    match L, len with
    | [u,v,w], _ => exact ⟨u, v, w, rfl⟩
  have perm : σ.Re.Perm [i, j, u, v, w] := by
    rw [show [i, j, u, v, w] = i :: j :: L by rw [he]]
    exact (List.perm_cons_erase hi).trans (List.Perm.cons _ (List.perm_cons_erase hj'))
  have equal (t) (ht : σ.Dom t) (ha : target σ t = true) :
      signBit σ t u = signBit σ t v ∧ signBit σ t v = signBit σ t w := by
    obtain ⟨h0, h1⟩ := hf t ht ha
    have hh := (target_iff (inst11_of_inst37 h) t).mp ha
    rw [sum_map_perm_int145 _ perm] at hh
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at hh
    apply three_equal
    change (term σ t u + (term σ t v + term σ t w)) % 3 = 0
    omega
  have same (u : Nat) (he : term σ x u % 3 = term σ y u % 3) : signBit σ x u = signBit σ y u := by
    unfold term at he
    cases ex : signBit σ x u <;> cases ey : signBit σ y u <;> simp [ex, ey, signZ] at he ⊢
  have ei := same i ((hf _ hx hax).1.trans (hf _ hy hay).1.symm)
  have ej := same j ((hf _ hx hax).2.trans (hf _ hy hay).2.symm)
  obtain ⟨xu, xv⟩ := equal x hx hax
  obtain ⟨yu, yv⟩ := equal y hy hay
  have ew := (hr.perm perm).signs hx hy
  simp only [parityOver, List.foldr_cons, List.foldr_nil, Bool.xor_false, ei, ej,
    xu, xv, yu, yv, Bool.xor_self] at ew
  have ew' : signBit σ x w = signBit σ y w := by simpa using ew
  apply coset_unique_a1 _ _ h.normal.chart _ _ _ hx hy
  intro k hk
  apply (signBit_eq σ k).mp
  have hm := perm.mem_iff.mp (real_of_mem h (h.normal.pivotsSub k hk))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp only [ei, ej, xu, xv, yu, yv, ew']

#print axioms target_iff
#print axioms five_unique

end KnuthChart
