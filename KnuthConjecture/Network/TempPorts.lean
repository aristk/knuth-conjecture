import KnuthConjecture.Network.InverseCost

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P U Z : List Nat} {I J : Rows}

/-- Splitting off positions named by inputs removes exactly one unit per
position, provided the auxiliary counts stay unchanged. -/
private theorem charge_split_inputs {A M W : List Nat} (hx : X.Nodup)
    (ha : ∀ i ∈ A, i ∈ X) (hX : ∀ i ∈ X, W.count i = (A ++ M).count i)
    (hZ : ∀ i ∈ Z, W.count i = M.count i) :
    charge X Z M + A.length = charge X Z W := by
  have ex : excess W X 0 = A.length + excess M X 0 := by
    have he : X.map (fun i => W.count i) = X.map (fun i => A.count i + M.count i) :=
      List.map_congr_left (fun i hi => by rw [hX i hi, List.count_append])
    unfold excess
    simp only [Nat.sub_zero]
    rw [he, sum_map_add_nat145, count_over_names hx ha]
  have ez : excess W Z 2 = excess M Z 2 := by
    unfold excess
    apply congrArg List.sum
    exact List.map_congr_left (fun i hi => by rw [hZ i hi])
  unfold charge
  rw [ex, ez]
  omega

#print axioms charge_split_inputs

/-- Separate primary positions of the removed block from the temporary
auxiliary ports. The original input counts also recover the private inputs. -/
theorem temp_split (h : Lin X Y (I ++ J) P) (hm : Minor Y I J U Z) :
    let A := I.flatten.filter (fun i => X.contains i)
    let B := I.flatten.filter (fun i => Z.contains i)
    let L := P.filter (fun i => !U.contains i)
    let M := (rest J U).flatten ++ (B ++ L)
    Lin X Z (rest J U) (B ++ L) ∧
      cost X Z (rest J U) (B ++ L) + A.length = cost X Z (rest J U) (temp I P U) ∧
      privateInputs X (I ++ J) P I.flatten = A.filter (fun i => (A ++ M).count i == 1) ∧
      ∀ i ∈ X, ((I ++ J).flatten ++ P).count i = (A ++ M).count i := by
  intro A B L M
  let W := (rest J U).flatten ++ temp I P U
  have ht : Lin X Z (rest J U) (temp I P U) := (h.temporary hm).1
  have hx (i : Nat) (hi : i ∈ X) : i ∉ U := fun hu =>
    h.avoid hi (hm.1.mem_iff.mpr (List.mem_append_left _ hu))
  have hz (i : Nat) (hi : i ∈ Z) : i ∉ U := fun hu =>
    (List.nodup_append.mp (hm.1.nodup_iff.mp h.square.cols)).2.2 i hu i hi rfl
  have tmp (i : Nat) (hi : i ∉ U) :
      (temp I P U).count i = I.flatten.count i + L.count i := by
    unfold temp L
    rw [List.filter_append, List.count_append,
      count_filter_keep (f := fun j => !U.contains j) (i := i) (by simp [hi]) I.flatten]
  have hX (i : Nat) (hi : i ∈ X) : W.count i = (A ++ M).count i := by
    have hb : i ∉ B := fun he => ht.avoid hi (List.contains_iff_mem.mp (List.mem_filter.mp he).2)
    unfold W M A
    simp only [List.count_append, tmp i (hx i hi), List.count_eq_zero.mpr hb,
      count_filter_keep (f := fun j => X.contains j) (List.contains_iff_mem.mpr hi)]
    omega
  have hZ (i : Nat) (hi : i ∈ Z) : W.count i = M.count i := by
    unfold W M B
    simp only [List.count_append, tmp i (hz i hi),
      count_filter_keep (f := fun j => Z.contains j) (List.contains_iff_mem.mpr hi)]
  have counts (i : Nat) (hi : i ∈ X) :
      ((I ++ J).flatten ++ P).count i = (A ++ M).count i := by
    rw [← hX i hi]
    unfold W rest
    have keep : (!U.contains i) = true := by simp [hx i hi]
    simp only [List.flatten_append, flat_filter_names, List.count_append, tmp i (hx i hi),
      L, count_filter_keep (f := fun j => !U.contains j) keep]
    omega
  have ha : ∀ i ∈ A, i ∈ X := fun _ hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2
  refine ⟨⟨ht.names, ht.rows, ?_, ht.square⟩,
    charge_split_inputs h.inputs ha hX hZ, ?_, counts⟩
  · intro i hi
    rcases List.mem_append.mp hi with hb | hl
    · exact List.mem_append_right _ (List.contains_iff_mem.mp (List.mem_filter.mp hb).2)
    · apply ht.ports
      rw [temp, List.filter_append]
      exact List.mem_append_right _ hl
  · unfold privateInputs A
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases hi : i ∈ X
    · rw [counts i hi]
      simp [hi, A]
    · simp [hi]

#print axioms temp_split

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y U : List Nat} {I J : Rows} {v w : Values} {D : Domain} {p q : Nat}

/-- In the discarded block the only possibly varying inputs occur together
    once. Their XOR has fixed phase, so the guessed values satisfy every row. -/
theorem Guess.pair_holds (g : Guess Y U J v w)
    (nd : (I.flatten.filter (fun i => X.contains i)).Nodup)
    (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q) (ha : ∃ a ∈ I, p ∈ a ∧ q ∈ a)
    (hfix : ∀ i ∈ I.flatten, i ∉ U → i ≠ p → i ≠ q → Fixed D (wire w i))
    (he : Same D (wire w p) (wire w q)) : Holds D w I := by
  obtain ⟨a, hm, hap, haq⟩ := ha
  let L := I.erase a
  let r := (a.erase p).erase q
  have pe : I.Perm (a :: L) := List.perm_cons_erase hm
  have pa : a.Perm (p :: q :: r) :=
    (List.perm_cons_erase hap).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hne)).mpr haq)).cons p)
  have pf : I.flatten.Perm (p :: q :: (r ++ L.flatten)) :=
    pe.flatten.trans (pa.append_right L.flatten)
  have nd' : (p :: q :: ((r ++ L.flatten).filter (fun i => X.contains i))).Nodup := by
    simpa [hp, hq] using (pf.filter (fun i => X.contains i)).nodup_iff.mp nd
  obtain ⟨np, nt⟩ := List.nodup_cons.mp nd'
  have nq := (List.nodup_cons.mp nt).1
  have fixed (i : Nat) (hi : i ∈ r ++ L.flatten) : Fixed D (wire w i) := by
    by_cases hu : i ∈ U
    · exact ⟨false, fun x _ => g.zero i hu x⟩
    apply hfix i (pf.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))) hu
    · intro e
      subst i
      exact np (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hi, by simp [hp]⟩))
    · intro e
      subst i
      exact nq (List.mem_filter.mpr ⟨hi, by simp [hq]⟩)
  intro b hb
  rcases List.mem_cons.mp (pe.mem_iff.mp hb) with eq | hb
  · have ha' : par w a = fun x => xor (xor (wire w p x) (wire w q x)) (par w r x) := by
      funext x
      unfold par wire
      rw [par_perm pa]
      exact (Bool.xor_assoc _ _ _).symm
    rw [eq, ha']
    exact Fixed.xor he (Fixed.parity (fun i hi => fixed i (List.mem_append_left _ hi)))
  exact Fixed.parity (fun i hi =>
    fixed i (List.mem_append_right _ (List.mem_flatten.mpr ⟨b, hb, hi⟩)))

#print axioms Guess.pair_holds

end KnuthNet

namespace KnuthNet

def fees (A M : List Nat) : Nat :=
  2 * A.length + (A.filter (fun i => (A ++ M).count i == 1)).length

theorem fees_perm {A B M : List Nat} (h : A.Perm B) : fees A M = fees B M := by
  have he (i : Nat) := (h.append_right M).count_eq i
  simp only [fees, h.length_eq, he]
  rw [(h.filter (fun i => (B ++ M).count i == 1)).length_eq]

#print axioms fees_perm

theorem fees_head {i : Nat} {A M L : List Nat} (h : i ∉ A)
    (he : ∀ j ∈ A, M.count j = L.count j) :
    fees (i :: A) M = fees A L + 2 + (if M.count i = 0 then 1 else 0) := by
  have ht : A.filter (fun j => (i :: (A ++ M)).count j == 1) =
      A.filter (fun j => (A ++ L).count j == 1) := by
    apply List.filter_congr
    intro j hj
    have hn : i ≠ j := fun e => h (e.symm ▸ hj)
    simp [hn, List.count_append, he j hj]
  have hi : (i :: (A ++ M)).count i = M.count i + 1 := by
    rw [List.count_cons_self, List.count_append, List.count_eq_zero.mpr h, Nat.zero_add]
  simp only [fees, List.cons_append, List.length_cons, List.filter_cons, beq_iff_eq,
    hi, Nat.succ.injEq, ht]
  split
  · rw [List.length_cons]
    omega
  · omega

#print axioms fees_head

theorem fees_repeat {i : Nat} {A M : List Nat} (h : i ∈ A) :
    fees A M + 1 ≤ fees (i :: A) M := by
  let B := A.erase i
  have hp : A.Perm (i :: B) := List.perm_cons_erase h
  rw [fees_perm hp, fees_perm (hp.cons i)]
  -- After moving one occurrence to the front, the tail keeps every private position.
  have ht : B.filter (fun j => (i :: (B ++ M)).count j == 1) =
      B.filter (fun j => (i :: i :: (B ++ M)).count j == 1) := by
    apply List.filter_congr
    intro j hj
    by_cases hij : i = j
    · subst j
      have hpos := List.count_pos_iff.mpr (List.mem_append_left M hj)
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, List.count_cons_self]
      omega
    simp [hij]
  have hi : (i :: i :: (B ++ M)).count i ≠ 1 := by
    rw [List.count_cons_self, List.count_cons_self]
    omega
  simp only [fees, List.cons_append, List.length_cons, List.filter_cons, beq_iff_eq,
    ite_eq_right hi, ht]
  split
  · rw [List.length_cons]
    omega
  · omega

#print axioms fees_repeat

end KnuthNet
