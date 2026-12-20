import KnuthConjecture.Network.LinCost
import KnuthConjecture.Network.Normalize

set_option autoImplicit false

/-!
# Semantic and quantitative restriction of a linear network

All retained names keep their original values. A port can disappear
only when its signal is constant. Distinct ports may acquire the
same name but are still counted with their original multiplicity.
-/

namespace KnuthNet

open KnuthMatrix

structure Move (D : Domain) (v : Values) (X Y : List Nat) (R : Rows) (P : List Nat)
    (T Z : List Nat) (S : Rows) (Q : List Nat) : Prop where
  lin : Lin T Z S Q
  holds : Holds D v S
  inputs : ∀ i ∈ T, i ∈ X
  names : ∀ i ∈ Z, i ∈ Y
  route : Routes D v v P Q

variable {X Y P T Z Q U W L : List Nat} {R S J : Rows}
    {D E : Domain} {v w : Values} {q p : Nat}

theorem Move.refl (h : Lin X Y R P) (hv : Holds D v R) : Move D v X Y R P X Y R P :=
  ⟨h, hv, fun _ hi => hi, fun _ hi => hi, Routes.refl _ _ _⟩

#print axioms Move.refl

theorem Move.restrict (h : Move D v X Y R P T Z S Q) (he : ∀ x, E x → D x) :
    Move E v X Y R P T Z S Q :=
  ⟨h.lin, h.holds.restrict he, h.inputs, h.names, h.route.restrict he⟩

#print axioms Move.restrict

theorem Move.trans (h : Move D v X Y R P T Z S Q) (k : Move D v T Z S Q U W J L) :
    Move D v X Y R P U W J L :=
  ⟨k.lin, k.holds, fun i hi => h.inputs i (k.inputs i hi),
    fun i hi => h.names i (k.names i hi), h.route.trans k.route⟩

#print axioms Move.trans

theorem Move.length (h : Move D v X Y R P T Z S Q) (h0 : Lin X Y R P) :
    S.length ≤ R.length := by
  rw [h.lin.square.size]
  exact (h0.square.det.subset h.names).length_le h.lin.square.cols

#print axioms Move.length

theorem Simplifies.move (h : Simplifies D v X Y R P Z S Q) :
    Move D v X Y R P X Z S Q :=
  ⟨h.lin, h.holds, fun _ hi => hi, h.names, h.route⟩

#print axioms Simplifies.move

theorem Move.normal (h : Move D v X Y R P T Z S Q) :
    ∃ W J L, Move D v X Y R P T W J L ∧ Normal W J L ∧ cost T W J L ≤ cost T Z S Q := by
  obtain ⟨W, J, L, hs, hn⟩ := h.lin.normalize h.holds
  exact ⟨W, J, L, h.trans hs.move, hn, hs.cost_le⟩

#print axioms Move.normal

theorem Move.just_used (h : Move D v X Y R P T Z S Q) :
    ∃ U, Move D v X Y R P U Z S Q ∧ (∀ i ∈ U, i ∈ S.flatten ++ Q) ∧
      KnuthNet.cost U Z S Q + T.length = KnuthNet.cost T Z S Q + U.length := by
  obtain ⟨U, hs, hu, hm, hc⟩ := h.lin.just_used
  exact ⟨U, ⟨hu, h.holds, fun _ hi => h.inputs _ (hs.subset hi), h.names, h.route⟩, hm, hc⟩

#print axioms Move.just_used

theorem Holds.fix (h : Holds D v R) (hf : Fixed D (wire v q)) :
    Holds D v (R.map (fun r => r.filter (fun i => i != q))) := by
  apply h.trim
  intro i _ hi
  have he : i = q := by simpa using hi
  exact he.symm ▸ hf

#print axioms Holds.fix

theorem Routes.fix (hf : Fixed D (wire v q)) (P : List Nat) :
    Routes D v v P (P.filter (fun i => i != q)) := by
  apply Routes.filter
  intro i _ hi
  have he : i = q := by simpa using hi
  exact he.symm ▸ hf

#print axioms Routes.fix

theorem Lin.fix (h : Lin X Y R P) (hv : Holds D v R) (hq : q ∈ X)
    (hf : Fixed D (wire v q)) :
    ∃ S Q, Move D v X Y R P (X.erase q) Y S Q ∧
      cost (X.erase q) Y S Q + 1 + (R.flatten ++ P).count q = cost X Y R P := by
  obtain ⟨hs, hc⟩ := h.fix_input hq
  exact ⟨_, _, ⟨hs, hv.fix hf, fun _ hi => List.mem_of_mem_erase hi, fun _ hi => hi,
    Routes.fix hf P⟩, hc⟩

#print axioms Lin.fix

theorem Lin.join (h : Lin X Y R P) (hv : Holds D v R) (hq : q ∈ X) (hp : p ∈ X)
    (hne : q ≠ p) (he : Same D (wire v q) (wire v p)) :
    ∃ S Q, Move D v X Y R P (X.erase q) Y S Q ∧
      cost (X.erase q) Y S Q + 1 = cost X Y R P := by
  let f := fun i : Nat => if i = q then p else i
  have hf (i : Nat) : Same D (wire v i) (wire v (f i)) := by
    unfold f
    split
    · rename_i e; subst i; exact he
    · exact Same.refl _ _
  obtain ⟨hs, hc⟩ := h.join_inputs hq hp hne
  exact ⟨_, _, ⟨hs, hv.rename (f := f) (fun i _ => (hf i).symm),
    fun _ hi => List.mem_of_mem_erase hi, fun _ hi => hi, Routes.map (f := f) (fun i _ => hf i)⟩, hc⟩

#print axioms Lin.join

theorem count_transfer (f : Nat → Option Nat) (e : f q = some p) (P : List Nat) :
    P.count q ≤ (P.filterMap f).count p := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons i P ih =>
    by_cases h : i = q
    · subst i
      simp only [List.count_cons_self, List.filterMap_cons, e]
      exact Nat.succ_le_succ ih
    cases he : f i with
    | none => simpa [he, h] using ih
    | some j =>
      simp only [List.filterMap_cons, he, List.count_cons]
      simp [h]
      omega

#print axioms count_transfer

theorem Routes.keep (h : Routes D v w P Q) (hq : q ∈ P) (hn : ¬ Fixed D (wire v q)) :
    ∃ i ∈ Q, Same D (wire v q) (wire w i) ∧ P.count q ≤ Q.count i := by
  obtain ⟨f, rfl, hf⟩ := h
  have hs := hf q hq
  cases e : f q with
  | none =>
    rw [e] at hs
    exact False.elim (hn (hs.fixed (Fixed.const D false)))
  | some i =>
    rw [e] at hs
    exact ⟨i, List.mem_filterMap.mpr ⟨q, hq, e⟩, hs, count_transfer _ e P⟩

#print axioms Routes.keep

end KnuthNet

namespace KnuthNet

open KnuthMatrix

/-- Inputs occurring in the given row and nowhere else, including the ports. -/
def privateInputs (X : List Nat) (R : Rows) (P : List Nat) (a : Row) : List Nat :=
  a.filter (fun i => X.contains i && ((R.flatten ++ P).count i == 1))

#print axioms privateInputs

variable {X Y P : List Nat} {S : Rows} {a : Row} {q : Nat}

theorem privateInputs.mem {R : Rows} {i : Nat} :
    i ∈ privateInputs X R P a ↔ i ∈ a ∧ i ∈ X ∧ (R.flatten ++ P).count i = 1 := by
  simp only [privateInputs, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq]

#print axioms privateInputs.mem

theorem privateInputs.unused (X : List Nat) (a : Row) (S : Rows) (P : List Nat) :
    ∀ i ∈ privateInputs X (a :: S) P a, i ∉ S.flatten ++ P := by
  intro i hi
  obtain ⟨ha, _, hc⟩ := privateInputs.mem.mp hi
  rw [List.flatten_cons, List.append_assoc, List.count_append] at hc
  have := List.count_pos_iff.mpr ha
  exact List.count_eq_zero.mp (by omega)

#print axioms privateInputs.unused

/-- Once the pivot row is removed, each of its private inputs saves one
additional unit, even if the remaining names include other unused inputs. -/
theorem Lin.direct_private (h : Lin X Y (a :: S) P) (hn : Normal Y (a :: S) P)
    (hq : q ∈ Y) (hp : Square (Y.erase q) S) :
    ∃ T : List Nat, T.Sublist X ∧
      Lin T (Y.erase q) (S.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q)) ∧
      cost T (Y.erase q) (S.map (fun r => r.filter (fun i => i != q))) (P.filter (fun i => i != q))
        + (a.length - 2) + (S.flatten ++ P).count q + (privateInputs X (a :: S) P a).length =
        cost X Y (a :: S) P := by
  obtain ⟨hl, _, hd⟩ := h.direct hn hq hp
  have hu : (privateInputs X (a :: S) P a).Nodup :=
    (hn.distinct a List.mem_cons_self).sublist List.filter_sublist
  have hs : ∀ i ∈ privateInputs X (a :: S) P a, i ∈ X :=
    fun _ hi => (privateInputs.mem.mp hi).2.1
  obtain ⟨ht, hc⟩ := hl.drop_inputs hu hs (by
    intro i hi
    rw [flat_filter_names, ← List.filter_append]
    exact fun hm => privateInputs.unused X a S P i hi (List.mem_filter.mp hm).1)
  exact ⟨_, List.filter_sublist, ht, by omega⟩

#print axioms Lin.direct_private

end KnuthNet

namespace KnuthMatrix

variable {Y : List Nat} {R I J : Rows} {q p : Nat}

/-- In the sum of rows isolating q, the incoming column p has coefficient one.
    The swapped system therefore detects p when q is zero. -/
theorem Square.swap_col (h : Square Y R) (hq : q ∈ Y) (hp : p ∉ Y) (hi : Isolates Y I q)
    (hr : R.Perm (I ++ J)) (hu : parityOver I.flatten (unitDir p) = true) :
    Square (p :: Y.erase q) R := by
  have hne : q ≠ p := fun e => hp (e ▸ hq)
  have hpe : p ∉ Y.erase q := fun hm => hp (List.mem_of_mem_erase hm)
  refine ⟨List.nodup_cons.mpr ⟨hpe, h.cols.erase q⟩,
    h.size.trans (List.perm_cons_erase hq).length_eq, ?_⟩
  intro z hz he
  have hq0 : z q = false := hz q (by simp [hne, h.cols.not_mem_erase])
  have hother (i : Nat) (hm : i ∉ Y) (hip : i ≠ p) : z i = false := by
    have hno : i ∉ Y.erase q := fun hh => hm (List.mem_of_mem_erase hh)
    exact hz i (by simp [hip, hno])
  have hp0 : z p = false := by
    cases e : z p with
    | false => rfl
    | true =>
      have hs : Supported Y (xorDir z (unitDir p)) := by
        intro i hm
        by_cases hip : i = p
        · simp [xorDir, hip, unitDir, e]
        simp [xorDir, unitDir, hip, hother i hm hip]
      have hI : parityOver I.flatten z = false :=
        par_rows_zero (fun r hm => he r (hr.mem_iff.mpr (List.mem_append_left _ hm)))
      have hbad := hi _ hs
      unfold xorDir at hbad
      rw [parityOver_xor, hI, hu, hq0] at hbad
      simp [unitDir, hne] at hbad
  apply h.det z _ he
  intro i hm
  by_cases hip : i = p
  · exact hip.symm ▸ hp0
  exact hother i hm hip

#print axioms Square.swap_col

theorem Square.swap_clear (h : Square Y R) (hq : q ∈ Y) (hp : p ∉ Y) (hi : Isolates Y I q)
    (hr : R.Perm (I ++ J)) (hu : parityOver I.flatten (unitDir p) = true) :
    Square (p :: Y.erase q) (R.map (fun r => r.filter (fun i => i != q))) := by
  have hne : q ≠ p := fun e => hp (e ▸ hq)
  have hno : q ∉ p :: Y.erase q := by simp [hne, h.cols.not_mem_erase]
  have hd : ∀ i ∈ p :: Y.erase q, i ∉ [q] := by
    intro i hm
    have hn : i ≠ q := fun e => hno (e ▸ hm)
    simpa using hn
  have hf : (fun i : Nat => ![q].contains i) = (fun i => i != q) := by
    funext i
    rw [Bool.eq_iff_iff]
    simp
  rw [← hf]
  exact (h.swap_col hq hp hi hr hu).clear hd

#print axioms Square.swap_clear

end KnuthMatrix

namespace KnuthNet

open KnuthMatrix

variable {X Y P U Z : List Nat} {I J : Rows} {q : Nat}

/-- Every surviving unknown that occurs in the removed block is exposed at least twice. -/
theorem boundary_two (hi : Isolates Y I q) (hu : q ∈ U) (hm : Minor Y I J U Z)
    (hs : Square Y (I ++ J)) {i : Nat} (hz : i ∈ Z) (hp : i ∈ I.flatten) :
    2 ≤ ((I.flatten ++ P).filter (fun j => !U.contains j)).count i := by
  have hnu : i ∉ U := fun h =>
    (List.nodup_append.mp (hm.1.nodup_iff.mp hs.cols)).2.2 i h i hz rfl
  have hy : i ∈ Y := hm.1.mem_iff.mpr (List.mem_append_right _ hz)
  have hne : q ≠ i := fun e => hnu (e ▸ hu)
  have hk : (!U.contains i) = true := by simp [hnu]
  rw [count_filter_keep (f := fun j => !U.contains j) hk, List.count_append]
  exact Nat.le_trans (hi.two hy hp hne) (Nat.le_add_right _ _)

#print axioms boundary_two

/-- Each removed unknown other than q is a branch and contributes at least one
    to the excess. Keep the full count of q in the bound. -/
theorem block_price (hi : Isolates Y I q) (hu : q ∈ U) (hm : Minor Y I J U Z)
    (hs : Square Y (I ++ J)) (hn : Normal Y (I ++ J) P) :
    I.length + ((I ++ J).flatten ++ P).count q ≤ excess ((I ++ J).flatten ++ P) U 2 + 3 := by
  have nd := (List.nodup_append.mp (hm.1.nodup_iff.mp hs.cols)).1
  have h3 : ∀ i ∈ U.erase q, 3 ≤ ((I ++ J).flatten ++ P).count i := by
    intro i he
    obtain ⟨hne, hmU⟩ := (List.Nodup.mem_erase_iff nd).mp he
    have hy : i ∈ Y := hm.1.mem_iff.mpr (List.mem_append_left _ hmU)
    apply hn.branch i hy
    rw [List.flatten_append, List.count_append]
    exact Nat.le_trans (hi.two hy (hm.2.2.1 i hmU) (Ne.symm hne)) (Nat.le_add_right _ _)
  have c3 := excess_count _ _ 3 h3
  have c2 := excess_count _ _ 2 (fun i he => Nat.le_trans (Nat.le_succ 2) (h3 i he))
  have hsize := hm.2.1
  have hlen := List.length_erase_of_mem hu
  rw [excess_erase _ _ hu]
  omega

#print axioms block_price

end KnuthNet
