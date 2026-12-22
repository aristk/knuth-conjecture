import KnuthConjecture.Network.Column
import KnuthConjecture.Network.Holds
import KnuthConjecture.Network.Positions
import KnuthConjecture.Network.Schur

set_option autoImplicit false

/-!
# Reversible multi-output linear computations

X lists the input names, Y the unknowns, R the rows and P the
outgoing ports, counted with multiplicity. Gate positions before
the nonlinear part are charged without making an orientation choice.
The expression 'charge' includes one unit for each live port. A
singleton auxiliary contributes zero, including its unit of debt.
-/

namespace KnuthMatrix

theorem flat_map_names (R : Rows) (f : Nat → Nat) :
    (R.map (fun r => r.map f)).flatten = R.flatten.map f := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [List.map_cons, List.flatten_cons, ih, List.map_append]

#print axioms flat_map_names

theorem flat_filter_names (R : Rows) (f : Nat → Bool) :
    (R.map (fun r => r.filter f)).flatten = R.flatten.filter f := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [List.map_cons, List.flatten_cons, ih, List.filter_append]

#print axioms flat_filter_names

theorem count_filter_keep {f : Nat → Bool} {i : Nat} (hi : f i = true) (P : List Nat) :
    (P.filter f).count i = P.count i := by
  have hn : i ∉ P.filter (fun j => !(f j)) := by simp [hi]
  rw [← (List.filter_append_perm f P).count_eq, List.count_append,
    List.count_eq_zero.mpr hn, Nat.add_zero]

#print axioms count_filter_keep

theorem count_filter_le (f : Nat → Bool) (i : Nat) (P : List Nat) :
    (P.filter f).count i ≤ P.count i := by
  rw [← (List.filter_append_perm f P).count_eq, List.count_append]
  exact Nat.le_add_right _ _

#print axioms count_filter_le

theorem excess_filter {f : Nat → Bool} {Y : List Nat} (hf : ∀ i ∈ Y, f i = true)
    (P : List Nat) (d : Nat) : excess (P.filter f) Y d = excess P Y d := by
  unfold excess
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [count_filter_keep (hf i hi)]

#print axioms excess_filter

end KnuthMatrix

namespace KnuthNet

open KnuthMatrix

def signal (v : Values) (p : Option Nat) : Sig :=
  match p with
  | none => fun _ => false
  | some i => wire v i

def Routes (D : Domain) (v w : Values) (P Q : List Nat) : Prop :=
  ∃ f : Nat → Option Nat, Q = P.filterMap f ∧
    ∀ i ∈ P, Same D (wire v i) (signal w (f i))

variable {D E : Domain} {u v w : Values} {P Q L : List Nat}

theorem Routes.refl (D : Domain) (v : Values) (P : List Nat) : Routes D v v P P :=
  ⟨some, List.filterMap_some.symm, fun i _ => Same.refl D (wire v i)⟩

#print axioms Routes.refl

theorem Routes.trans (h : Routes D u v P Q) (h' : Routes D v w Q L) : Routes D u w P L := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨g, rfl, hg⟩ := h'
  refine ⟨fun i => (f i).bind g, List.filterMap_filterMap, ?_⟩
  intro i hi
  apply (hf i hi).trans
  dsimp only
  cases e : f i with
  | none => exact Same.refl D (fun _ => false)
  | some j => exact hg j (List.mem_filterMap.mpr ⟨i, hi, e⟩)

#print axioms Routes.trans

theorem Routes.restrict (h : Routes D v w P Q) (he : ∀ x, E x → D x) :
    Routes E v w P Q := by
  obtain ⟨f, eq, hf⟩ := h
  exact ⟨f, eq, fun i hi => (hf i hi).restrict he⟩

#print axioms Routes.restrict

theorem Routes.filter {f : Nat → Bool} (h : ∀ i ∈ P, f i = false → Fixed D (wire v i)) :
    Routes D v v P (P.filter f) := by
  refine ⟨Option.guard (fun i => f i), by rw [List.filterMap_eq_filter], ?_⟩
  intro i hi
  cases e : f i with
  | false =>
    simp only [Option.guard, e, Bool.false_eq_true, ite_false]
    exact (h i hi e).same (Fixed.const D false)
  | true =>
    simp only [Option.guard, e, ite_true]
    exact Same.refl D (wire v i)

#print axioms Routes.filter

theorem Routes.map {f : Nat → Nat} (h : ∀ i ∈ P, Same D (wire v i) (wire w (f i))) :
    Routes D v w P (P.map f) :=
  ⟨some ∘ f, by rw [List.filterMap_eq_map], h⟩

#print axioms Routes.map

end KnuthNet

namespace KnuthNet

open KnuthMatrix

structure Lin (X Y : List Nat) (R : Rows) (P : List Nat) : Prop where
  names : (X ++ Y).Nodup
  rows : ∀ i ∈ R.flatten, i ∈ X ++ Y
  ports : ∀ i ∈ P, i ∈ X ++ Y
  square : Square Y R

def charge (X Y L : List Nat) : Nat :=
  X.length + excess L X 0 + excess L Y 2

def cost (X Y : List Nat) (R : Rows) (P : List Nat) : Nat :=
  charge X Y (R.flatten ++ P)

def Solvent (Y : List Nat) (R : Rows) (P : List Nat) : Prop :=
  ∀ i ∈ Y, 2 ≤ (R.flatten ++ P).count i

structure Normal (Y : List Nat) (R : Rows) (P : List Nat) : Prop where
  distinct : ∀ r ∈ R, r.Nodup
  wide : ∀ r ∈ R, 3 ≤ r.length
  paid : Solvent Y R P
  branch : ∀ i ∈ Y, 2 ≤ R.flatten.count i → 3 ≤ (R.flatten ++ P).count i

variable {X Y P Q L T : List Nat} {R S : Rows} {a b : Row} {q p : Nat}

theorem Lin.inputs (h : Lin X Y R P) : X.Nodup :=
  (List.nodup_append.mp h.names).1

#print axioms Lin.inputs

theorem Lin.sep (h : Lin X Y R P) (hq : q ∈ X) (hp : p ∈ Y) : q ≠ p :=
  (List.nodup_append.mp h.names).2.2 q hq p hp

#print axioms Lin.sep

theorem Lin.out (h : Lin X Y R P) (hq : q ∈ Y) : q ∉ X :=
  fun hx => h.sep hx hq rfl

#print axioms Lin.out

theorem Lin.avoid (h : Lin X Y R P) (hq : q ∈ X) : q ∉ Y :=
  fun hy => h.sep hq hy rfl

#print axioms Lin.avoid

theorem Lin.cover (h : Lin X Y R P) : ∀ i ∈ R.flatten ++ P, i ∈ X ++ Y := by
  intro i hi
  exact (List.mem_append.mp hi).elim (h.rows i) (h.ports i)

#print axioms Lin.cover

theorem Lin.formula (h : Lin X Y R P) (hs : Solvent Y R P) :
    cost X Y R P + 2 * R.length = X.length + R.flatten.length + P.length := by
  have he := count_over_names h.names h.cover
  rw [List.map_append, List.sum_append, List.length_append, excess_count _ Y 2 hs] at he
  unfold cost charge
  rw [h.square.size]
  have hx := excess_count (R.flatten ++ P) X 0 (fun _ _ => Nat.zero_le _)
  omega

#print axioms Lin.formula

theorem Normal.private (h : Normal Y R P) (hi : q ∈ Y) (hm : 1 ≤ R.flatten.count q)
    (ht : (R.flatten ++ P).count q ≤ 2) :
    R.flatten.count q = 1 ∧ P.count q = 1 := by
  have hp := h.paid q hi
  have hb := h.branch q hi
  rw [List.count_append] at hp hb ht
  omega

#print axioms Normal.private

theorem charge_mono (h : ∀ i ∈ X ++ Y, L.count i ≤ T.count i) :
    charge X Y L ≤ charge X Y T := by
  unfold charge
  exact Nat.add_le_add (Nat.add_le_add_left (excess_mono (fun _ hi =>
    h _ (List.mem_append_left _ hi))) _) (excess_mono (fun _ hi => h _ (List.mem_append_right _ hi)))

#print axioms charge_mono

theorem charge_perm (h : L.Perm T) : charge X Y L = charge X Y T :=
  Nat.le_antisymm (charge_mono (fun _ _ => Nat.le_of_eq (h.count_eq _)))
    (charge_mono (fun _ _ => Nat.le_of_eq (h.symm.count_eq _)))

#print axioms charge_perm

theorem charge_erase (hq : q ∈ Y) :
    charge X Y L = charge X (Y.erase q) L + (L.count q - 2) := by
  unfold charge
  rw [excess_erase _ 2 hq]
  omega

#print axioms charge_erase

theorem charge_input (hq : q ∈ X) :
    charge X Y L = charge (X.erase q) Y L + 1 + L.count q := by
  unfold charge
  rw [excess_erase _ 0 hq, List.length_erase_of_mem hq]
  have := List.length_pos_of_mem hq
  omega

#print axioms charge_input

theorem charge_merge (hd : (X ++ Y).Nodup) (hq : q ∉ X ++ Y) (hp : p ∈ X ++ Y) :
    charge X Y (L.map (fun i => if i = q then p else i)) ≤
      charge X Y (q :: p :: L) + ((q :: p :: L).count q - 2) := by
  have hx : q ∉ X := fun hh => hq (List.mem_append_left _ hh)
  have hy : q ∉ Y := fun hh => hq (List.mem_append_right _ hh)
  obtain ⟨hn, hm, hs⟩ := List.nodup_append.mp hd
  have low {U : List Nat} (ha : q ∉ U) (hb : p ∉ U) (d : Nat) :
      excess (L.map (fun i => if i = q then p else i)) U d ≤ excess (q :: p :: L) U d := by
    apply excess_mono
    intro i hi
    have e : i ≠ p := fun e => hb (e ▸ hi)
    have f : i ≠ q := fun e => ha (e ▸ hi)
    rw [count_merge_ne e f]
    simp [Ne.symm e, Ne.symm f]
  unfold charge
  rcases List.mem_append.mp hp with hp | hp
  · have := excess_merge (P := L) (Nat.zero_le _) hn hx hp
    have := low hy (fun h => hs p hp p h rfl) 2
    omega
  · have := excess_merge (P := L) (Nat.le_refl _) hm hy hp
    have := low hx (fun h => hs p h p hp rfl) 0
    omega

#print axioms charge_merge

end KnuthNet
