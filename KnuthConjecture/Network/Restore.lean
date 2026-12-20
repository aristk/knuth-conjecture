import KnuthConjecture.Network.Move

set_option autoImplicit false

/-!
# Temporary ports and restoration

The temporary ports are placed first. Removing their images after
the recursive step can only lower the charge. The phase correction
is proved on the entire final domain, including the case where
only the parity of the primary positions of a row is fixed.
-/

namespace KnuthNet

open KnuthMatrix

variable {X Y P T Z Q U W L : List Nat} {R I J S : Rows} {v w : Values} {D E : Domain}

theorem Routes.tail (h : Routes D v w (L ++ P) Q) :
    ∃ B, List.Sublist B Q ∧ Routes D v w P B := by
  obtain ⟨f, rfl, hf⟩ := h
  rw [List.filterMap_append]
  exact ⟨_, List.sublist_append_right _ _, f, rfl,
    fun i hi => hf i (List.mem_append_right _ hi)⟩

#print axioms Routes.tail

theorem Routes.phase (hs : ∀ i, Same D (wire v i) (wire w i)) (P : List Nat) :
    Routes D v w P P :=
  ⟨some, List.filterMap_some.symm, fun i _ => hs i⟩

#print axioms Routes.phase

theorem Lin.fewer_ports (h : Lin X Y R P) (hs : Q.Sublist P) :
    Lin X Y R Q ∧ cost X Y R Q ≤ cost X Y R P :=
  ⟨⟨h.names, h.rows, fun i hi => h.ports i (hs.subset hi), h.square⟩,
    charge_mono (fun i _ => (hs.append_left R.flatten).count_le i)⟩

#print axioms Lin.fewer_ports

def rest (J : Rows) (U : List Nat) : Rows :=
  J.map (fun r => r.filter (fun i => !U.contains i))

def temp (I : Rows) (P U : List Nat) : List Nat :=
  (I.flatten ++ P).filter (fun i => !U.contains i)

theorem Guess.remaining (g : Guess Y U J v w) (hv : Holds D v (I ++ J)) :
    Holds D w (rest J U) :=
  (g.holds (hv.subset fun _ ht => List.mem_append_right I ht)).drop
    fun i hi => ⟨false, fun x _ => g.zero i hi x⟩

#print axioms Guess.remaining

theorem Lin.prepare (h : Lin X Y (I ++ J) P) (hv : Holds D v (I ++ J))
    (hm : Minor Y I J U Z) :
    ∃ w, Guess Y U J v w ∧ Lin X Z (rest J U) (temp I P U) ∧
      Holds D w (rest J U) ∧
      cost X Z (rest J U) (temp I P U) + excess ((I ++ J).flatten ++ P) U 2 =
        cost X Y (I ++ J) P ∧ ∀ i ∈ X, ∀ x, w x i = v x i := by
  obtain ⟨w, hw⟩ := guess_exists h.square hm v
  obtain ⟨hl, hc⟩ := h.temporary hm
  exact ⟨w, hw, hl, hw.remaining hv, hc, fun _ hi => hw.off _ (h.avoid hi)⟩

#print axioms Lin.prepare

theorem Lin.restore (h : Lin X Y (I ++ J) P) (hv : Holds D v (I ++ J))
    (hm : Minor Y I J U Z) (hg : Guess Y U J v w) (hi : Holds D w I)
    (ht : Move D w X Z (rest J U) (temp I P U) T W S Q) :
    (∀ i ∈ U, Fixed D (wire v i)) ∧ ∃ B, Move D v X Y (I ++ J) P T W S B ∧
      cost T W S B ≤ cost T W S Q := by
  obtain ⟨hs, hc⟩ := hg.correct h.square hv hi
  have hr := ht.route
  rw [temp, List.filter_append] at hr
  obtain ⟨B, hb, hq⟩ := hr.tail
  have hp : Routes D v v P (P.filter (fun i => !U.contains i)) := by
    apply Routes.filter
    intro i _ he
    exact hc i (by simpa using he)
  have he := (hp.trans (Routes.phase hs _)).trans hq
  obtain ⟨hl, hle⟩ := ht.lin.fewer_ports hb
  exact ⟨hc, B, ⟨hl, ht.holds.congr (fun i _ => hs i), ht.inputs,
    fun i hi => hm.1.mem_iff.mpr (List.mem_append_right _ (ht.names i hi)),
    he.trans (Routes.phase (fun i => (hs i).symm) B)⟩, hle⟩

#print axioms Lin.restore

theorem Guess.temp_holds (g : Guess Y U J v w)
    (hp : ∀ i ∈ I.flatten, i ∉ U → Fixed D (wire w i)) : Holds D w I := by
  intro r hr
  apply Fixed.parity
  intro i hi
  by_cases hu : i ∈ U
  · exact ⟨false, fun x _ => g.zero i hu x⟩
  exact hp i (List.mem_flatten.mpr ⟨r, hr, hi⟩) hu

#print axioms Guess.temp_holds

theorem Lin.restore_bound (h : Lin X Y (I ++ J) P) (hv : Holds D v (I ++ J))
    (hn : Normal Y (I ++ J) P) {q : Nat} (hi : Isolates Y I q)
    (hm : Minor Y I J U Z) (hu : q ∈ U) (hg : Guess Y U J v w)
    (he : Holds D w I) (ht : Move D w X Z (rest J U) (temp I P U) T W S Q)
    {k l : Nat} (hk : cost T W S Q + k ≤ cost X Z (rest J U) (temp I P U) + l) :
    Fixed D (wire v q) ∧ ∃ B, Move D v X Y (I ++ J) P T W S B ∧
      cost T W S B + k + I.length + ((I ++ J).flatten ++ P).count q ≤
        cost X Y (I ++ J) P + l + 3 := by
  obtain ⟨hf, B, hb, hc⟩ := h.restore hv hm hg he ht
  have ha := block_price hi hu hm h.square hn
  have ht' : cost X Z (rest J U) (temp I P U) + excess ((I ++ J).flatten ++ P) U 2 =
      cost X Y (I ++ J) P := (h.temporary hm).2
  exact ⟨hf q hu, B, hb, by omega⟩

#print axioms Lin.restore_bound

end KnuthNet

namespace KnuthNet

open KnuthMatrix

/-- Savings from the pivot row, the occurrences of q outside that row,
and the inputs used only by the pivot row. -/
def directPrice (X : List Nat) (R : Rows) (P : List Nat) (q : Nat) (a : Row) : Nat :=
  (a.length - 2) + ((R.flatten ++ P).count q - a.count q) + (privateInputs X R P a).length

#print axioms directPrice

variable {X Y P : List Nat} {R S I J : Rows} {q : Nat} {a : Row} {D : Domain} {v : Values}

theorem Normal.perm (hn : Normal Y R P) (hs : R.Perm S) : Normal Y S P := by
  refine ⟨fun r hr => hn.distinct r (hs.mem_iff.mpr hr),
    fun r hr => hn.wide r (hs.mem_iff.mpr hr), ?_, ?_⟩
  · intro i hi
    rw [← (hs.flatten.append_right P).count_eq]
    exact hn.paid i hi
  · intro i hi
    rw [← hs.flatten.count_eq, ← (hs.flatten.append_right P).count_eq]
    exact hn.branch i hi

#print axioms Normal.perm

theorem directPrice.front (hs : R.Perm (a :: S)) :
    directPrice X R P q a =
      (a.length - 2) + (S.flatten ++ P).count q + (privateInputs X (a :: S) P a).length := by
  have hm : privateInputs X R P a = privateInputs X (a :: S) P a := by
    unfold privateInputs
    simp only [(hs.flatten.append_right P).count_eq]
  unfold directPrice
  rw [hm, (hs.flatten.append_right P).count_eq, List.flatten_cons, List.append_assoc,
    List.count_append, Nat.add_sub_cancel_left]

#print axioms directPrice.front

/-- Any row in a sum isolating the fixed coordinate is an admissible pivot. -/
theorem Lin.pivot_move (h : Lin X Y R P) (hn : Normal Y R P) (hv : Holds D v R)
    (hq : q ∈ Y) (hf : Fixed D (wire v q)) (hp : R.Perm (I ++ J))
    (hi : Isolates Y I q) (ha : a ∈ I) :
    ∃ T S Q, Move D v X Y R P T (Y.erase q) S Q ∧
      cost T (Y.erase q) S Q + directPrice X R P q a = cost X Y R P := by
  have hm : a ∈ R := hp.mem_iff.mpr (List.mem_append_left _ ha)
  have hs := List.perm_cons_erase hm
  have hfront := (Simplifies.refl h hv).perm hs
  have hsq := h.square.pivot_erase hq hp hi ha
  obtain ⟨T, ht, hl, hc⟩ := hfront.lin.direct_private (hn.perm hs) hq hsq
  have htail : Holds D v (R.erase a) :=
    hfront.holds.subset (fun _ hr => List.mem_cons_of_mem _ hr)
  refine ⟨T, _, _, ⟨hl, htail.fix hf, fun _ hu => ht.subset hu,
    fun _ hu => List.mem_of_mem_erase hu, Routes.fix hf P⟩, ?_⟩
  have he : cost X Y R P = cost X Y (a :: R.erase a) P :=
    charge_perm (hs.flatten.append_right P)
  rw [he, directPrice.front hs]
  simpa only [Nat.add_assoc] using hc

#print axioms Lin.pivot_move

end KnuthNet
