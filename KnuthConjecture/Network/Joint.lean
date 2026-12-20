import KnuthConjecture.Network.Batch
import KnuthConjecture.Network.PortReduction

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {A X Y P U T Z Q B L W : List Nat} {R S I J : Rows}
variable {σ τ ρ : State145} {v w : Values} {a b : Int} {n d p i q : Nat}

def places (X : List Nat) (I : Rows) : List Nat :=
  I.flatten.filter (fun i => X.contains i)

def boundary (Z : List Nat) (I : Rows) : List Nat :=
  Z.filter (fun i => I.flatten.contains i)

theorem places.mem : i ∈ places X I ↔ i ∈ I.flatten ∧ i ∈ X := by
  simp only [places, List.mem_filter, List.contains_iff_mem]

#print axioms places.mem

theorem boundary.mem : i ∈ boundary Z I ↔ i ∈ Z ∧ i ∈ I.flatten := by
  simp [boundary]

#print axioms boundary.mem

def Discount (X : List Nat) (I : Rows) (d : Nat) : Prop :=
  d = 0 ∨ d = 1 ∧ (¬ (places X I).Nodup ∨
    ∃ a ∈ I, ∃ p ∈ a, p ∈ X ∧ ∃ q ∈ a, q ∈ X ∧ p ≠ q)

theorem Discount.one (hn : ∀ a ∈ I, a.Nodup) (ht : I.length < (places X I).length) :
    Discount X I 1 := .inr ⟨rfl, .inr (primary_pair hn ht)⟩

#print axioms Discount.one

/-- At the end of the primary phase it suffices to make the boundary fixed.
    This implication remains true on every smaller domain. -/
theorem Guess.primary_step (g : Guess Y U J v w) (h : Lin X Y (I ++ J) P)
    (hm : Minor Y I J U Z) (hi : Inst11 σ) (ha : Atoms σ w X) (hl : Lin X Z R Q)
    (hv : Holds σ.Dom w R) (hd : Discount X I d) :
    ∃ τ T S L, Step σ τ w X Z R Q T Z S L
      ((fees (places X I) (R.flatten ++ Q) : Int) - d) ∧
      ∀ D : Domain, (∀ x, D x → τ.Dom x) →
        (∀ i ∈ boundary Z I, Fixed D (wire w i)) → Holds D w I := by
  have hx (i) (hi : i ∈ places X I) := (places.mem.mp hi).2
  have split (i) (hi : i ∈ I.flatten) (hu : i ∉ U) :
      i ∈ places X I ∨ i ∈ boundary Z I := by
    have hc := h.rows i (by rw [List.flatten_append]; exact List.mem_append_left _ hi)
    rcases List.mem_append.mp hc with hi' | hi'
    · exact .inl (places.mem.mpr ⟨hi, hi'⟩)
    exact .inr (boundary.mem.mpr ⟨(List.mem_append.mp (hm.1.mem_iff.mp hi')).resolve_left hu, hi⟩)
  by_cases hs : d ≤ (if (places X I).Nodup then 0 else 1)
  · obtain ⟨τ, T, S, L, ht, hf⟩ := hl.singles hv hi ha hx
    refine ⟨_, _, _, _, ht.mono (by by_cases hn : (places X I).Nodup <;> simp [hn] at hs ⊢ <;> omega), ?_⟩
    intro D he hb
    apply g.temp_holds
    intro i hi hu
    rcases split i hi hu with hn | hn
    · exact (hf i hn).restrict he
    exact hb i hn
  rcases hd with hd | ⟨rfl, hd⟩
  · omega
  have nd : (places X I).Nodup := by split at hs <;> first | assumption | omega
  obtain ⟨a, hi', p, hp, hp', q, hq, hq', hne⟩ := hd.resolve_left (fun h => h nd)
  have ep : p ∈ places X I := places.mem.mpr ⟨List.mem_flatten.mpr ⟨a, hi', hp⟩, hp'⟩
  have eq : q ∈ places X I := places.mem.mpr ⟨List.mem_flatten.mpr ⟨a, hi', hq⟩, hq'⟩
  obtain ⟨τ, T, S, L, ht, he, hf⟩ := hl.paired hv hi ha hx nd ep eq hne
  refine ⟨_, _, _, _, ht.mono (by omega), ?_⟩
  intro D hD hb
  apply g.pair_holds nd hp' hq' hne ⟨a, hi', hp, hq⟩ _ (he.restrict hD)
  intro i hi hu hip hiq
  rcases split i hi hu with hn | hn
  · exact (hf i hn hip hiq).restrict hD
  exact hb i hn

#print axioms Guess.primary_step

theorem boundary_mult (hy0 : Y.Nodup) (hs : Isolates Y I q) (hm : Minor Y I J U Z) (hu : q ∈ U)
    (hi : i ∈ boundary Z I) (P : List Nat) :
    2 ≤ (places Z I ++ P).count i := by
  obtain ⟨hz, hf⟩ := boundary.mem.mp hi
  have hn : q ≠ i := fun e => (List.nodup_append.mp
    (hm.1.nodup_iff.mp hy0)).2.2 q hu i hz e
  have hy : i ∈ Y := hm.1.mem_iff.mpr (List.mem_append_right _ hz)
  rw [List.count_append, places, count_filter_keep (f := fun i => Z.contains i)
    (List.contains_iff_mem.mpr hz)]
  exact Nat.le_trans (hs.two hy hf hn) (Nat.le_add_right _ _)

#print axioms boundary_mult

def allowance (X : List Nat) (I J : Rows) (P Z : List Nat) (q d : Nat) : Int :=
  (places X I).length + ((privateInputs X (I ++ J) P I.flatten).length : Int) +
    (boundary Z I).length + 3 - d - I.length - ((I ++ J).flatten ++ P).count q

/-- Joint assignment of an entire isolating block, with an arbitrary choice
    of the deleted columns. Only the complement must be nonsingular. -/
theorem Lin.joint (h : Lin X Y (I ++ J) P) (hv : Holds σ.Dom v (I ++ J))
    (hi : Inst11 σ) (ha : Atoms σ v X) (hn : Normal Y (I ++ J) P)
    (hs : Isolates Y I q) (hm : Minor Y I J U Z) (hu : q ∈ U)
    (ih : TwoPort J.length) (hd : Discount X I d) :
    ∃ τ T W S B, Step σ τ v X Y (I ++ J) P T W S B (allowance X I J P Z q d) ∧
      ∀ i ∈ U, Fixed τ.Dom (wire v i) := by
  obtain ⟨w, hg, _, hw, _, he⟩ := h.prepare hv hm
  obtain ⟨hl, hc, hp, _⟩ := temp_split h hm
  have hw' := ha.guess he
  obtain ⟨τ, T, S, L, ht, hold⟩ := hg.primary_step h hm hi hw' hl hw hd
  obtain ⟨ρ, A, W, K, C, hk, hr, hf⟩ := ht.many ih hw' hl (by simp [rest])
    (fun i hi => boundary_mult h.square.cols hs hm hu hi _)
  have he' := hold _ hr.dom hf
  obtain ⟨hfix, B, hb⟩ := h.restore_price hv hm hg he' hk hn hs hu _ hc
  refine ⟨_, _, _, _, _, hb.mono ?_, hfix⟩
  unfold allowance fees places
  rw [hp]
  omega

#print axioms Lin.joint

theorem low_discount (h : Lin X Y (I ++ J) P) (hn : Normal Y (I ++ J) P)
    (hs : Isolates Y I q) (hq : q ∈ Y) (hp : 2 ≤ P.count q)
    (low : ∀ a ∈ I, directPrice X (I ++ J) P q a ≤ 4)
    (hm : Minor Y I J U Z) (hu : q ∈ U) :
    ∃ d, Discount X I d ∧ allowance X I J P Z q d ≤ 1 := by
  have hc : (places X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count h hs hm hu
  by_cases hd : 4 ≤ ((I ++ J).flatten ++ P).count q
  · obtain ⟨a, rfl, ha, hp', _, _⟩ := inverse_singleton h hn hs hq hp low hd
    refine ⟨0, .inl rfl, ?_⟩
    unfold allowance
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
      List.length_nil] at hc ⊢
    omega
  have hd' : ((I ++ J).flatten ++ P).count q = 3 := by
    have := List.count_pos_iff.mpr (h.square.det.mem hq)
    rw [List.count_append] at hd ⊢
    omega
  obtain ⟨_, hw, hl⟩ := inverse_width h hn hs hq hp low hd'
  by_cases ht : I.length < (places X I).length
  · exact ⟨1, Discount.one (fun a ha => hn.distinct a (List.mem_append_left _ ha)) ht,
      by unfold allowance; omega⟩
  exact ⟨0, .inl rfl, by unfold allowance; omega⟩

#print axioms low_discount

/-- Two outgoing positions suffice for a fixed value at an extra price of one,
    including the codimension allowance. Recursive calls use fewer equations. -/
theorem two_port (n : Nat) : TwoPort n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply twoPort_of_low
    intro σ v X Y P I J q hi ha h hv hlen hn hs hq hp low
    obtain ⟨U, Z, hm, hu⟩ := hs.minor h.square hq
    have hj : J.length < n := by
      have := List.length_pos_of_mem hu
      rw [hm.2.1] at this
      rw [List.length_append] at hlen
      omega
    obtain ⟨d, hd, he⟩ := low_discount h hn hs hq hp low hm hu
    obtain ⟨τ, T, W, S, B, ht, hf⟩ := h.joint hv hi ha hn hs hm hu (ih J.length hj) hd
    exact ⟨_, _, _, _, _, ht.mono he, hf q hu⟩

#print axioms two_port

end KnuthNet
