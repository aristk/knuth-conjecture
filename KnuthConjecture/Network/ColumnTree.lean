import KnuthConjecture.Network.Visible

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

/-- Every repeated column of a row needs a different second row. -/
theorem NoPair.row_bound {Y : List Nat} {R : Rows}
    (hp : NoPair R) (hd : R.Nodup) (hn : ∀ a ∈ R, a.Nodup)
    (hm : ∀ q ∈ Y, 2 ≤ R.flatten.count q) {a : Row} (ha : a ∈ R) :
    (a.filter Y.contains).length ≤ (R.erase a).length := by
  let F := a.filter Y.contains
  have hex (i : Nat) : ∃ b : Row, i ∈ F → b ∈ R.erase a ∧ i ∈ b := by
    by_cases hi : i ∈ F
    · obtain ⟨hia, hiy⟩ := List.mem_filter.mp hi
      have h := hm i (List.contains_iff_mem.mp hiy)
      rw [(List.perm_cons_erase ha).flatten.count_eq, List.flatten_cons, List.count_append,
        count_once (hn _ ha) hia] at h
      have hm' : i ∈ (R.erase a).flatten := List.count_pos_iff.mp (by omega)
      obtain ⟨b, hb, hi'⟩ := List.mem_flatten.mp hm'
      exact ⟨b, fun _ => ⟨hb, hi'⟩⟩
    exact ⟨[], fun h => (hi h).elim⟩
  let f := fun i => Classical.choose (hex i)
  have hf (i) (hi : i ∈ F) : f i ∈ R.erase a ∧ i ∈ f i := Classical.choose_spec (hex i) hi
  have hnd : (F.map f).Nodup := by
    apply nodup_map_on_gen145 f _ ((hn _ ha).filter _)
    intro i hi j hj he
    obtain ⟨hba, hb⟩ := (List.Nodup.mem_erase_iff hd).mp (hf i hi).1
    exact hp a ha (f i) hb (Ne.symm hba) i (List.mem_filter.mp hi).1 (hf i hi).2
      j (List.mem_filter.mp hj).1 (he.symm ▸ (hf j hj).2)
  have hle := nodup_length_le_gen145 _ (R.erase a) hnd (by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact (hf i hi).1)
  simpa only [List.length_map] using hle

#print axioms NoPair.row_bound

private theorem positions_le_two {R : Rows} {f : Nat → Bool}
    (h : ∀ a ∈ R, (a.filter f).length ≤ 2) :
    (R.flatten.filter f).length ≤ 2 * R.length := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons a S ih =>
    have := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have := h a List.mem_cons_self
    rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons]
    omega

#print axioms positions_le_two

/-- A nonempty normalized square system with at most three excess
    auxiliary uses has a column occurring in just one equation. -/
theorem single_column {Y : List Nat} {R : Rows} {P : List Nat} (hs : Square Y R)
    (hn : Normal Y R P) (hp : NoPair R) (he : excess (R.flatten ++ P) Y 2 ≤ 3) (hy : Y ≠ []) :
    ∃ q ∈ Y, R.flatten.count q = 1 := by
  apply Classical.byContradiction
  intro hbad
  have hm (q) (hq : q ∈ Y) : 2 ≤ R.flatten.count q := by
    have := List.count_pos_iff.mpr (hs.det.mem hq)
    have hne : R.flatten.count q ≠ 1 := fun e => hbad ⟨q, hq, e⟩
    omega
  have hlen : R.length ≤ 3 := by
    have h2 := excess_count _ _ 2 hn.paid
    have h3 := excess_count (R.flatten ++ P) Y 3 (fun q hq => hn.branch q hq (hm q hq))
    rw [hs.size]
    omega
  let z : Bits := Y.contains
  have hr (a) (ha : a ∈ R) : (a.filter z).length ≤ 2 := by
    have h := hp.row_bound hs.rows hn.distinct hm ha
    rw [List.length_erase_of_mem ha] at h
    exact Nat.le_trans h (by omega)
  have hsum : 2 * R.length ≤ (R.flatten.filter z).length := by
    have hcov : ∀ i ∈ R.flatten.filter z, i ∈ Y :=
      fun i hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2
    have h2 (q) (hq : q ∈ Y) : 2 ≤ (R.flatten.filter z).count q := by
      have heq : z q = true := List.contains_iff_mem.mpr hq
      rw [count_filter_keep heq]
      exact hm q hq
    rw [← count_over_names hs.cols hcov, excess_count _ _ 2 h2, hs.size]
    exact Nat.le_add_right _ _
  have hzero (a) (ha : a ∈ R) : parityOver a z = false := by
    have hrest := positions_le_two (R := R.erase a) (f := z)
      (fun r h => hr r (List.mem_of_mem_erase h))
    rw [List.length_erase_of_mem ha] at hrest
    have heq := ((List.perm_cons_erase ha).flatten.filter z).length_eq
    rw [List.flatten_cons, List.filter_append, List.length_append] at heq
    have := List.length_pos_of_mem ha
    have := hr a ha
    rw [parityOver_filter145, show (a.filter z).length = 2 by omega]
    rfl
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil Y hy
  have hq' := hs.det z (fun i hi => by simp [z, hi]) hzero q
  simp [z, hq] at hq'

#print axioms single_column

end KnuthNet

namespace KnuthNet

open KnuthMatrix

private theorem prepend_xor {D : Domain} {G : Program} {v : Values} {a b q : Nat}
    (h : Sound D v G) (he : Same D (wire v q) (fun x => xor (v x a) (v x b))) :
    Sound D v (⟨q, a, b, false⟩ :: G) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact he
  exact h g hg

#print axioms prepend_xor

/-- Realize a parity by a binary XOR tree with fresh intermediate names.
    All existing values and the multiplicities of the old leaves are tracked. -/
theorem Chain.prepend_parity {D : Domain} {G : Program} {o q : Nat} {U L : List Nat}
    {v : Values} (hc : Chain (q :: U) G o) (hs : Sound D v G) (hq : q ∉ U)
    (hl : ∀ i ∈ L, i ∈ U) (hw : 2 ≤ L.length) (he : Same D (wire v q) (par v L)) :
    ∃ H w, Chain U H o ∧ Sound D w H ∧ H.length + 1 = G.length + L.length ∧
      (∀ x i, i ∈ (q :: U) ++ ids G → w x i = v x i) ∧
      (∀ i ∈ U, (refs H o).count i = (refs G o).count i + L.count i) ∧
      H.filter Box.conj = G.filter Box.conj ∧
      (Live G o → q ∈ refs G o → Live H o) := by
  match L with
  | [] | [_] => simp at hw
  | a :: b :: L =>
    have ha := hl a List.mem_cons_self
    have hb := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases hL : L = []
    · subst L
      refine ⟨⟨q, a, b, false⟩ :: G, v, ⟨ha, hb, hq, hc⟩, prepend_xor hs ?_, rfl,
        fun _ _ _ => rfl, ?_, rfl, ?_⟩
      · exact he.trans (Same.of_eq (fun x _ => by simp [par, parityOver]))
      · intro i _
        simp only [refs, List.count_cons, List.count_nil]
        omega
      intro live mem g hg
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp hg with rfl | hg
      · exact mem
      exact live _ hg
    obtain ⟨t, ht⟩ := fresh_bound ((q :: U) ++ ids G)
    have hn (i) (hi : i ∈ (q :: U) ++ ids G) : i ≠ t := Nat.ne_of_lt (ht i hi)
    have tq : q ≠ t := hn _ (List.mem_append_left _ List.mem_cons_self)
    have tu : t ∉ U := fun hi =>
      hn _ (List.mem_append_left _ (List.mem_cons_of_mem q hi)) rfl
    have emb (i) (hi : i ∈ q :: U) : i ∈ q :: t :: U := by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
    have hc' : Chain (q :: t :: U) G o := by
      apply hc.change (fun i _ => emb i)
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hc.sep List.mem_cons_self
      rcases List.mem_cons.mp hi with rfl | hi
      · exact fun hg => hn _ (List.mem_append_right _ hg) rfl
      exact hc.sep (List.mem_cons_of_mem _ hi)
    let u := extend v t (fun x => xor (v x a) (v x b))
    have keep (i) (hi : i ∈ (q :: U) ++ ids G) : wire u i = wire v i := by
      funext x
      exact ite_eq_right (hn i hi)
    have hs' : Sound D u G := by
      intro g hg
      obtain ⟨hg1, hg2⟩ := box_refs hg o
      unfold Box.ok
      rw [keep _ (hc.cover _ hg1), keep _ (hc.cover _ hg2),
        keep _ (List.mem_append_right _ (mem_ids.mpr ⟨g, hg, rfl⟩))]
      exact hs _ hg
    have hsub (i) (hi : i ∈ L) := hl i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
    have hl' : ∀ i ∈ t :: L, i ∈ t :: U := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (hsub _ hi)
    have he' : Same D (wire u q) (par u (t :: L)) := by
      rw [keep q (List.mem_append_left _ List.mem_cons_self)]
      apply he.trans
      apply Same.of_eq
      intro x _
      change xor (v x a) (xor (v x b) (parityOver L (v x))) =
        xor (u x t) (parityOver L (u x))
      rw [← Bool.xor_assoc, show u x t = xor (v x a) (v x b) from ite_eq_left rfl]
      exact congrArg _ (par_congr (fun i hi =>
        (congrFun (keep i (List.mem_append_left _ (List.mem_cons_of_mem _ (hsub i hi)))) x).symm))
    have hw' : 2 ≤ (t :: L).length := by simp; exact List.length_pos_iff.mpr hL
    obtain ⟨H, w, hchain, hsound, hlen, hkeep, hcount, hgate, hlive⟩ :=
      hc'.prepend_parity hs' (by simp [tq, hq]) hl' hw' he'
    have old (x i) (hi : i ∈ (q :: U) ++ ids G) : w x i = v x i := by
      refine (hkeep x i ?_).trans (congrFun (keep i hi) x)
      rcases List.mem_append.mp hi with hi | hi
      · exact List.mem_append_left _ (emb i hi)
      exact List.mem_append_right _ hi
    refine ⟨⟨t, a, b, false⟩ :: H, w, ⟨ha, hb, tu, hchain⟩, prepend_xor hsound ?_,
      by simp only [List.length_cons] at hlen ⊢; omega, old, ?_, hgate, ?_⟩
    · apply Same.of_eq
      intro x _
      unfold wire
      rw [old x a (List.mem_append_left _ (List.mem_cons_of_mem _ ha)),
        old x b (List.mem_append_left _ (List.mem_cons_of_mem _ hb)),
        hkeep x t (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))]
      exact ite_eq_left rfl
    · intro i hi
      have ti : t ≠ i := fun e => tu (e ▸ hi)
      have hm := hcount i (List.mem_cons_of_mem _ hi)
      simp only [refs, List.count_cons, beq_iff_eq, ite_eq_right ti] at hm ⊢
      omega
    intro live mem g hg
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp hg with rfl | hg
    · have step := hcount t List.mem_cons_self
      have := List.count_pos_iff.mpr (List.mem_cons_self : t ∈ t :: L)
      exact List.count_pos_iff.mp (by omega : 0 < (refs H o).count t)
    exact hlive live mem g hg
termination_by L.length
decreasing_by simp

#print axioms Chain.prepend_parity

end KnuthNet
