import KnuthConjecture.LowerBound.Drop
import KnuthConjecture.LowerBound.GatePay
import KnuthConjecture.LowerBound.RootsPay
import KnuthConjecture.LowerBound.Sweep

namespace X11
set_option autoImplicit false
variable {σ : State145} {b : Bool} {A E T L R : List Pin} {n N : Nat}
  {x y t : Pin} {z : S}

theorem moveTwo (x y : Pin) (A E : List Pin) :
    (x :: y :: (A ++ E)).Perm (A ++ x :: y :: E) :=
  (List.perm_middle.symm.cons x).trans List.perm_middle.symm

theorem multi (hi : Inst11 σ) (oh : One N) (h : Peel σ b T n) (hn : n ≤ N)
    (p : (A ++ E).Perm T) : Pay σ (vals A) (vals E) n (debt A) := by
  induction h generalizing A E with
  | base hr => exact Roots.pay hi (hr.reorder p)
  | @gate U V _ m a c w _ hs hg _ _ _ hp hl ih =>
    obtain ⟨K, B, F, R, pa, pe, pv, pu⟩ := splitFront (p.trans hp)
    have e := ih (by omega) ((moveTwo a c B R).symm.trans (pu.symm.cons c |>.cons a))
    have g := hg.reorder pv
    by_cases hk : K = []
    · subst K
      simp only [List.nil_append] at pa pv g
      have hf : F ≠ [] := fun he => hl (pv.trans (by rw [he])).eq_nil
      exact payPins (Pay.pass e hs g hf) pa pe (by rw [debtPerm pa]; omega)
    · apply payPins (Pay.repeatGate oh hn e hs g hk) pa pe
      rw [debtPerm pa]
      split <;> omega

theorem flatPair (hi : Inst11 σ) (h : Peel σ b T n) (hs : Sum σ x.val y.val z)
    (hf : ∀ t ∈ x :: y :: A, t.gate = false) (p : (x :: y :: (A ++ E)).Perm T) :
    Pay σ (z :: vals A) (vals E) n (debt (x :: y :: A) - 1) := by
  induction h generalizing E with
  | base hr => exact Roots.pair hi (hr.reorder p) hs
  | @gate U V _ m a c w _ hw hg _ _ _ hp hl ih =>
    obtain ⟨K, B, F, R, pa, pe, pv, pu⟩ :=
      splitFront (A := x :: y :: A) (E := E) (p.trans hp)
    have hk : K = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have e := hf _ (pa.mem_iff.mpr (List.mem_append_left _ ht))
      have := (hg t (pv.mem_iff.mpr (List.mem_append_left _ ht))).2.2
      rw [e] at this
      contradiction
    subst K
    simp only [List.nil_append] at pa pv
    have q := ((moveTwo a c (x :: y :: A) R).symm.trans
      (((pa.append_right R).trans pu.symm).cons c |>.cons a))
    have e := ih (E := a :: c :: R) q
    exact payChange (Pay.pass e hw hg hl) .rfl
      ((pe.trans (pv.symm.append_right R)).map Pin.val) (Int.le_refl _)

theorem asOutput (hs : Sum σ x.val y.val z) (hg : Group σ (t :: L) z true) :
    Sum σ x.val y.val t.val ∧ Group σ (t :: L) t.val true := by
  obtain ⟨a, ha⟩ := (hg t (.head _)).1
  obtain ⟨c, hc⟩ := hs
  refine ⟨⟨xor c a, fun v hv => by rw [ha v hv, hc v hv, Bool.xor_assoc]⟩, ?_⟩
  intro u hu
  obtain ⟨⟨d, hd⟩, e⟩ := hg u hu
  exact ⟨⟨xor a d, fun v hv => by
    rw [hd v hv, ha v hv, Bool.xor_assoc, ← Bool.xor_assoc a a, Bool.xor_self,
      Bool.false_xor]⟩, e⟩

def Result (σ : State145) (b : Bool) (A E : List Pin) (n : Nat) : Prop :=
  Pay σ (vals A) (vals E) n (debt A - 1) ∨
    (b = false ∧ Hole σ (vals A) (vals E) n)

theorem Result.perm {B F : List Pin} (h : Result σ b A E n) (pa : B.Perm A) (pe : F.Perm E) :
    Result σ b B F n := by
  rcases h with hp | ⟨hb, hh⟩
  · exact .inl (payPins hp pa pe (by rw [debtPerm pa]; omega))
  · exact .inr ⟨hb, hh.perm (pa.map _) (pe.map _)⟩

theorem Result.pass (h : Result σ b A (x :: y :: E) n) (hs : Sum σ x.val y.val z)
    (hg : Group σ L z true) (hl : L ≠ []) : Result σ b A (L ++ E) (n+1) := by
  rcases h with hp | ⟨hb, hh⟩
  · exact .inl (Pay.pass hp hs hg hl)
  · right
    rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
    exact ⟨hb, hh.pass hs (groupPhase hg (List.Subset.refl _))⟩

theorem grow (hi : Inst11 σ) (h : Peel σ b (x :: y :: (A ++ E)) n)
    (hs : Sum σ x.val y.val t.val) (hg : Group σ (t :: L) t.val true)
    (hb : b = true → x.single = false ∧ y.single = false)
    (ih : (∃ u ∈ x :: y :: A, u.gate = true) → Result σ b (x :: y :: A) E n) :
    Result σ b (t :: A) (L ++ E) (n+1) := by
  have ph := groupPhase hg (L := L) (fun _ hu => List.mem_cons_of_mem _ hu)
  by_cases both : x.single = false ∧ y.single = false
  · by_cases he : ∃ u ∈ x :: y :: A, u.gate = true
    · rcases ih he with hp | ⟨eb, ho⟩
      · exact .inl (payExpand (paySum hp hs) both.1 both.2 hg)
      · right
        rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
        exact ⟨eb, ho.up hs ph⟩
    · have hf : ∀ u ∈ x :: y :: A, u.gate = false :=
        fun u hu => Bool.eq_false_iff.mpr fun eq => he ⟨u, hu, eq⟩
      exact .inl (payExpand (flatPair hi h hs hf .rfl) both.1 both.2 hg)
  · right
    refine ⟨Bool.eq_false_iff.mpr (fun e => both (hb e)), ?_⟩
    rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
    have aux (a c : Pin) (hp : Peel σ b (a :: c :: (A ++ E)) n) (ha : a.single = true) :
        Hole σ (t.val :: vals A) (vals L ++ vals E) (n+1) := by
      obtain ⟨hn, hd⟩ := Peel.drop (A := [a]) (E := c :: (A ++ E)) hp (by simpa using ha)
      apply startHole hn _ ph
      apply hd.incl
      simp only [vals, List.map_cons, List.map_append, List.mem_cons, List.mem_append]
      grind
    by_cases ha : x.single = true
    · exact aux x y h ha
    · exact aux y x (h.reorder (.swap _ _ _)) (by grind)

theorem totalZero (he : ∀ u ∈ E, u.paths = 0) : total E = 0 := by
  induction E with
  | nil => rfl
  | cons u E ih =>
    change u.paths + total E = 0
    rw [he u (.head _), ih (fun w e => he _ (.tail _ e))]

set_option maxHeartbeats 600000 in

theorem tree (hi : Inst11 σ) (oh : One N) (h : Peel σ b T n) (hn : n ≤ N)
    (p : (A ++ E).Perm T) (ha : ∀ u ∈ A, u.paths = 1) (he : ∀ u ∈ E, u.paths = 0)
    (hw : ∃ u ∈ A, u.gate = true) : Result σ b A E n := by
  induction h generalizing A E with
  | base hr =>
    obtain ⟨u, hu, eq⟩ := hw
    have := hr.input u (p.mem_iff.mp (List.mem_append_left _ hu))
    rw [eq] at this
    contradiction
  | @gate U V _ m a c w h0 hs hg hx hy hb hp hl ih =>
    obtain ⟨K, B, F, R, pa, pe, pv, pu⟩ := splitFront (p.trans hp)
    have g := hg.reorder pv
    have hB : ∀ u ∈ B, u.paths = 1 :=
      fun u hu => ha _ (pa.mem_iff.mpr (List.mem_append_right K hu))
    have hR : ∀ u ∈ R, u.paths = 0 :=
      fun u hu => he _ (pe.mem_iff.mpr (List.mem_append_right F hu))
    have hF : ∀ u ∈ F, u.paths = 0 :=
      fun u hu => he _ (pe.mem_iff.mpr (List.mem_append_left R hu))
    have eq : total V = total (K ++ F) := (pv.map Pin.paths).sum_nat
    have q := pu.symm.cons c |>.cons a
    have q' := (moveTwo a c B R).symm.trans q
    apply Result.perm _ pa pe
    match K with
    | [] =>
      simp only [List.nil_append] at pa pv g eq ⊢
      have h0' := (eq.trans (totalZero hF))
      have hz : ∀ u ∈ a :: c :: R, u.paths = 0 := by
        intro u e
        rcases List.mem_cons.mp e with rfl | e
        · exact hx.trans h0'
        rcases List.mem_cons.mp e with rfl | e
        · exact hy.trans h0'
        exact hR _ e
      obtain ⟨u, hu, eu⟩ := hw
      have r := ih (by omega) q' hB hz ⟨u, pa.mem_iff.mp hu, eu⟩
      exact r.pass hs g (fun e => hl (pv.trans (by rw [e])).eq_nil)
    | [u] =>
      have hu := ha u (pa.mem_iff.mpr (by simp))
      change total V = u.paths + total F at eq
      rw [hu, totalZero hF] at eq
      have hz : ∀ v ∈ a :: c :: B, v.paths = 1 := by
        intro v e
        rcases List.mem_cons.mp e with rfl | e
        · exact hx.trans eq
        rcases List.mem_cons.mp e with rfl | e
        · exact hy.trans eq
        exact hB _ e
      obtain ⟨hs', hg'⟩ := asOutput hs (t := u) (L := F) g
      exact grow hi (h0.reorder q) hs' hg' (fun e => hb e eq)
        (fun w => ih (by omega) q hz hR w)
    | u :: v :: W =>
      have r := multi hi oh h0 (by omega) q'
      have res := Pay.repeatGate (K := u :: v :: W) (L := F) oh hn r hs g (by simp)
      exact .inl (by simpa using res)

end X11
