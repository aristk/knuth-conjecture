import KnuthConjecture.LowerBound.Tree

namespace X11
set_option autoImplicit false
variable {σ τ : State145} {b : Bool} {A E T L : List Pin} {n N : Nat}
  {x y t : Pin} {z : S}

theorem insertAlias {u v : S} (hs : Sum τ u v z) (hz : Fixed τ z) :
    Insert τ [v] u [] 0 := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨a, ha⟩ := sumBack hs
  intro G m h hv
  apply h.copy
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · refine .inr ⟨v, hv _ (.head _), xor c a, fun p hp => ?_⟩
    simp only [ha p hp, hc p hp, Bool.xor_comm c (v p), Bool.xor_assoc]
  · exact .inr ⟨w, hw, phaseId _ _⟩

theorem Hole.close {u v : S} {R : List S} (h : Hole σ [u,v] R n)
    (ht : Sub σ τ) (hs : Sum σ u v z) (hz : Fixed τ z) :
    Supply τ R (n-2) := by
  obtain ⟨_, w, B, hp, ho⟩ := h
  have e : Sum τ u v z := phaseSub ht hs
  have i : Insert τ B w [] 0 := by
    have := hp.mem_iff.mpr (.head _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · have eq := List.Perm.cons_inv hp
      intro G m h hg
      exact insertAlias e hz h (fun w hw => hg w (eq.mem_iff.mp hw))
    · have eq := List.Perm.cons_inv ((List.Perm.swap _ _ _).trans hp)
      intro G m h hg
      exact insertAlias (sumSwap e) hz h (fun w hw => hg w (eq.mem_iff.mp hw))
  exact (ho ht i).incl (fun _ hu => List.mem_append_right _ hu)

theorem direct (hi : Inst11 σ) (h : Peel σ b (x :: y :: E) n) (hs : Sum σ x.val y.val z)
    (hd : (x.single = true ∧ y.single = true) ∨ Hole σ [x.val,y.val] (vals E) n) :
    Pay σ [z] (vals E) (n+1) 3 := by
  obtain ⟨l, hl, a, ha⟩ := h.aff (.head _)
  obtain ⟨r, hr, c, hc⟩ := h.aff (.tail _ (.head _))
  have az : ∃ f, BoolLinearForm f ∧ Same σ z f := by
    obtain ⟨d, he⟩ := hs
    refine ⟨fun v => xor (l v) (r v), ⟨?_, ?_⟩, xor (xor a c) d, ?_⟩
    · rw [hl.zero, hr.zero, Bool.xor_self]
    · intro u v
      simp only [hl.map_xor, hr.map_xor, Bool.xor_assoc, Bool.xor_left_comm]
    · intro v hv
      simp only [he v hv, ha v hv, hc v hv, Bool.xor_assoc, Bool.xor_left_comm]
  obtain ⟨τ, ht, hz, he⟩ := parityFix hi az
  obtain ⟨hn, hu⟩ : 2 ≤ n ∧ Supply τ (vals E) (n-2) := by
    rcases hd with ⟨h1, h2⟩ | ho
    · obtain ⟨hn, hd⟩ := Peel.drop (A := [x,y]) (E := E) h (by simp [h1, h2])
      exact ⟨hn, hd.sub ht⟩
    · exact ⟨ho.1, ho.close ht hs hz⟩
  refine ⟨τ, ht, by simpa using hz, n-2, by omega, hu, ?_⟩
  have bound (U : List S) : mass τ U ≤ U.length := by
    induction U with
    | nil => exact Nat.zero_le _
    | cons u U ih =>
      change wt τ u + mass τ U ≤ U.length + 1
      unfold wt
      split <;> omega
  have := bound (vals E)
  omega

theorem root (hi : Inst11 σ) (oh : One N) (h : Peel σ b (x :: y :: E) n) (hn : n ≤ N)
    (hs : Sum σ x.val y.val z) (he : ∀ u ∈ E, u.paths = 0)
    (hx : x.paths = 1) (hy : y.paths = 1)
    (hb : b = true → x.single = false ∧ y.single = false) :
    Pay σ [z] (vals E) (n+1) (if b then 2 else 3) := by
  by_cases hd : x.single = true ∧ y.single = true
  · have eb := Bool.eq_false_iff.mpr (fun e => Bool.noConfusion (hd.1.symm.trans (hb e).1))
    rw [eb]
    exact direct hi h hs (.inl hd)
  have step : Pay σ [z] (vals E) n (debt [x,y] - 1) ∨
      (b = false ∧ Hole σ [x.val,y.val] (vals E) n) := by
    by_cases hw : ∃ u ∈ [x,y], u.gate = true
    · rcases tree (A := [x,y]) (E := E) hi oh h hn .rfl (by simp [hx, hy]) he hw with
        hp | hh
      · exact .inl (paySum (A := []) hp hs)
      · exact .inr hh
    · have hf : ∀ u ∈ [x,y], u.gate = false :=
        fun u hu => Bool.eq_false_iff.mpr fun eq => hw ⟨u, hu, eq⟩
      exact .inl (flatPair (A := []) hi h hs hf .rfl)
  rcases step with ⟨τ, ht, hf, m, hm, hc, hp⟩ | ⟨eb, ho⟩
  · refine ⟨τ, ht, hf, m, by omega, hc, ?_⟩
    have e : debt [x,y] - 1 ≤ 1 + (if b then 2 else 3 : Int) := by
      by_cases e : b = true
      · simp [debt, e, (hb e).1, (hb e).2]
      · simp only [debt, List.filter_cons, List.filter_nil, ite_eq_right e]
        split <;> split <;> simp_all
    omega
  · rw [eb]
    exact direct hi h hs (.inr ho)

theorem payMore {U V : List S} {d : Int} (hp : Pay σ U V n d) (hn : n ≤ N) :
    Pay σ U V N d := by
  obtain ⟨τ, ht, hf, m, hm, hc, hd⟩ := hp
  exact ⟨τ, ht, hf, m, by omega, hc, by omega⟩

theorem Bill.extra {d : Int} (h : Bill σ τ [z] (vals E) n d) (hl : ∀ u ∈ L, Same σ u.val z) :
    Bill σ τ [z] (vals (L ++ E)) n d := by
  obtain ⟨ht, hf, m, hm, hc, hp⟩ := h
  have fl : ∀ u ∈ vals L, Fixed τ u := by
    intro u hu
    obtain ⟨t, he, rfl⟩ := List.mem_map.mp hu
    obtain ⟨a, ha⟩ := hl t he
    obtain ⟨c, hcz⟩ := hf z (.head _)
    exact ⟨xor c a, fun v hv => by rw [ha v (ht.dom v hv), hcz v hv]⟩
  rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
  refine ⟨ht, hf, m, hm, hc.copy ?_, ?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).imp (fl u) (fun hu => ⟨u, hu, phaseId _ _⟩)
  · have e : mass τ (vals L ++ vals E) = mass τ (vals L) + mass τ (vals E) := by
      simp only [mass, List.map_append, List.sum_append]
    rw [e, massZero fl, List.length_append]
    omega

theorem extra {d : Int} (h : Pay σ [z] (vals E) n d) (hl : ∀ u ∈ L, Same σ u.val z) :
    Pay σ [z] (vals (L ++ E)) n d := by
  obtain ⟨τ, hb⟩ := h
  exact ⟨τ, Bill.extra hb hl⟩

theorem singleStep (hi : Inst11 σ) (h : Peel σ false (t :: E) n)
    (ht : t.paths = 1) (he : ∀ u ∈ E, u.paths = 0)
    (oh : ∀ k, k < n → One k) : Pay σ [t.val] (vals E) n 3 := by
  cases h with
  | base hr =>
    have h0 := Roots.pay (A := [t]) (E := E) hi hr
    exact payChange h0 .rfl .rfl (by simp [debt, List.filter_cons]; split <;> simp)
  | @gate U V _ m a c w h0 hs hg hx hy _ hp hl =>
    have om : One m := oh m (by omega)
    rcases List.mem_append.mp (hp.mem_iff.mp (.head _)) with e | e
    · obtain ⟨l, r, rfl⟩ := List.append_of_mem e
      have q : (l ++ t :: r).Perm (t :: (l ++ r)) := List.perm_middle
      have pe := List.Perm.cons_inv (hp.trans (q.append_right U))
      have hz : ∀ u ∈ (l ++ r) ++ U, u.paths = 0 := fun u hu => he u (pe.mem_iff.mpr hu)
      have eq := (q.map Pin.paths).sum_nat
      change total _ = t.paths + total (l ++ r) at eq
      rw [ht, totalZero (E := l ++ r) (fun u hu => hz _ (List.mem_append_left _ hu))] at eq
      obtain ⟨hs', hg'⟩ := asOutput hs (hg.reorder q)
      have hr := root hi om h0 (Nat.le_refl _) hs'
        (fun u hu => hz _ (List.mem_append_right _ hu)) (hx.trans eq) (hy.trans eq) (by simp)
      have hL := extra (L := l ++ r) hr (fun u hu => (hg' u (.tail _ hu)).1)
      exact payChange hL .rfl (pe.map _) (by simp)
    · obtain ⟨l, r, rfl⟩ := List.append_of_mem e
      have q : (l ++ t :: r).Perm (t :: (l ++ r)) := List.perm_middle
      have pe := List.Perm.cons_inv (hp.trans ((q.append_left V).trans List.perm_middle))
      have p : (t :: a :: c :: (l ++ r)).Perm (a :: c :: (l ++ t :: r)) :=
        (moveTwo a c [t] (l ++ r)).symm.trans (q.symm.cons c |>.cons a)
      have h2 := om hi (Nat.le_refl m) (h0.reorder p).net
      exact payChange (Pay.pass (E := l ++ r) h2 hs hg hl) .rfl (pe.map _) (by omega)

theorem allOne (N : Nat) : One N := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro σ x E n hi hn h
    obtain ⟨u, R, m, hm, rfl, rfl, hu, hr, hf⟩ := h.annotate
    exact payMore (singleStep hi hf hu hr (fun k hk => ih k (by omega))) hm

end X11
