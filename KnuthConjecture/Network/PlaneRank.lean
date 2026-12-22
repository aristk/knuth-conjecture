import KnuthConjecture.Network.KernelPlane

set_option autoImplicit false

/-! # A rank bound for two independent invisible shifts -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthSpectrum

variable {σ : State145} {n : Net} {a : Nat → Nat} {z u w : Bits} {i j r t c s x : Nat}

/-- Pair a read with a moved frequency. The fixed frequency in the
    second representation may be the constant character. -/
theorem Invisible.pair (hz : Invisible σ n a z) (ha : Reads σ n a) (hm : Fit σ n)
    (hx : x ∈ σ.Re) (hi : i ∈ σ.Re) (h0 : z x = false) (h1 : z i = true) :
    ∃ t ∈ σ.Re, t ≠ i ∧ z t = true ∧
      ((∀ w, Shift σ w → xor (w x) (w i) = w t) ∨ ∃ y ∈ σ.Re, z y = false ∧ SameSum σ x i y t) := by
  obtain ⟨v, hv, he, _⟩ := chart_shift (σ := σ) hz.shift
  have hp := ha.period hm.run hv (by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact (he _).trans (hz.read q hq))
  have freq (p) (hp : p ∈ σ.Re) :=
    ((mem_freqs37 _ _ _).mp ((mem_freq hm.inst _).mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))).2.2
  obtain ⟨s, hs, w, hw, _, hn, hh, hs', hw'⟩ := period_nus37 _ _ _ hv hp _ _
    (mem_allMasks_iff145.mpr (length_form37 _ _ x)) (mem_allMasks_iff145.mpr (length_form37 _ _ i))
    ((fix_supp37 _ _ _).mpr ⟨(he x).trans h0, freq _ hx⟩)
    ((flip_supp37 _ _ _).mpr ⟨(he i).trans h1, freq _ hi⟩)
  have of_spec (q) (hq : q ∈ allMasks σ.Fp.length) (hne : q ≠ zerosM145 σ.Fp.length)
      (hc : spec σ q % 3 ≠ 0) : ∃ k ∈ σ.Re, form σ k = q :=
    List.mem_map.mp ((mem_freq hm.inst _).mp ((mem_freqs37 _ _ _).mpr
      ⟨mem_allMasks_iff145.mp hq, hne, hc⟩))
  obtain ⟨ht, ht'⟩ := (flip_supp37 _ _ _).mp hw'
  obtain ⟨t, htm, rfl⟩ := of_spec _ hw (by intro eq; rw [eq, dotB_zerosM145] at ht; contradiction) ht'
  refine ⟨t, htm, fun e => hn (congrArg _ e), (he t).symm.trans ht, ?_⟩
  have eq (q) (hq : Shift σ q) :
      ∃ v, xor (q x) (q i) = xor (dotB s v) (q t) ∧ ∀ k, dotB (form σ k) v = q k := by
    obtain ⟨v, _, hf, _⟩ := chart_shift (σ := σ) hq
    refine ⟨v, ?_, hf⟩
    have hl := mem_allMasks_iff145.mp hs
    have hu := congrArg (fun m => dotB m v) hh.symm
    simpa only [dotB_xorM145 _ _ _ (show (form σ x).length = (form σ i).length by
      simp [form, form37]), dotB_xorM145 _ _ _ (show s.length = (form σ t).length by
      simp [form, form37, hl]), hf] using hu
  by_cases hs0 : s = zerosM145 σ.Fp.length
  · left
    intro q hq
    obtain ⟨_, hh, _⟩ := eq q hq
    simpa [hs0, dotB_zerosM145] using hh
  obtain ⟨hy, hy'⟩ := (fix_supp37 _ _ _).mp hs'
  obtain ⟨y, hym, rfl⟩ := of_spec _ hs hs0 hy'
  refine .inr ⟨y, hym, (he y).symm.trans hy, ?_⟩
  intro q hq
  obtain ⟨_, hh, hf⟩ := eq q hq
  rwa [hf] at hh

namespace Plane

theorem split (h : Plane σ n a z u i j) (hr : Twins σ z u i r) (ht : Twins σ u z j t)
    (hs : SameSum σ i j r t) (he : Shift σ w) (hne : w i ≠ w r)
    (hc : ∀ q, Side σ u (xorDir z u) q →
      ∀ v, Shift σ v → v i = false → v r = false → v q = v c) :
    SplitReads σ [i,r,j] (n.X.map a) w c := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have h0 := h.left.read p hp
  have h1 := h.right.read p hp
  obtain ⟨q, hq, hqi, hqz, hh⟩ := h.left.pair h.eq.reads h.eq.fit
    (real_of_mem h.eq.inst (h.eq.reads p hp).1) h.fst.mem h0 h.fst.moves
  rcases hh with hh | ⟨y, hy, hyz, hh⟩
  · have hu : u q = false := by simpa [h1, h.fst.fixed] using (hh _ h.right.shift).symm
    have eq := (hr.cover _ ⟨hq, hqz, hu⟩).resolve_left hqi
    left
    intro v hv hf
    simpa [eq, hf i (by simp), hf r (by simp)] using hh v hv
  have hu : u y = u q := bxor_false145 (by
    simpa [h1, h.fst.fixed] using (hh _ h.right.shift).symm)
  cases eq : u q with
  | false =>
    have er := (hr.cover _ ⟨hq, hqz, eq⟩).resolve_left hqi
    refine .inr (.inl ⟨y, h.read hy hyz (hu.trans eq), ?_, ?_⟩)
    · intro ee
      have ex := hh _ he
      rw [er, ee] at ex
      exact hne (by simpa using ex)
    intro v hv hf
    simpa [er, hf i (by simp), hf r (by simp)] using hh v hv
  | true =>
    have hcy : Side σ u z y := ⟨hy, hu.trans eq, hyz⟩
    have hcq : Side σ u (xorDir z u) q := ⟨hq, eq, by simp [xorDir, eq, hqz]⟩
    right; right
    intro v hv hf
    have vi := hf i (by simp)
    have vj := hf j (by simp)
    have vr := hf r (by simp)
    have vt : v t = false := by simpa [vi, vj, vr] using (hs v hv).symm
    have vy : v y = false := by rcases ht.cover y hcy with h | h <;> simp [h, vj, vt]
    simpa [vi, vy, hc q hcq _ hv vi vr] using hh v hv

theorem bound (h : Plane σ n a z u i j) (hr : Twins σ z u i r) (ht : Twins σ u z j t)
    (hs : SameSum σ i j r t)
    (hc : ∀ q, Side σ u (xorDir z u) q →
      ∀ v, Shift σ v → v i = false → v r = false → v q = v c) :
    2 * σ.Fp.length ≤ n.X.length + 6 + (if c ∈ [i,r,j] then 0 else 1) := by
  obtain ⟨p, hp, ho⟩ := h.eq.fit.inst.distinct i (h.eq.inst.normal.realSub i h.fst.mem)
    r (h.eq.inst.normal.realSub r hr.second.mem) hr.ne.symm
  have he := h.split hr ht hs (generator σ hp) ho hc
  have hl := he.rank h.eq.fit.inst (by
    intro v hv hf hm
    exact h.independent ⟨hv, fun k hk => hm _ (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩
      (hf i (by simp)) (hf j (by simp)))
  simpa only [List.length_map, List.length_cons, List.length_nil, Nat.add_comm 6] using hl

#print axioms bound

/-- Four unread names already account for two pairs. A third pair
    costs two more names but increases the sum of the two rank bounds
    by at most one. -/
theorem impossible (h : Plane σ n a z u i j) : False := by
  obtain ⟨r, t, hr, ht, hs⟩ := h.twins
  let L := i :: r :: j :: t :: n.X.map a
  have hp := h.eq.large
  have hb := h.eq.budget
  have ho := nonconstant h.eq.inst (by omega)
  have hl : L.Nodup := by
    simp [L, hr.ne.symm, ht.ne.symm, h.fst.ne h.snd, h.fst.ne ht.second, hr.second.ne h.snd,
      hr.second.ne ht.second, h.left.unread h.fst.moves, h.left.unread hr.second.moves,
      h.right.unread h.snd.moves, h.right.unread ht.second.moves, h.eq.reads.nd h.eq.opt ho]
  have sub : ∀ q ∈ L, q ∈ σ.Re := by
    intro q hq
    simp only [L, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | rfl | hm
    · exact h.fst.mem
    · exact hr.second.mem
    · exact h.snd.mem
    · exact ht.second.mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact real_of_mem h.eq.inst (h.eq.reads _ hp).1
  have hlen : L.length = n.X.length + 4 := by simp [L]
  rw [phi11, h.eq.inst.noAux] at hp hb
  by_cases hex : ∃ c, Side σ u (xorDir z u) c
  · obtain ⟨c, hc⟩ := hex
    obtain ⟨d, hd, he⟩ := h.other hr hc
    have hu := h.bound hr ht hs (c := c) (by
      intro q hq v hv vi vr
      rcases hd.cover _ hq with rfl | rfl
      · rfl
      simpa [vi, vr] using (he v hv).symm)
    have fresh (q) (hq : Side σ u (xorDir z u) q) : q ∉ L := by
      intro hm
      simp only [L, List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | rfl | hm
      · exact Bool.false_ne_true (h.fst.fixed.symm.trans hq.moves)
      · exact Bool.false_ne_true (hr.second.fixed.symm.trans hq.moves)
      · exact Bool.false_ne_true (h.snd.fixed.symm.trans hq.both)
      · exact Bool.false_ne_true (ht.second.fixed.symm.trans hq.both)
      exact h.right.unread hq.moves hm
    have hnd : (d :: c :: L).Nodup := by simp [hd.ne, fresh _ hc, fresh _ hd.second, hl]
    have hm := nodup_length_le145 _ σ.Re hnd (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hd.second.mem
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc.mem
      exact sub _ hq)
    simp only [List.length_cons] at hm
    split at hu <;> omega
  have hu := h.bound hr ht hs (c := i) (fun q hq => (hex ⟨q, hq⟩).elim)
  rw [ite_eq_left List.mem_cons_self] at hu
  have hm := nodup_length_le145 _ _ hl sub
  omega

#print axioms impossible

end Plane
end KnuthNet
