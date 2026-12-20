import KnuthConjecture.Network.Neutral

set_option autoImplicit false

/-! # Lifting the two moving classes to four original names -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j p r t : Nat} {b : Bool}

/-- Two pairs with the same sum of directions. -/
def SameSum (σ : State145) (i j r t : Nat) : Prop :=
  ∀ u, Shift σ u → xor (u i) (u j) = xor (u r) (u t)

theorem SameSum.switch (h : SameSum σ i j r t) : SameSum σ i r j t := by
  intro u hu
  have he := h u hu
  apply bxor_false145
  rw [xor_exchange, he, Bool.xor_self]

theorem SameSum.swap (h : SameSum σ i j r t) : SameSum σ i j t r :=
  fun u hu => (h u hu).trans (Bool.xor_comm _ _)

theorem sameSum_of_collision (h : Inst11 σ) (hp : p ∈ σ.Fp) (ho : σ.dir p i ≠ σ.dir p j)
    (hr : r ∈ σ.S) (ht : t ∈ σ.S) (hne : r ≠ t)
    (hc : colEq145 (sc11 σ i j p b).Fp (sc11 σ i j p b).dir r t = true) :
    SameSum σ i j r t := by
  have hd := section_pair_distinct145 h.distinct hr ht hne hc
  have eq (w) (hw : Shift σ w) (he : xor (w i) (w j) = false) : w r = w t :=
    (hw.restrict h (boolLinear_pair114 i j) hp (bne_iff_ne.mpr ho) b he).col hc
  intro u hu
  cases e : xor (u i) (u j)
  · rw [eq u hu e, Bool.xor_self]
  have hw := eq _ (hu.add (generator σ hp)) (by
    simp only [xorDir, xor_exchange (u i) (σ.dir p i), e,
      show xor (σ.dir p i) (σ.dir p j) = true from bne_iff_ne.mpr ho, Bool.xor_self])
  change xor (u r) (σ.dir p r) = xor (u t) (σ.dir p t) at hw
  have he := congrArg (fun c => xor c (xor (u t) (σ.dir p t))) hw
  rw [xor_exchange, Bool.xor_self, show xor (σ.dir p r) (σ.dir p t) = true from bne_iff_ne.mpr hd]
    at he
  exact (bxor_false145 he).symm

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix

variable {σ ρ : State145} {n : Net} {a : Nat → Nat} {z u : Bits}
variable {i j p r t : Nat} {b : Bool}

/-- The support is the union of two pairs with equal direction sums.
    A shift separating the first pair also separates the second. -/
structure FourSupport (σ : State145) (z : Bits) (i j r t : Nat) : Prop where
  left : r ∈ σ.Re
  right : t ∈ σ.Re
  fresh : r ≠ i ∧ r ≠ j ∧ t ≠ i ∧ t ≠ j
  moved : z r = true ∧ z t = true
  sum : SameSum σ i j r t
  cover : ∀ q ∈ σ.Re, z q = true → q ∈ [i,j,r,t]

theorem FourSupport.swap (h : FourSupport σ z i j r t) : FourSupport σ z i j t r :=
  ⟨h.right, h.left, ⟨h.fresh.2.2.1, h.fresh.2.2.2, h.fresh.1, h.fresh.2.1⟩,
    h.moved.symm, h.sum.swap, fun q hq hu => by
      simpa [or_comm, or_left_comm, or_assoc] using h.cover q hq hu⟩

theorem Neutral.four (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hi : i ∈ σ.Re) (hj : j ∈ σ.Re)
    (hz : Invisible σ n a z) (he : z i = z j) (hn : z ≠ fun _ => false) :
    z i = true ∧ ∃ r t, FourSupport σ z i j r t := by
  let P := sc11 σ i j p b
  let k := rep145 P i
  have hne : i ≠ j := fun eq => e.odd (congrArg (σ.dir p) eq)
  have hni : zeroCol145 P.Fp P.dir i = false := pair_survives h.inst hi hj e.odd
  have his : i ∈ P.S := h.inst.normal.realSub i hi
  have hjs : j ∈ P.S := h.inst.normal.realSub j hj
  have hkm := rep_mem_reps145 P ((mem_nz145 P i).mpr ⟨his, hni⟩)
  have hjk : rep145 P j = k := rep_congr145 P hjs (colEq_symm145 (xor11_colEq e.odd b))
  have hs := e.shift h hz.shift he b
  obtain ⟨hk, s, hsm, hsk, hsz, hf⟩ := e.support h hz he hn (k := k) rfl hkm
  refine ⟨(hs.col (rep_colEq145 P his).2).trans hk, ?_⟩
  have hlen : (mem145 P s).length = 2 :=
    cancelled_length h.inst e.pivot hsm (e.moved h hz he hsm hsz).1
  obtain ⟨r, t, hm⟩ : ∃ r t, mem145 P s = [r,t] := by
    match mem145 P s, hlen with
    | [r,t], _ => exact ⟨r,t,rfl⟩
  have hrt : r ≠ t := by
    have nd : (mem145 P s).Nodup := h.inst.normal.Renodup.filter _
    simpa [hm] using nd
  have data (q) (hq : q ∈ mem145 P s) :
      q ∈ σ.Re ∧ q ≠ i ∧ q ≠ j ∧ z q = true ∧ colEq145 P.Fp P.dir q s = true := by
    obtain ⟨hc, hq', _, heq⟩ := mem_cls_of_mem145 P h.inst.normal.realSub hq
    have hc' := colEq_symm145 ((mem_cls145 P s q).mp hc).2
    exact ⟨hq', fun eq => hsk (heq.symm.trans (congrArg (rep145 P) eq)),
      fun eq => hsk (heq.symm.trans ((congrArg (rep145 P) eq).trans hjk)),
      (hs.col hc').trans hsz, hc'⟩
  obtain ⟨hr, hri, hrj, hrz, hrs⟩ := data r (by simp [hm])
  obtain ⟨ht, hti, htj, htz, hts⟩ := data t (by simp [hm])
  refine ⟨r, t, hr, ht, ⟨hri, hrj, hti, htj⟩, ⟨hrz, htz⟩,
    sameSum_of_collision (b := b) h.fit.inst e.pivot e.odd (h.inst.normal.realSub _ hr)
      (h.inst.normal.realSub _ ht) hrt (colEq_trans145 hrs (colEq_symm145 hts)), ?_⟩
  intro q hq hu
  have hqs : q ∈ P.S := h.inst.normal.realSub _ hq
  have hnq : zeroCol145 P.Fp P.dir q = false :=
    Bool.eq_false_iff.mpr fun hh => Bool.false_ne_true ((hs.zero_col hh).symm.trans hu)
  have hrq := rep_mem_reps145 P ((mem_nz145 P q).mpr ⟨hqs, hnq⟩)
  have hmq := mem_mem145 P hq hnq
  by_cases eq : rep145 P q = s
  · rw [eq, hm] at hmq
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmq)
  have eq' : rep145 P q = k := by
    apply Classical.byContradiction
    intro hn'
    exact Bool.false_ne_true (((hs.col (rep_colEq145 P hqs).2).trans (hf _ hrq eq hn')).symm.trans hu)
  have hcls : ∀ v ∈ [i,j], v ∈ cls145 P k := by
    intro v hv
    have he : v ∈ P.S ∧ rep145 P v = k := by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨his, rfl⟩
      exact List.mem_singleton.mp hv ▸ (show j ∈ P.S ∧ rep145 P j = k from ⟨hjs, hjk⟩)
    exact (mem_cls145 _ _ _).mpr ⟨he.1, he.2 ▸ colEq_symm145 (rep_colEq145 P he.1).2⟩
  rw [eq'] at hmq
  have hmem := mem_of_length145 _ _ (by simp [hne] : [i,j].Nodup) hcls
    (section_cls_le_distinct145 h.inst.normal.pre h.fit.inst.distinct _ p b k)
    q (mem_cls_of_mem145 P h.inst.normal.realSub hmq).1
  exact List.mem_append_left [r,t] hmem

#print axioms Neutral.four

end KnuthNet
