import KnuthConjecture.Network.RankDescent
import KnuthConjecture.Network.SignSum

set_option autoImplicit false

/-! # The common kernel on a neutral section -/

namespace KnuthChart

open KnuthNet KnuthMatrix

variable {σ τ : State145} {i j : Nat} {x z u : Bits}

theorem Shift.congr (hz : Shift σ z) (he : σ.Dom = τ.Dom) : Shift τ z :=
  hz.lift (fun _ hx => he ▸ hx)

/-- If flipping two signs takes an accepting point to another one,
    the flipped signs had opposite values. -/
theorem opposite_signs (h : Inst11 σ) (hi : i ∈ σ.Re) (hj : j ∈ σ.Re)
    (hne : i ≠ j) (hu : u i = true) (hv : u j = true)
    (hf : ∀ t ∈ σ.Re, t ≠ i → t ≠ j → u t = false)
    (hx : target σ x = true) (hy : target σ (xorDir x u) = true) :
    signBit σ x i ≠ signBit σ x j := by
  let L := (σ.Re.erase i).erase j
  have hj' := (List.mem_erase_of_ne hne.symm).mpr hj
  have perm : σ.Re.Perm (i :: j :: L) :=
    (List.perm_cons_erase hi).trans (List.Perm.cons _ (List.perm_cons_erase hj'))
  have hm : L.map (term σ (xorDir x u)) = L.map (term σ x) := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨htj, ht⟩ := ((h.pre.Renodup.erase i).mem_erase_iff).mp ht
    obtain ⟨hti, ht⟩ := h.pre.Renodup.mem_erase_iff.mp ht
    simp [term, signBit, xorDir, hf _ ht hti htj]
  have hx' := (target_iff h x).mp hx
  have hy' := (target_iff h _).mp hy
  rw [sum_map_perm_int145 _ perm] at hx' hy'
  simp only [List.map_cons, List.sum_cons, hm] at hx' hy'
  have eq (k) (hk : u k = true) : term σ (xorDir x u) k = signZ (!(signBit σ x k)) := by
    simp [term, signBit, xorDir, hk]
  rw [eq i hu, eq j hv] at hy'
  intro he
  change (bias σ + (signZ (signBit σ x i) + (signZ (signBit σ x j) +
    (L.map (term σ x)).sum))) % 3 = 0 at hx'
  rw [he] at hx' hy'
  cases e : signBit σ x j <;> simp [e, signZ] at hx' hy' <;> omega

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix

variable {σ τ ρ : State145} {n : Net} {a d : Nat → Nat} {z u : Bits}
variable {i j p k s : Nat} {b : Bool}

theorem Reads.fixed_by (ha : Reads σ n a) (hz : Shift σ z)
    (he : ∀ q ∈ n.X, n.v σ.x0 q = n.v (xorDir σ.x0 z) q) : Invisible σ n a z := by
  refine ⟨hz, ?_⟩
  intro q hq
  have eq := (ha q hq).2.symm.agree (base σ) (dom_translate (base σ) hz) (he q hq)
  change σ.x0 (a q) = xor (σ.x0 (a q)) (z (a q)) at eq
  revert eq; cases σ.x0 (a q) <;> simp

theorem Invisible.restrict (hz : Invisible σ n a z) (ha : Reads σ n a) (hd : Reads τ n d)
    (hm : ∀ x, τ.Dom x → σ.Dom x) (ht : Shift τ z) : Invisible τ n d z :=
  hd.fixed_by ht (hz.agree ha (hm _ (base τ)))

theorem Invisible.lift (hz : Invisible τ n d z) (ha : Reads σ n a) (hd : Reads τ n d)
    (hm : ∀ x, τ.Dom x → σ.Dom x) : Invisible σ n a z := by
  refine ⟨hz.shift.lift hm, ?_⟩
  intro q hq
  have eq := (ha q hq).2.symm.agree (hm _ (base τ)) (hm _ (dom_translate (base τ) hz.shift))
    (hz.agree hd (base τ) q hq)
  change τ.x0 (a q) = xor (τ.x0 (a q)) (z (a q)) at eq
  revert eq; cases τ.x0 (a q) <;> simp

namespace Neutral

theorem tight (e : Neutral σ n i j p b ρ) (h : Equality σ n a) :
    phi11 ρ = (n.price : Int) + 6 ∧ Opt ρ.Dom (target ρ) (Input ρ) n := by
  have hp := h.large
  have he := h.price
  have hh := e.potential
  have hd := Nat.le_of_eq e.dim
  have := h.lowerIH.large e.fit (by omega) hd
  exact ⟨by omega, h.lowerIH.same e.fit (by omega) hd (by omega)⟩

theorem sub (e : Neutral σ n i j p b ρ) (h : Equality σ n a) (c : Bool) :
    Sub σ (cut11 σ (xor11 i j) p c) :=
  X11.netCutSub h.fit.inst (boolLinear_pair114 i j) e.pivot (bne_iff_ne.mpr e.odd) c

theorem shift (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hz : Shift σ z) (he : z i = z j) (c : Bool) : Shift (cut11 σ (xor11 i j) p c) z :=
  hz.restrict h.fit.inst (boolLinear_pair114 i j) e.pivot (bne_iff_ne.mpr e.odd) c
    (by change xor (z i) (z j) = false; rw [he, Bool.xor_self])

theorem moved (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hz : Invisible σ n a z) (he : z i = z j)
    (hs : s ∈ (cut11 σ (xor11 i j) p b).S) (hu : z s = true) :
    s ∉ (cut11 σ (xor11 i j) p b).Re ∧ s ∈ (cut11 σ (xor11 i j) p (!b)).Re := by
  obtain ⟨ht, ho⟩ := e.tight h
  obtain ⟨d, hd⟩ := ho.src.reads
  have hz' := hz.restrict h.reads hd (fun _ hx => (e.restriction _ hx).1)
    ((e.shift h hz.shift he b).congr e.domain.symm)
  have hp := Int.le_trans h.large e.potential
  have fix := h.lowerIH.real_rank h.rankIH e.fit hd hp (Nat.le_of_eq e.dim) ht hz'
  have hn : s ∉ (cut11 σ (xor11 i j) p b).Re :=
    fun hr => Bool.false_ne_true ((fix _ (e.real.symm ▸ hr)).symm.trans hu)
  exact ⟨hn, opposite_real h.inst e.pivot hs hn⟩

theorem period (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hz : Invisible σ n a z) (he : z i = z j) (c : Bool) :
    let τ := cut11 σ (xor11 i j) p c
    ∀ x, τ.Dom x → target τ x = target τ (xorDir x z) := by
  intro τ x hx
  have hy := dom_translate hx (e.shift h hz.shift he c)
  exact (sub_target h.fit.inst (e.sub h c)).agree hx hy
    (hz.period h.reads h.fit x ((e.sub h c).dom _ hx))

/-- The nonzero invisible shifts along the cut cannot have support
    of size one in its list of representatives. -/
theorem second (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hz : Invisible σ n a z) (he : z i = z j) (hn : z ≠ fun _ => false)
    (k : Nat) : ∃ s ∈ (cut11 σ (xor11 i j) p b).S, s ≠ k ∧ z s = true := by
  let τ := cut11 σ (xor11 i j) p b
  let τ' := cut11 σ (xor11 i j) p (!b)
  apply Classical.byContradiction
  intro hm
  obtain ⟨t, ht, hu⟩ := (e.shift h hz.shift he b).nonzero (e.sub h b).inst hn
  have hs : t ∈ τ.S := (e.sub h b).inst.pre.pivotsSub _ ht
  have hk : t = k := Classical.byContradiction (fun hne => hm ⟨t, hs, hne, hu⟩)
  have hr : t ∈ τ'.Re := (e.moved h hz he hs hu).2
  obtain ⟨x, hx, _, hx'⟩ := free_sensitive_of_accept_or_large (e.sub h (!b)).inst
    (.inl e.opposite) hr (e.shift h hz.shift he (!b)) hu (by
      intro r hr hne
      exact Bool.eq_false_iff.mpr fun hh => hm ⟨r, (e.sub h (!b)).inst.pre.realSub _ hr,
        hk ▸ hne, hh⟩)
  exact hx' (e.period h hz he (!b) x hx)

/-- A second moved group is free after the first group is forgotten.
    Lifting its free shift gives a period flipping just these two groups. -/
theorem lift_pair (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hz : Invisible σ n a z) (he : z i = z j)
    (hk : k = rep145 (sc11 σ i j p b) i) (hs : s ∈ (cut11 σ (xor11 i j) p b).S)
    (hne : s ≠ k) (hu : z s = true) :
    ∃ w, Invisible σ n a w ∧ w i = w j ∧ w s = true ∧ w k = true ∧
      ∀ t ∈ (cut11 σ (xor11 i j) p b).S, t ≠ s → t ≠ k → w t = false := by
  obtain ⟨ht, ho⟩ := e.tight h
  obtain ⟨d, hd⟩ := ho.src.reads
  have hp := Int.le_trans h.large e.potential
  have hv := (e.moved h hz he hs hu).1
  obtain ⟨hn, w, hw, hw', hf⟩ := h.lowerIH.zero_group e.fit (by omega) (Nat.le_of_eq e.dim)
    ht (e.kept _ hs (hk ▸ hne)) (e.real.symm ▸ hv)
  have hwρ : Invisible ρ n d w :=
    ⟨hw, fun q hq => hf _ (hd q hq).1 (fun he => hn q hq (he ▸ (hd q hq).2))⟩
  have hwσ := hwρ.lift h.reads hd (fun _ hx => (e.restriction _ hx).1)
  have hij := (hwρ.shift.congr e.domain).col (xor11_colEq e.odd b)
  have fix (t) (ht : t ∈ (cut11 σ (xor11 i j) p b).S) (hs' : t ≠ s) (hk' : t ≠ k) :
      w t = false := hf _ (e.kept _ ht (hk ▸ hk')) hs'
  refine ⟨w, hwσ, hij, hw', ?_, fix⟩
  obtain ⟨t, ht, ht', hu⟩ := e.second h hwσ hij (fun he => by simp [he] at hw') s
  have eq : t = k := Classical.byContradiction fun ht'' =>
    Bool.false_ne_true ((fix _ ht ht' ht'').symm.trans hu)
  exact eq ▸ hu

/-- On the opposite half the two flipped signs must cancel at every
    accepting point. No other invisible shift can separate them there. -/
theorem moves_pair (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hz : Invisible σ n a z) (he : z i = z j) (hn : z ≠ fun _ => false)
    (hk : k = rep145 (sc11 σ i j p b) i) (hkm : k ∈ (cut11 σ (xor11 i j) p b).S) :
    z k = true := by
  obtain ⟨s, hs, hne, hu⟩ := e.second h hz he hn k
  obtain ⟨w, hw, hw', ws, wk, hf⟩ := e.lift_pair h hz he hk hs hne hu
  let τ := cut11 σ (xor11 i j) p (!b)
  have hi : Inst11 τ := (e.sub h (!b)).inst
  have hr : s ∈ τ.Re := (e.moved h hw hw' hs ws).2
  have hr' : k ∈ τ.Re := (e.moved h hw hw' hkm wk).2
  have opp (x) (hx : τ.Dom x) (ht : target τ x = true) : signBit τ x s ≠ signBit τ x k :=
    opposite_signs hi hr hr' hne ws wk (fun _ ht => hf _ (hi.pre.realSub _ ht))
      ht ((e.period h hw hw' (!b) x hx).symm.trans ht)
  obtain ⟨x, hx, ht⟩ := (accepts_point hi).mp e.opposite
  have h1 := opp _ hx ht
  have h2 := opp _ (dom_translate hx (e.shift h hz.shift he (!b)))
    ((e.period h hz he (!b) x hx).symm.trans ht)
  cases eq : z k
  · have eq' : signBit τ (xorDir x z) s = signBit τ (xorDir x z) k := by
      simpa [signBit, xorDir, eq, hu] using (Bool.eq_not_of_ne h1.symm).symm
    exact (h2 eq').elim
  · rfl

theorem support (e : Neutral σ n i j p b ρ) (h : Equality σ n a)
    (hz : Invisible σ n a z) (he : z i = z j) (hn : z ≠ fun _ => false)
    (hk : k = rep145 (sc11 σ i j p b) i) (hkm : k ∈ (cut11 σ (xor11 i j) p b).S) :
    z k = true ∧ ∃ s ∈ (cut11 σ (xor11 i j) p b).S, s ≠ k ∧ z s = true ∧
      ∀ t ∈ (cut11 σ (xor11 i j) p b).S, t ≠ s → t ≠ k → z t = false := by
  have hk' := e.moves_pair h hz he hn hk hkm
  obtain ⟨s, hs, hne, hu⟩ := e.second h hz he hn k
  obtain ⟨w, hw, hw', _, wk, hf⟩ := e.lift_pair h hz he hk hs hne hu
  have eq : xorDir z w = fun _ => false := by
    apply Classical.byContradiction
    intro hn'
    have hh := e.moves_pair h (hz.add hw) (by simp [xorDir, he, hw']) hn' hk hkm
    simp [xorDir, hk', wk] at hh
  have ez : z = w := funext fun t => bxor_false145 (congrFun eq t)
  exact ⟨hk', s, hs, hne, hu, ez.symm ▸ hf⟩

#print axioms support

end Neutral
end KnuthNet
