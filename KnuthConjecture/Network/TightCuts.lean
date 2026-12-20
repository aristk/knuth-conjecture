import KnuthConjecture.Network.FullRank

set_option autoImplicit false

/-! # Restrictions of a network attaining the lower bound

A restriction of price at most two cannot simultaneously create a
zero group and identify two original reads. The same holds with a
constant read in place of the two identified reads.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {D E : Domain}
  {v : Values} {X : List Nat} {i j k : Nat}

structure DistinctInputs (D : Domain) (v : Values) (X : List Nat) : Prop where
  varies : ∀ i ∈ X, ¬Fixed D (wire v i)
  unique : ∀ i ∈ X, ∀ j ∈ X, Same D (wire v i) (wire v j) → i = j

theorem Opt.inputs {t : Sig} {A : Sig → Prop} (h : Opt D t A n) (hv : ¬Fixed D t) :
    DistinctInputs D n.v n.X := ⟨h.nonconstant hv, h.distinct hv⟩

theorem DistinctInputs.lift (h : DistinctInputs E v X) (hs : ∀ x, E x → D x) :
    DistinctInputs D v X :=
  ⟨fun i hi he => h.varies i hi (he.restrict hs),
    fun i hi j hj he => h.unique i hi j hj (he.restrict hs)⟩

theorem DistinctInputs.restore (h : DistinctInputs E v (X.erase i)) (hs : ∀ x, E x → D x)
    (hv : ¬Fixed D (wire v i)) (hf : Fixed E (wire v i)) : DistinctInputs D v X := by
  have ne (k) (hk : k ∈ X) (hk' : k ≠ i) := (List.mem_erase_of_ne hk').mpr hk
  constructor
  · intro k hk he
    by_cases hk' : k = i
    · exact hv (hk' ▸ he)
    exact h.varies _ (ne _ hk hk') (he.restrict hs)
  intro k hk t ht he
  by_cases h1 : k = i
  · by_cases h2 : t = i
    · exact h1.trans h2.symm
    exact (h.varies _ (ne _ ht h2) ((he.restrict hs).symm.fixed (h1.symm ▸ hf))).elim
  by_cases h2 : t = i
  · exact (h.varies _ (ne _ hk h1) ((he.restrict hs).fixed (h2.symm ▸ hf))).elim
  exact h.unique _ (ne _ hk h1) _ (ne _ ht h2) (he.restrict hs)

/-- If a group vanishes and has no read, separation of the restricted
    domain ensures it can be removed with no loss of rank. -/
theorem Fit.refund_separated (h : Fit τ n) (hs : Separates τ.Dom n)
    (hi : i ∈ τ.S) (hr : i ∉ τ.Re) (hn : ∀ j ∈ n.X, ¬Same τ.Dom (n.port j) (coord i)) :
    ∃ ρ : State145, Fit ρ n ∧ ρ.Fp.length = τ.Fp.length ∧ ρ.Re = τ.Re ∧ ρ.S = τ.S.erase i ∧
      ρ.Dom = τ.Dom ∧ target ρ = target τ ∧ phi11 ρ = phi11 τ + 6 := by
  apply h.refund hi hr hn
  intro z hz hu hf
  have hx := base τ
  have hy := dom_translate hx hz
  have he := hs _ hx _ hy (by
    intro q hq
    rcases atom_iff.mp (h.atoms q hq) with ht | ⟨j, hj, hj'⟩
    · exact ht.eq hx hy
    exact hj'.agree hx hy (by simp [coord, xorDir, hf j hj (fun e => hn q hq (e ▸ hj'))]))
  have := congrFun he i
  simp [xorDir, hu] at this

namespace Equality

theorem applies (h : Equality σ n a) (sub : Sub σ τ) : Separates τ.Dom n :=
  fun x hx y hy => h.separates x (sub.dom _ hx) y (sub.dom _ hy)

theorem refund (h : Equality σ n a) (sub : Sub σ τ)
    (hi : i ∈ τ.S) (hr : i ∉ τ.Re) (hn : ∀ j ∈ n.X, ¬Same τ.Dom (n.port j) (coord i)) :
    ∃ ρ : State145, Fit ρ n ∧ ρ.Fp.length = τ.Fp.length ∧ ρ.Re = τ.Re ∧ ρ.S = τ.S.erase i ∧
      ρ.Dom = τ.Dom ∧ target ρ = target τ ∧ phi11 ρ = phi11 τ + 6 :=
  (h.fit.sub sub).refund_separated (h.applies sub) hi hr hn

theorem paid (h : Equality σ n a) (ht : Fit τ m) (hp : 14 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (he : (m.price : Int) + 6 ≤ phi11 τ) :
    phi11 τ = (m.price : Int) + 6 ∧ Opt τ.Dom (target τ) (Input τ) m := by
  have := h.lowerIH.large ht hp hd
  exact ⟨by omega, h.lowerIH.same ht hp hd (by omega)⟩

theorem zero_read (h : Equality σ n a) (sub : Sub σ τ) (hd : τ.Fp.length < σ.Fp.length)
    (hp : phi11 σ ≤ phi11 τ + 4) (hi : i ∈ τ.S) (hr : i ∉ τ.Re) :
    ∃ q ∈ n.X, Same τ.Dom (n.port q) (coord i) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨ρ, hm, hl, _, _, _, _, he⟩ := h.refund sub hi hr
    (fun q hq he => hn ⟨q, hq, he⟩)
  have := h.price
  have := h.large
  have := h.lowerIH.large hm (by omega) (by omega)
  omega

theorem cheap_clean (h : Equality σ n a) (ht : Fit τ n)
    (hd : τ.Fp.length < σ.Fp.length) (hs : Separates τ.Dom n)
    (hp : 14 < phi11 τ) (hc : phi11 σ ≤ phi11 τ + 2)
    (he : ¬DistinctInputs τ.Dom n.v n.X) : ∀ i ∈ τ.S, i ∈ τ.Re := by
  intro i hi
  apply Classical.byContradiction
  intro hn
  have hv := h.price
  by_cases hu : ∃ q ∈ n.X, Same τ.Dom (n.port q) (coord i)
  · obtain ⟨q, hq, hh⟩ := hu
    obtain ⟨ρ, sub, _, hphi, hl, hf⟩ := zero_section ht.inst
      (ht.inst.accepts (by omega)) (by omega) hi hn
    have hu := ht.sub sub
    have hm := varies_large sub.inst (by omega)
    have hq' := (hh.restrict sub.dom).fixed hf
    obtain ⟨m, _, hr, hx, hy⟩ := hu.run.fix_input h.basic hm hq hq'
    have hq'' : 1 ≤ n.d q := List.count_pos_iff.mpr (h.basic.used _ hq)
    have hh' := (h.paid (hu.rebuilt hr) (by omega) (by omega) (by omega)).2.inputs hm
    rw [hr.val, hx] at hh'
    exact he (hh'.restore sub.dom (fun e => coord_varies ht.inst hi (hh.symm.fixed e)) hq')
  obtain ⟨ρ, hm, hl, _, _, _, _, hp'⟩ := ht.refund_separated hs hi hn
    (fun q hq he => hu ⟨q, hq, he⟩)
  have := h.lowerIH.large hm (by omega) (by omega)
  omega

/-- Paying for a constant read and a zero group leaves the other
    reads pairwise distinct, even with inversions allowed. -/
theorem four_distinct (h : Equality σ n a) (sub : Sub σ τ) (hd : τ.Fp.length < σ.Fp.length)
    (hp : 14 < phi11 τ) (hc : phi11 σ ≤ phi11 τ + 4)
    (hi : i ∈ τ.S) (hr : i ∉ τ.Re) (hj : j ∈ n.X) (hj' : Fixed τ.Dom (n.port j)) :
    DistinctInputs τ.Dom n.v (n.X.erase j) := by
  obtain ⟨q, hq, hh⟩ := h.zero_read sub hd hc hi hr
  have hv : ¬Fixed τ.Dom (n.port q) := fun he => coord_varies sub.inst hi (hh.symm.fixed he)
  have he : j ≠ q := fun eq => hv (eq ▸ hj')
  obtain ⟨ρ, hs, _, hphi, hl, hf⟩ := zero_section sub.inst
    (sub.inst.accepts (by omega)) (by omega) hi hr
  have hu := (h.fit.sub sub).sub hs
  have hm := varies_large hs.inst (by omega)
  have hf' := (hh.restrict hs.dom).fixed hf
  obtain ⟨_, _, ha, hg⟩ := hu.run.lin.fix_pair hu.run.holds hj hq he
    (hj'.restrict hs.dom) hf'
  obtain ⟨m, _, hb, hx, hc'⟩ := hu.run.move h.basic hm ha
  have h1 : 0 < (n.R.flatten ++ n.P).count j := List.count_pos_iff.mpr (h.basic.used j hj)
  have h2 : 0 < (n.R.flatten ++ n.P).count q := List.count_pos_iff.mpr (h.basic.used q hq)
  unfold Net.linearCost at hc'
  have := h.price
  have ht := (h.paid (hu.rebuilt hb) (by omega) (by omega) (by omega)).2.inputs hm
  rw [hx, hb.val] at ht
  exact ht.restore hs.dom hv hf'

#print axioms cheap_clean
#print axioms four_distinct

end Equality
end KnuthNet
