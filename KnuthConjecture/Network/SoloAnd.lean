import KnuthConjecture.Network.MainInduction

set_option autoImplicit false

/-! # A freely variable sign cannot feed an AND at critical equality -/

namespace KnuthChart

open KnuthNet KnuthMatrix

theorem Solo.no_four {σ : State145} {i : Nat} {z : Bits}
    (h : Solo σ i z) (hi : Inst37 σ) : ¬FourAt σ i := by
  rintro ⟨j,hj,k,hk,t,ht,eq⟩
  have zero {r} (hr : r ∈ σ.S.erase i) : z r = false := by
    obtain ⟨ne,hm⟩ := hi.normal.Snodup.mem_erase_iff.mp hr
    exact h.rest _ (real_of_mem hi hm) ne
  have hh := h.shift.preserved (linear_xor (linear_xor (boolLinear_pair114 j k)
    (coordinateEvaluation_boolLinear t)) (coordinateEvaluation_boolLinear i)) (by
      intro p hp
      change xor (xor (xor (σ.dir p j) (σ.dir p k)) (σ.dir p t)) (σ.dir p i) = false
      rw [eq p hp,Bool.xor_self])
  change xor (xor (xor (z j) (z k)) (z t)) (z i) = false at hh
  simp [zero hj,zero hk,zero ht,h.flip] at hh

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {q p : Nat} {z : Bits}

theorem Equality.solo_strict (h : Equality σ n a) (ip : Below Sharp σ)
    (hp : 18 ≤ phi11 σ) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length)
    (hb : Balanced σ) (b : Bool) (pr : Primary σ n q (a q) p) (hs : Solo σ (a q) z) :
    Strict (cut11 σ (input11 (a q)) p b) := by
  let τ := cut11 σ (input11 (a q)) p b
  have ht := balanced_free h.fit.inst hb
  have he := (isolated_of_free ht pr.real).primary h.inst pr.real hp pr.pivot pr.odd b
  have hv : phi11 τ = phi11 σ - 4 := he.price
  have free : TriangleFree τ := (primary_triangle h.inst ht pr.real pr.pivot pr.odd b).mpr
    (hs.no_four h.inst)
  have no : ¬Balanced τ := by
    intro hy
    have := hy.1
    change spec (cut11 σ (input11 (a q)) p b) _ % 3 = 0 at this
    rw [primary_coefficient h.fit.inst pr.real pr.pivot pr.odd] at this
    have h0 := hb.1
    cases b <;> cases hj : σ.sign (a q) <;> simp [wt37,signZ,hj] at this <;> omega
  by_cases big : 20 ≤ phi11 σ
  · exact ip τ he.clean (Nat.le_of_eq he.rank) (by omega) free no
  have hd : τ.Fp.length = 4 := by
    have : τ.Fp.length + 1 = σ.Fp.length := he.rank
    have := h.reads.nd h.opt (nonconstant h.inst (by omega))
    have h1 := h.span.length
    have h2 := nodup_length_le145 _ σ.Re this (fun i hi => by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact real_of_mem h.inst (h.reads _ hj).1)
    rw [List.length_map] at h2
    unfold phi11 at hp big
    rw [h.inst.noAux] at hp big
    omega
  have hm : τ.Re.length = 5 := by
    rw [phi11,he.clean.noAux,hd] at hv
    omega
  have hn : ¬Relates τ τ.Re := by
    intro hr
    obtain ⟨w,hw,flip⟩ := balanced_flip h.fit.inst hb
    have hw' : Shift τ (xorDir w z) := he.cut.shift.mpr
      ⟨Shift.add (show Shift σ w from hw) hs.shift,by simp [xorDir,hs.flip,flip _ pr.real]⟩
    have hx (j) (hj : j ∈ τ.Re) : xorDir w z j = true := by
      obtain ⟨ht,ne⟩ := (he.real j).mp hj
      simp [xorDir,hs.rest _ ht ne,flip _ ht]
    have := hr.direction hw'
    rw [parityOver_filter145,List.filter_eq_self.mpr hx,hm] at this
    contradiction
  exact Classical.byContradiction fun ht => no ((aligned_fourteen he.clean hd hm hn ht).balanced
    he.clean free)

theorem Equality.solo_no_and (h : Equality σ n a) (ip : Below Sharp σ)
    (hp : 18 ≤ phi11 σ) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length)
    (hb : Balanced σ) (hq : q ∈ n.X) (hs : Solo σ (a q) z) :
    ¬AndInput n q := by
  rintro ⟨g,hg,hc,hr⟩
  obtain ⟨p,pr⟩ := h.reads.primary h.inst h.opt h.basic hq
  obtain ⟨b,hf⟩ := pr.blocking_side hg hc hr
  let τ := cut11 σ (input11 (a q)) p b
  have he := (isolated_of_free (balanced_free h.fit.inst hb) pr.real).primary
    h.inst pr.real hp pr.pivot pr.odd b
  have hv : phi11 τ = phi11 σ - 4 := he.price
  have small : ∃ m, Fit τ m ∧ m.price + 4 ≤ n.price := by
    by_cases hd : 2 ≤ n.d q
    · exact pr.block_repeated hg hd (show 10 < phi11 τ by omega) hf
    have pos : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ hq)
    have one : n.d q = 1 := by omega
    obtain ⟨i,hi,ne⟩ : ∃ i, g.reads i ∧ i ≠ q := by
      have hh := h.opt.different (nonconstant h.inst (by omega)) g hg
      rcases hr with rfl | rfl
      · exact ⟨g.b,.inr rfl,hh.symm⟩
      exact ⟨g.a,.inl rfl,hh⟩
    obtain ⟨hi',hu⟩ := h.opt.solo_partner h.inst h.basic h.reads (by omega) hk hs hq one
      hg hr hi ne hc
    have sub : Sub σ τ := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _)
      pr.pivot pr.odd b
    exact (h.fit.sub sub).remove_partner h.basic.live (varies_large sub.inst (by omega)) hg hf
      hq one hr hi hi' hu
  obtain ⟨m,hm,hl⟩ := small
  have : phi11 τ ≤ (m.price : Int) + 5 := h.solo_strict ip hp hk hb b pr hs m hm
  have := h.price
  omega

#print axioms Equality.solo_no_and

end KnuthNet
