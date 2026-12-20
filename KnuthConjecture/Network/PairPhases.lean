import KnuthConjecture.Network.PairAt

set_option autoImplicit false

/-! # Opposite products of a read and an unread pair -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {l : Signal11} {i j p : Nat} {b : Bool}

theorem PairAt.other (h : PairAt σ l i j) (hi : Inst37 σ) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) :
    rep145 (sect145 σ l p (!b)) i ∈ pairZ145 (sect145 σ l p (!b)) ↔
      rep145 (sect145 σ l p b) i ∉ pairZ145 (sect145 σ l p b) := by
  obtain ⟨hk, _, hlen, _⟩ := h.members hi hp ho b
  rw [pairZ_swap_distinct145 (inst11_of_inst37 hi).pre (inst11_of_inst37 hi).distinct l hp b]
  change rep145 (sect145 σ l p b) i ∈ pairB145 (sect145 σ l p b) ↔ _
  simp [pairB145, pairZ145, hk, hlen]

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix

variable {σ : State145} {n : Net} {a : Nat → Nat} {l : Signal11} {b : Bool}
  {i j p k u v : Nat} {x : Bits}

namespace Equality

theorem read_real (h : Equality σ n a) (hi : i ∈ n.X.map a) : i ∈ σ.Re := by
  obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hi
  exact real_of_mem h.inst (h.reads _ hm).1

theorem col_read (h : Equality σ n a) (hl : BoolLinearForm l) (hp : p ∈ σ.Fp)
    (ho : l (σ.dir p) = true) (hread : ∃ q ∈ n.X, Same (cut11 σ l p b).Dom (n.port q) (coord k)) :
    ∃ i ∈ n.X.map a, colEq145 (σ.Fp.erase p) (pivotDirection l σ.dir p) i k = true := by
  obtain ⟨q, hq, he⟩ := hread
  have sub := X11.netCutSub h.fit.inst hl hp ho b
  exact ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩,
    coord_equal sub.inst (((h.reads _ hq).2.restrict sub.dom).symm.trans he)⟩

/-- Two read signs and two unread signs with the same sum of
    directions must have the same product on the entire domain. -/
theorem pair_phases (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a) (hne : i ≠ j)
    (hu : u ∉ n.X.map a) (hv : v ∉ n.X.map a)
    (hm : PairAt σ (xor11 i j) u v) (hx : σ.Dom x) :
    xor (signBit σ x i) (signBit σ x j) = xor (signBit σ x u) (signBit σ x v) := by
  let l := xor11 i j
  have hl : BoolLinearForm l := boolLinear_pair114 i j
  have hg : PairAt σ l i j := ⟨h.read_real hi, h.read_real hj, fun _ _ => rfl⟩
  have hs := h.inst.normal.realSub
  obtain ⟨p, hp, hn⟩ := h.fit.inst.distinct i (hs _ hg.left) j (hs _ hg.right) hne
  have ho : l (σ.dir p) = true := bne_iff_ne.mpr hn
  have collision (c) : ¬DistinctInputs (cut11 σ l p c).Dom n.v n.X := by
    intro ht
    obtain ⟨r, hr, hri⟩ := List.mem_map.mp hi
    obtain ⟨s, hs, hsj⟩ := List.mem_map.mp hj
    have sub := X11.netCutSub h.fit.inst hl hp ho c
    have hr' := (h.reads _ hr).2.restrict sub.dom
    have hs' := (h.reads _ hs).2.restrict sub.dom
    rw [hri] at hr'
    rw [hsj] at hs'
    have eq := ht.unique _ hr _ hs (hr'.trans ((same_of_col sub.inst (hg.equal hp ho)).trans hs'.symm))
    exact hne (hri.symm.trans ((congrArg a eq).trans hsj))
  have no (c) (hz : rep145 (sect145 σ l p c) u ∈ pairZ145 (sect145 σ l p c))
      (hz' : rep145 (sect145 σ l p (!c)) i ∈ pairZ145 (sect145 σ l p (!c))) : False := by
    obtain ⟨r, hr, he⟩ := h.col_read hl hp ho (h.cancel_read hq hl hp ho collision hz hz')
    have hc := (mem_cls145 (sect145 σ l p c) _ r).mpr
      ⟨hs _ (h.read_real hr), colEq_symm145 he⟩
    exact ((hm.members h.inst hp ho c).2.2.2.1 r hc).elim
      (fun e => hu (e ▸ hr)) (fun e => hv (e ▸ hr))
  let c := l x
  have hx' : (cut11 σ l p c).Dom x := (cut_dom11 h.fit.inst hl hp ho c x).mpr ⟨hx, rfl⟩
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ← hg.cancels h.inst hp ho hx',
    ← hm.cancels h.inst hp ho hx']
  constructor
  · intro e
    apply Classical.byContradiction
    intro hn
    exact no (!c) ((hm.other h.inst hp ho).mpr hn) (by rwa [Bool.not_not])
  exact fun h0 => Classical.byContradiction fun e => no c h0 ((hg.other h.inst hp ho).mpr e)

#print axioms pair_phases

end Equality
end KnuthNet
