import KnuthConjecture.Network.NoFiveSection

set_option autoImplicit false

/-! # The identities of all translates in an exact family -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

theorem _root_.KnuthChart.GuardForm.separate {W : List Nat} (h : GuardForm σ τ W t)
    (hi : Inst11 σ) (ht : Inst11 τ) (sub : τ.S ⊆ σ.S)
    (hf : Frozen σ τ W) (hp : Phases σ τ) (he : i ∈ W) (hj : j ∈ W) (ne : i ≠ j) :
    ∃ z, Changes σ τ t z ∧ z i = true ∧ z j = false := by
  rcases h with rfl | ⟨A,nd,hs,hl,h⟩
  · obtain ⟨z,hz,hc,eq⟩ := hf.choose hi ht sub hp (unitDir i)
    exact ⟨z,⟨hz,rfl,hc⟩,by simp [eq i he,unitDir],by simp [eq j hj,unitDir,ne.symm]⟩
  by_cases ha : i ∈ A
  · obtain ⟨k,hk,ki,kj⟩ := third_of_large nd hl i j
    obtain ⟨z,hz,hc,eq⟩ := hf.choose hi ht sub hp (xorDir (unitDir i) (unitDir k))
    refine ⟨z,⟨hz,?_,hc⟩,by simp [eq i he,xorDir,unitDir,ki.symm],
      by simp [eq j hj,xorDir,unitDir,ne.symm,kj.symm]⟩
    rw [h _ hz hc,par_congr (fun _ e => eq _ (hs e)),(parityOver_boolLinear _).map_xor,
      count_unit,count_unit,count_once nd ha,count_once nd hk,Bool.xor_self]
  obtain ⟨z,hz,hc,eq⟩ := hf.choose hi ht sub hp (unitDir i)
  refine ⟨z,⟨hz,?_,hc⟩,by simp [eq i he,unitDir],by simp [eq j hj,unitDir,ne.symm]⟩
  rw [h _ hz hc,par_congr (fun _ e => eq _ (hs e)),count_unit,List.count_eq_zero.mpr ha]
  rfl

structure Multi (σ τ : State145) (t : Sig) (F : Int) (W : List Nat) : Prop
    extends Family σ τ t F where
  fixed : Frozen σ τ W
  many : 3 ≤ W.length
  guard : Guarded σ τ W t

variable {F : Int} {W : List Nat} {s : Sig} {c : Int} {w : Bits}

namespace Multi
variable (h : Multi σ τ t F W)
include h

theorem tight : F = 0 := h.exact h.fixed h.many h.guard

theorem distinct : DistinctOn (Changes σ τ t) W := by
  have act {i j} (hi : i ∈ W) (hj : j ∈ W) (ne : i ≠ j) :=
    h.guard.1.separate (inst11_of_inst37 h.inst) h.sub.inst h.trail.subset h.fixed
      (h.phases h.tight) hi hj ne
  constructor
  · intro i hi
    obtain ⟨j,hj,ne,_⟩ := third_of_large h.fixed.nd h.many i i
    obtain ⟨z,hz,ho,_⟩ := act hi hj ne.symm
    exact ⟨z,hz,ho⟩
  intro i hi j hj ne
  obtain ⟨z,hz,ho,hf⟩ := act hi hj ne
  exact ⟨z,hz,by simp [ho,hf]⟩

theorem nonexceptional (he : phi11 τ = 14) : ¬Relates τ τ.Re :=
  h.ordinary h.fixed h.many h.guard he

end Multi

/-- All coherent translates attain the price bound, with independent
frequencies for the frozen signs. This also covers a single frozen sign. -/
structure ExactFamily (σ τ : State145) (t : Sig) (F : Int) (W : List Nat) : Prop
    extends Family σ τ t F where
  fixed : Frozen σ τ W
  tight : F = 0
  distinct : DistinctOn (Changes σ τ t) W
  nonexceptional : phi11 τ = 14 → ¬Relates τ τ.Re

theorem Multi.toExact (h : Multi σ τ t F W) : ExactFamily σ τ t F W :=
  ⟨h.toFamily,h.fixed,h.tight,h.distinct,h.nonexceptional⟩

namespace ExactFamily
variable (h : ExactFamily σ τ t F W)
include h

theorem aligned (hz : Changes σ τ t z)
    (hr : Presents τ ρ τ.Re (xorDir τ.sign z) (movedBias σ τ W z)) : Aligned ρ := by
  have he : phi11 ρ = phi11 τ := by rw [hr.phi,phi11,h.clean.noAux];omega
  have hp := h.residual.large
  have hi := hr.clean (by omega)
  obtain ⟨m,hm,hc⟩ := h.inputs h.fixed hz.1 hz.2.1 hz.2.2 hr
  have := h.tight
  by_cases high : 16 ≤ phi11 τ
  · have hd : ρ.Fp.length < σ.Fp.length := hr.rank ▸ h.rank
    obtain ⟨k,a,hk,_⟩ := h.below.lower.equality h.below.lower.fullRank hi hd
      (by omega) hm (by omega)
    exact h.below.balance _ hi hd k a hk
  have := phi_even11 τ
  rcases (h.residual.small (by omega)).2.1 with ⟨e,hd,hl⟩ | ⟨e,hd,hl⟩
  · have dim := hr.rank.trans hd
    have len := hr.real ▸ hl
    exact aligned_of_balanced hi (independent_balanced hi (len.trans dim.symm)
      (hm.three_bias hi dim len (by omega)))
  apply aligned_fourteen hi (hr.rank.trans hd) (hr.real ▸ hl)
  · intro rel
    apply h.nonexceptional e
    refine ⟨h.clean.normal.Renodup,fun _ e => e,?_⟩
    intro p hp
    rw [← hr.real]
    exact rel.direction (hr.shift.mpr (generator _ hp))
  intro strict
  have := strict _ hm
  omega

end ExactFamily

end KnuthNet
