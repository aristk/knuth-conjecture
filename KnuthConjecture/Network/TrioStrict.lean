import KnuthConjecture.Network.TrioOpposite

set_option autoImplicit false

/-! # A strict lower bound on the remaining signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem price' : phi11 ρ = (l.price : Int) + 6 := by
  have fee := h.trace.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero,h.once,h.zero] at fee
  have := h.res.cost
  have := h.merged.price
  have := (h.exact (m := l) (by have := h.big';omega) h.optimal.run h.labels (by omega)).1
  have := h.price
  have := h.fee
  omega

theorem equality : ∃ k, Equality ρ k a ∧ k.X = l.X ∧ k.d i = l.d i ∧ k.G = l.G := by
  obtain ⟨k,ho,hb,pr,hv,_,gl⟩ :=
    h.optimal.tidy_track (nonconstant h.clean (by have := h.high';omega)) h.optimal.run.holds
  have read : Reads ρ k a := by
    intro w hw
    rw [Net.port,hv]
    exact h.labels _ (gl.inputs ▸ hw)
  have ih := (h.below.earlier h.smaller).lower
  exact ⟨k,⟨h.clean,h.high',by rw [pr,h.price'],ho,hb,read,ih,ih.fullRank⟩,gl.inputs,
    gl.degree (List.mem_append_left _ (gl.inputs.symm ▸ h.common)),gl.gates⟩

theorem index' : ρ.Re.length + 4 ≤ 2 * ρ.Fp.length := by
  obtain ⟨_,eq,_⟩ := h.equality
  apply eq.free_index h.free'
  have := h.index
  have := h.rank
  have he := h.fee
  rw [phi11,phi11,h.inst.noAux,h.clean.noAux] at he
  omega

theorem ports' : l.d i = 2 ∧ ¬AndInput l i := by
  obtain ⟨k,eq,hx,hd,hg⟩ := h.equality
  obtain ⟨_,hs⟩ := h.solo
  have := eq.free_common (h.below.earlier h.smaller).sharp h.index' h.balanced
    (hx.symm ▸ h.common) hs (by rw [hd];exact h.heavy_left)
  rw [hd,AndInput,hg] at this
  exact this

theorem end_cut : ∃ μ z, Inst37 μ ∧ Strict μ ∧ phi11 μ = phi11 ρ - 4 ∧
    (∀ v ∈ l.X.erase i, a v ∈ μ.S) ∧
    (∀ x, μ.Dom x → OppositeSide τ (a i) (a j) (a u) (xorDir x z)) ∧
    ∀ x, μ.Dom x → target μ x = target τ (xorDir x z) := by
  obtain ⟨k,eq,hx,_,_⟩ := h.equality
  obtain ⟨p,pr⟩ := eq.reads.primary h.clean eq.opt eq.basic (hx.symm ▸ h.common)
  obtain ⟨_,solo⟩ := h.solo
  let c := xor (τ.sign (a i)) (!triple τ (a i) (a j) (a u))
  let μ := cut11 ρ (input11 (a i)) p c
  obtain ⟨old,hz,price⟩ := primary_forms h.clean h.free' h.kept pr.pivot pr.odd c
  have cost : phi11 μ = phi11 ρ - 4 := price
  have sub : Sub ρ μ := X11.netCutSub eq.fit.inst (coordinateEvaluation_boolLinear _) pr.pivot pr.odd c
  have clean := inst37_of_inst11 sub.inst (sub.inst.accepts (by have := h.high';omega)) hz
  obtain ⟨z,ht,zi,zu,off⟩ := h.pair_outer
  refine ⟨μ,z,clean,eq.free_strict (h.below.earlier h.smaller).sharp h.index' h.balanced
    pr solo c,cost,?_,?_,?_⟩
  · intro v hv
    obtain ⟨ne,hv⟩ := h.optimal.run.lin.inputs.mem_erase_iff.mp hv
    have nd : a v ≠ a i := fun e => ne (h.labels.injective h.optimal
      (nonconstant h.clean (by have := h.high';omega)) hv h.common e)
    exact clean.normal.realSub _ ((old _).mpr ((List.mem_erase_of_ne nd).mpr (h.labels _ hv).1))
  · intro x hv
    obtain ⟨hm,he⟩ := (h.cut x).mp (sub.dom _ hv)
    refine ⟨dom_translate hm ht,?_⟩
    rw [← he]
    simp [signBit,xorDir,zu]
  intro x hv
  obtain ⟨hm,he⟩ := (h.cut x).mp (sub.dom _ hv)
  have xi : x (a i) = c :=
    ((cut_dom11 eq.fit.inst (l := input11 (a i)) (coordinateEvaluation_boolLinear _)
      pr.pivot pr.odd c _).mp hv).2
  rw [(restriction_of_sub eq.fit.inst sub _ hv).2,h.output _ (sub.dom _ hv)]
  exact FlipPair.cancel h.face.clean h.member h.rotate.swap.member h.rotate.ne
    (by rw [he];simp [signBit,xorDir,xi,c]) zi zu off

end TrioProjection
end KnuthNet
