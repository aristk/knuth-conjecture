import KnuthConjecture.Network.TrioChoice

set_option autoImplicit false

/-! # Strict inequalities after fixing a freely variable sign -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem three_independent (hi : Inst37 σ) (hf : σ.Fp.length = 3) (hm : σ.Re.length = 3)
    (hu : ¬Balanced σ) : Strict σ := by
  intro n hn
  have hp : phi11 σ = 12 := by rw [phi11,hi.noAux,hf,hm];rfl
  apply Int.le_of_not_gt
  intro low
  obtain ⟨m,ho,hb,hv⟩ := hn.best (nonconstant hi (by omega))
  obtain ⟨a,ha⟩ := ho.src.reads
  have := (ho.toOpt.fit (inst11_of_inst37 hi)).two_inputs hi (by omega)
  have := (ha.span ho.run hi (by omega) (.inl (by omega))).length
  change m.gates + m.X.length ≤ n.price at hv
  have hh := ho.toOpt.cube_bound hb hi (by omega) (by omega) (by unfold Net.surplus;omega)
    (hf.symm ▸ KnuthMenu.kLower_three)
  exact hu (hh.2 (by omega))

namespace Equality
variable (h : Equality σ n a)
include h

theorem free_index (ht : TriangleFree σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) :
    σ.Re.length + 4 ≤ 2 * σ.Fp.length := by
  apply Nat.le_of_not_gt
  intro low
  have idx : σ.Re.length + 3 = 2 * σ.Fp.length := by omega
  obtain ⟨hd,hf,hb,_⟩ := h.three_size idx
  obtain ⟨G,V,o,H⟩ := h.unfolded (by omega)
  have he := h.price
  unfold Net.price at he
  have read : Three.Reading σ n a G V o := ⟨h.inst,h.free hd,fun _ => h.read_real,
    H.active,by rw [H.length];omega,H.value⟩
  obtain ⟨_,_,_,_,_,_,hu,_⟩ := read.classify h idx
  exact hu.direct.rel.not_free ht

theorem free_strict (ip : Below Sharp σ) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length)
    (hb : Balanced σ) (pr : Primary σ n q (a q) p) (hs : Solo σ (a q) z) (b : Bool) :
    Strict (cut11 σ (input11 (a q)) p b) := by
  by_cases high : 18 ≤ phi11 σ
  · exact h.solo_strict ip high hk hb b pr hs
  have := h.large
  have := phi_even11 σ
  have he : phi11 σ = 16 := by omega
  let τ := cut11 σ (input11 (a q)) p b
  obtain ⟨_,hz,hv⟩ := primary_forms h.inst (balanced_free h.fit.inst hb) pr.real pr.pivot pr.odd b
  have hc : Inst11 τ := cut_inst11 h.fit.inst _ pr.pivot b
  have eq : phi11 τ = 12 := by rw [hv,he];rfl
  have clean : Inst37 τ := inst37_of_inst11 hc (hc.accepts (by omega)) hz
  have hd : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ pr.pivot b
  have := h.span.length
  have := h.read_count
  rw [phi11,h.inst.noAux] at he
  rw [phi11,clean.noAux] at eq
  apply three_independent clean (by omega) (by omega)
  intro bal
  have bias0 : bias σ % 3 = 0 := hb.1
  have bias1 : bias τ % 3 = 0 := bal.1
  rw [primary_bias h.fit.inst pr.real pr.pivot pr.odd] at bias1
  rcases signZ_pm (xor (σ.sign (a q)) b) with h | h <;> omega

theorem free_common (ip : Below Sharp σ) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length)
    (hb : Balanced σ) (hq : q ∈ n.X) (hs : Solo σ (a q) z) (hd : 2 ≤ n.d q) :
    n.d q = 2 ∧ ¬AndInput n q := by
  obtain ⟨p,pr⟩ := h.reads.primary h.inst h.opt h.basic hq
  have strict (b) := h.free_strict ip hk hb pr hs b
  have fee (b) := (primary_forms h.inst (balanced_free h.fit.inst hb) pr.real pr.pivot pr.odd b).2.2
  have := h.price
  have := h.large
  constructor
  · have := fee false
    obtain ⟨m,_,hm,_,_,hl⟩ := pr.restrict false (by omega)
    have := strict false _ hm
    omega
  rintro ⟨g,hg,hc,hr⟩
  obtain ⟨b,hf⟩ := pr.blocking_side hg hc hr
  have := fee b
  obtain ⟨m,hm,hl⟩ := pr.block_repeated hg hd (by omega) hf
  have := strict b _ hm
  omega

end Equality
end KnuthNet
