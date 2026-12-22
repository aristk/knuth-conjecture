import KnuthConjecture.Network.QuietChart

set_option autoImplicit false

/-! # Test the all-ones labelling on any complementary pair of rows -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality
variable {v y : Bits}

namespace Equality
variable (h : Equality σ n a)
include h

theorem flip_answer (hb : Balanced σ) (hv : σ.Dom v) (hy : σ.Dom y)
    (hi : ∀ i ∈ n.X, xor (n.v v i) (n.v y i) = true) :
    target σ v = target σ y := by
  obtain ⟨z,hz,hf⟩ := balanced_flip h.fit.inst hb
  have eq : xorDir v z = y := by
    refine h.separates _ (dom_translate hv hz) _ hy ?_
    intro l hl
    have := (h.reads.delta hz hv _ hl).trans (hf _ (h.read_real (List.mem_map_of_mem hl)))
    exact Bool.xor_right_inj.mp (this.trans (hi l hl).symm)
  subst y
  exact flip_target h.fit.inst hb _ hf

theorem labelled (hb : Balanced σ) (hv : σ.Dom v) (hy : σ.Dom y)
    (hi : ∀ i ∈ n.X, xor (n.v v i) (n.v y i) = true)
    (hg : ∀ g ∈ n.G, g.conj = true → n.v v g.a = n.v y g.a ∧ n.v v g.b = n.v y g.b) :
    LA n := by
  exact ⟨_,h.fit.run.labels hv hy hg,hi,(h.fit.run.result.diff hv hy).symm.trans
    (by rw [h.flip_answer hb hv hy hi,Bool.xor_self])⟩

theorem transfer_la (hb : Balanced σ) (hm : Equality σ m a) (hc : SameAnd n m)
    (hl : LA m) : LA n := by
  obtain ⟨z,hz,hf⟩ := balanced_flip h.fit.inst hb
  obtain ⟨w,hw,hi,_⟩ := hl
  have hx := base σ
  have hy := dom_translate hx hz
  have he := hw.diff hm.fit.run hx hy fun i ed => (hm.reads.delta hz hx i ed).trans
    ((hf _ (hm.read_real (List.mem_map_of_mem ed))).trans (hi i ed).symm)
  refine h.labelled hb hx hy (fun i ed => (h.reads.delta hz hx _ ed).trans
    (hf _ (h.read_real (List.mem_map_of_mem ed)))) ?_
  intro g hg hg'
  obtain ⟨ha',hb'⟩ := hc.signals g hg hg'
  have hu := (hc.mem hg').mpr hg
  obtain ⟨ea,eb⟩ := (hw.gates _ hu).2 hg'
  obtain ⟨ra,rb⟩ := box_refs hu m.o
  change n.port g.a _ = n.port g.a _ ∧ n.port g.b _ = n.port g.b _
  rw [← ha',← hb']
  exact ⟨bxor_false145 ((he _ (hm.fit.run.chain.cover _ ra)).trans ea),
    bxor_false145 ((he _ (hm.fit.run.chain.cover _ rb)).trans eb)⟩

end Equality
end KnuthNet
