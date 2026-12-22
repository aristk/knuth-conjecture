import KnuthConjecture.Network.PaidRank

set_option autoImplicit false

/-! # Affine inputs that control the answer -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m : Net} {l : Sig} {i j q p : Nat} {g : Box}

theorem Runs.blocking_cut (h : Runs σ.Dom (KnuthNet.target σ) n) (hi : Inst11 σ)
    (hl : BoolLinearForm l) (hv : Same σ.Dom (n.port i) l)
    (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads i) :
    ∃ b, Fixed (cut11 σ l p b).Dom (n.port g.dst) := by
  let k := if g.a = i then g.b else g.a
  have op : Op σ.Dom true (n.port i) (n.port k) (n.port g.dst) := by
    have hh := h.sound g hg
    unfold Box.ok at hh
    rw [hc] at hh
    unfold k
    split
    · rename_i e; rw [← e]; exact hh
    · rename_i e; rw [Or.resolve_left hr (Ne.symm e)]; exact hh.swap
  obtain ⟨b,d,hs⟩ := (show ∃ b d : Bool, Same σ.Dom (n.port g.dst)
    (fun z => (xor b (n.port i z)) && (xor d (n.port k z))) from op)
  obtain ⟨c,he⟩ := hv.phase
  refine ⟨xor c b,?_⟩
  have cut := cut_dom11 hi hl hp ho (xor c b)
  apply (hs.restrict (fun z hz => ((cut z).mp hz).1)).fixed
  refine ⟨false,fun z hz => ?_⟩
  obtain ⟨hz,eq⟩ := (cut z).mp hz
  simp [he _ hz,eq]

theorem Runs.affine_length (h : Runs σ.Dom (KnuthNet.target σ) n) (hi : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (ha : ∀ t ∈ n.X, Affine σ.Dom (n.port t))
    (hr : j ∈ σ.Re) (ht : i ∈ n.X) (he : Same σ.Dom (n.port i) (coord j)) :
    σ.Fp.length ≤ n.X.length := by
  classical
  let f (t : Nat) := if t = i then coord j else
    if em : t ∈ n.X then Classical.choose (ha t em) else coord j
  have good (t) (e : t ∈ n.X) : BoolLinearForm (f t) ∧ Same σ.Dom (n.port t) (f t) := by
    by_cases ne : t = i
    · subst t
      simp only [f,ite_true]
      exact ⟨coordinateEvaluation_boolLinear _,he⟩
    simp only [f,ne,ite_false,dite_eq_left e]
    exact Classical.choose_spec (ha _ e)
  have hc : Controls σ (n.X.map f) := by
    constructor
    · intro t hmem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
      exact (good _ hk).1
    intro z hz h0 x hx
    have hy := dom_translate hx hz
    apply h.agree hx hy
    intro t e
    apply (good t e).2.agree hx hy
    rw [(good t e).1.map_xor,h0 _ (List.mem_map_of_mem e),Bool.xor_false]
  have hp := hc.rank hi hk (.inr ⟨j,hr,List.mem_map.mpr ⟨i,ht,by simp [f]⟩⟩)
  simpa using hp

theorem affine_pivot (hl : BoolLinearForm l) (hv : ¬Fixed σ.Dom l) :
    ∃ p ∈ σ.Fp, l (σ.dir p) = true := by
  apply Classical.byContradiction
  intro hn
  have hz : ∀ d ∈ chartDirs σ.Fp σ.dir, l d = false := by
    intro d hd
    obtain ⟨p,hmem,rfl⟩ := List.mem_map.mp hd
    exact Bool.eq_false_iff.mpr fun e => hn ⟨p,hmem,e⟩
  apply hv
  refine ⟨l σ.x0,?_⟩
  rintro x ⟨mask,rfl⟩
  change l (xorDir σ.x0 (spanShift (chartDirs σ.Fp σ.dir) mask)) = _
  rw [hl.map_xor,lin_span_zero11 hl _ hz mask,Bool.xor_false]

#print axioms Runs.affine_length
#print axioms Runs.blocking_cut

end KnuthNet
