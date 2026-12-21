import KnuthConjecture.Network.TinyTriangle

set_option autoImplicit false

/-! # Exact restrictions in a balanced equality without complement labels -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

theorem FaceNet.classify (h : FaceNet σ n a) (ht : ¬TriangleFree σ) : Aligned σ ∧ Ports σ n a := by
  rcases h.range with he | ⟨hd,hm,hn⟩
  · have eq : Equality σ n a := ⟨h.inst,by omega,h.price,h.opt,h.basic,h.reads,
      h.below.lower,h.below.lower.fullRank⟩
    exact eq.triangles ht h.below
  obtain ⟨ha,u,i,j,hm'⟩ := h.tiny hd hm hn
  exact ⟨ha,hm'.single h.inst (by omega)⟩

/-- Only one small case needs separate projections, at potential
    eighteen with a free sign. -/
structure Obstructed (σ : State145) (n : Net) (a : Nat → Nat) : Prop extends Equality σ n a where
  below : Below RankClaims σ
  balanced : Balanced σ
  range : (22 ≤ phi11 σ ∧ σ.Re.length + 5 ≤ 2 * σ.Fp.length) ∨
    (σ.Fp.length = 5 ∧ σ.Re.length = 6 ∧ ∃ t v, Solo σ t v)

namespace Obstructed
variable (h : Obstructed σ n a)
include h

theorem free : TriangleFree σ := balanced_free h.fit.inst h.balanced

theorem big : 18 ≤ phi11 σ := by
  rcases h.range with he | ⟨hd,hm,_⟩
  · exact Int.le_trans (by decide) he.1
  rw [phi11,h.inst.noAux,hd,hm]; decide

theorem index4 : σ.Re.length + 4 ≤ 2 * σ.Fp.length := by
  rcases h.range with ⟨_,he⟩ | ⟨hd,hm,_⟩ <;> omega

theorem varies : ¬Fixed σ.Dom (target σ) := nonconstant h.inst (by have := h.big; omega)

theorem cut (pr : Primary σ n q (a q) p) (b : Bool) :
    IsolatedCut σ (cut11 σ (input11 (a q)) p b) (a q) (xor (σ.sign (a q)) b) :=
  (isolated_of_free h.free pr.real).primary h.inst pr.real h.big pr.pivot pr.odd b

theorem range_after (hs : IsolatedCut σ τ x b) :
    18 ≤ phi11 τ ∨ (τ.Fp.length = 4 ∧ τ.Re.length = 5 ∧ ¬Relates τ τ.Re) := by
  have hc := hs.price
  rcases h.range with ⟨he,_⟩ | ⟨hd,hm,y,v,hv⟩
  · exact .inl (by omega)
  rw [phi11,phi11,h.inst.noAux,hs.clean.noAux] at hc
  have := hs.rank
  have len : τ.Re.length = 5 := by omega
  refine .inr ⟨by omega,len,?_⟩
  intro rel
  obtain ⟨z,hz,hf⟩ := balanced_flip h.fit.inst h.balanced
  by_cases ne : y = x
  · subst y
    have hh := rel.direction (hs.cut.shift.mpr ⟨hv.shift.add hz,
      by simp [xorDir,hv.flip,hf _ hv.real]⟩)
    have all (t) (ht : t ∈ τ.Re) : xorDir v z t = true := by
      obtain ⟨he,ne⟩ := (hs.real _).mp ht
      simp [xorDir,hv.rest _ he ne,hf _ he]
    rw [parityOver_filter145,List.filter_eq_self.mpr all,len] at hh
    contradiction
  have hx : x ∈ σ.Re := by
    apply Classical.byContradiction
    intro hn
    have := nodup_length_le145 _ _ h.inst.normal.Renodup
      (show σ.Re ⊆ τ.Re from fun t ht => (hs.real t).mpr ⟨ht,fun e => hn (e ▸ ht)⟩)
    omega
  have hh := rel.direction (hs.cut.shift.mpr ⟨hv.shift,hv.rest _ hx (Ne.symm ne)⟩)
  have he (t) (ht : t ∈ τ.Re) : v t = unitDir y t := by
    by_cases e : t = y
    · simp [e,hv.flip,unitDir]
    simp [unitDir,hv.rest _ ((hs.real _).mp ht).1 e,e]
  rw [par_congr he,count_unit,count_once rel.nd ((hs.real _).mpr ⟨hv.real,ne⟩)] at hh
  contradiction

theorem due (hs : IsolatedCut σ τ x b) (ht : Fit τ m) :
    phi11 τ ≤ (m.price : Int) + 6 := by
  have hh := h.below.lower _ hs.clean (Nat.le_of_eq hs.rank) m ht
  apply hh.resolve_right
  rintro ⟨ex,_⟩
  rcases h.range_after hs with ht | ⟨_,_,hn⟩
  · have := ex.phi hs.clean; omega
  exact hn ⟨hs.clean.normal.Renodup,fun _ e => e,ex.relation⟩

theorem exact (hs : IsolatedCut σ τ x b) (read : Reads τ m a)
    (run : Runs τ.Dom (target τ) m) (price : (m.price : Int) + 6 ≤ phi11 τ) :
    Opt τ.Dom (target τ) (Input τ) m := by
  apply (read.fit (inst11_of_inst37 hs.clean) run).opt_of_low
    (nonconstant hs.clean (by have := h.big; have := hs.price; omega))
  intro k hk
  have := h.due hs hk
  omega

end Obstructed
end KnuthNet
