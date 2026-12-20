import KnuthConjecture.Network.MainInduction

set_option autoImplicit false

/-! # Exact four-unit cuts at a primary of degree three -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {q i j u p : Nat}
  {f : Wiring} {b : Bool}

structure HighRead (σ : State145) (n : Net) (a : Nat → Nat) (q p : Nat) : Prop
    extends Equality σ n a where
  below : Below RankClaims σ
  big : 22 ≤ phi11 σ
  free : TriangleFree σ
  prim : Primary σ n q (a q) p
  three : n.d q = 3

theorem MainCase.degree (h : MainCase σ n a) (hq : q ∈ n.X) :
    1 ≤ n.d q ∧ (n.d q ≤ 2 ∨ ∃ p, HighRead σ n a q p) := by
  obtain ⟨p,hp⟩ := h.reads.primary h.inst h.opt h.basic hq
  have := h.big
  have := h.price
  have := hp.degree h.lowerIH (by omega)
  refine ⟨List.count_pos_iff.mpr (h.basic.used _ hq),?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro hn
  exact ⟨p,h.toEquality,h.below,h.big,h.free,hp,by omega⟩

namespace HighRead

variable (h : HighRead σ n a q p)
include h

theorem full : FullCharge σ n a q := by
  have := h.price
  have := h.three
  exact ⟨h.inst,h.opt,h.basic,h.reads,h.lowerIH,h.big,h.prim.input,by omega⟩

theorem linear : ∀ g ∈ n.G, g.reads q → g.conj = false :=
  fun g hg hr => h.prim.no_and h.lowerIH (by have := h.big; omega) h.full.cost g hg
    (hr.imp Eq.symm Eq.symm)

theorem slice (b : Bool) :
    let τ := cut11 σ (input11 (a q)) p b
    Face σ τ (input11 (a q)) b ∧ ¬TriangleFree τ ∧
      ∃ m k f, Projected τ n m k a q f ∧ Ports τ k a := by
  intro τ
  have hp := h.big
  have g := h.prim
  have hd := g.four h.below.sharp (by omega) h.free h.full.cost
  have hs := (isolated_of_free h.free g.real).primary h.inst g.real (by omega) g.pivot g.odd b
  have hf : Face σ τ (input11 (a q)) b :=
    Face.cut h.inst h.free (coordinateEvaluation_boolLinear _) g.pivot g.odd hs.clean
  have ht : phi11 τ = phi11 σ - 4 := hs.price
  have hr : τ.Fp.length < σ.Fp.length := Nat.le_of_eq hs.rank
  have := h.three
  have nc := nonconstant h.inst (by omega)
  have old := hf.sub
  have ans : ∀ x, τ.Dom x → target τ x = target σ x := fun x hx =>
    (old.inst.pre.output hx).symm.trans ((old.target x hx).trans (h.fit.inst.pre.output (old.dom x hx)))
  obtain ⟨m,k,f,pr⟩ := h.project_one (τ := τ) g.input hs.clean (by omega) hr (by omega)
    old.dom ans (g.fixed b) (fun _ hi hn => (hs.real _).mpr ⟨h.read_real (List.mem_map_of_mem hi),
      fun e => hn (h.reads.injective h.opt nc hi g.input e)⟩)
  exact ⟨hf,fun e => (primary_triangle h.inst h.free g.real g.pivot g.odd b).mp e hd,
    m,k,f,pr,h.below.ports _ hs.clean hr _ _ pr.eq⟩

theorem contact (hf : Face σ τ (input11 (a q)) b) (pr : Projected τ n m k a q f)
    (ht : Mounted τ k a u i j) :
    i ∈ n.X ∧ q ≠ i ∧ n.d i = 1 ∧ Contact n q i := by
  obtain ⟨g,hg,hc,hi,_⟩ := ht.shared
  exact h.full.contact hf ht.direct pr.trace (pr.inputs ▸ ht.left) pr.zero
    ⟨_,pr.gates ▸ hg,hc,hi⟩

theorem unread (hf : Face σ τ (input11 (a q)) b) (pr : Projected τ n m k a q f)
    (ht : Mounted τ k a u i j) : u ∉ n.X.map a := by
  intro hm
  obtain ⟨t,ht',et⟩ := List.mem_map.mp hm
  have ne : t ≠ q := by
    rintro rfl
    exact hf.outside (ht.direct.rel.real _ (by simp : u ∈ [u,a i,a j])) et.symm
  exact ht.unread (List.mem_map.mpr ⟨t,by rw [pr.inputs,pr.trace.inputs]
                                          exact mem_omit.mpr ⟨ht',by simp [ne]⟩,et⟩)

theorem triangle (b : Bool) :
    let τ := cut11 σ (input11 (a q)) p b
    ∃ m k f u i j, Face σ τ (input11 (a q)) b ∧ Projected τ n m k a q f ∧
      Ports τ k a ∧ Mounted τ k a u i j := by
  intro τ
  obtain ⟨hf,hnt,m,k,f,pr,ports⟩ := h.slice b
  obtain ⟨_,_,_,hr⟩ := exists_triple hf.clean hnt
  obtain ⟨_,_,_,ht,_⟩ := ports _ (hr.real _ List.mem_cons_self) hr.not_isolated
  exact ⟨m,k,f,_,_,_,hf,pr,ports,ht⟩

end HighRead

#print axioms HighRead.triangle
#print axioms HighRead.contact

end KnuthNet
