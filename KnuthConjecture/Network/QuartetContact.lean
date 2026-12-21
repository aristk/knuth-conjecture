import KnuthConjecture.Network.QuartetFace

set_option autoImplicit false

/-! # A contact with the blocked primary forces a negative quartet -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {t i j u : Nat} {b : Bool}

theorem Face.lone (h : Face σ τ (input11 t) b) (hd : Direct τ u i j)
    (hf : FlipPair σ t u) : ∀ l ∈ τ.Re, l ∉ [u,i,j] → Isolated τ l := by
  intro l hl hn
  apply Classical.byContradiction
  intro he
  obtain ⟨r,s,hr⟩ := triangle_of_linked h.clean hl he
  obtain ⟨v,hv,et,_,rest⟩ := hf
  have zero {k} (hk : k ∈ τ.Re) (ne : k ≠ u) := rest _ (h.old _ hk) (h.outside hk) ne
  have er : r ≠ u := by
    intro e
    exact hn (hd.group h.clean (by simp [e]) (hr.perm (.swap _ _ _))).1
  have es : s ≠ u := by
    intro e
    exact hn (hd.group h.clean (by simp [e])
      (hr.perm (List.perm_middle (l₁ := [l,r]) (l₂ := [])))).1
  have eq := h.frequency (h.old _ hr.pair.left) (h.old _ hr.pair.right) (h.old _ hl)
    (fun _ hz => hr.pair.dir (coordinateEvaluation_boolLinear _) hz) hv
  simp [input11,zero hl (fun e => hn (by simp [e])),zero hr.pair.left er,
    zero hr.pair.right es,et] at eq

theorem Face.complete_flip (h : Face σ τ (input11 t) b)
    (real : ∀ l, l ∈ τ.Re ↔ l ∈ σ.Re ∧ l ≠ t)
    (ha : Aligned τ) (hd : Direct τ u i j) (hf : FlipPair σ t u) (hb : bias σ % 3 = 0) :
    Balanced σ := by
  have lone := h.lone hd hf
  obtain ⟨v,hv,et,_,rest⟩ := hf
  obtain ⟨z,hz,hz'⟩ := ha.even
  let a := xorDir v z
  have ha : Shift σ a := hv.add (hz.lift h.sub.dom)
  obtain ⟨w,hw,ei,ej,ew⟩ := hd.choose (!a i) (!a j)
  let d := xorDir a w
  have hv' : Shift σ d := ha.add (hw.lift h.sub.dom)
  have kt : d t = true := by
    have ez : z t = false := h.zero hz
    have e : w t = false := h.zero hw
    simp [d,a,xorDir,ez,e,et]
  have ki : d i = true := by simp [d,xorDir,ei]
  have kj : d j = true := by simp [d,xorDir,ej]
  have ku : d u = true := by
    have eq := h.frequency (h.old _ hd.rel.pair.left) (h.old _ hd.rel.pair.right)
      (h.old _ (hd.rel.real _ List.mem_cons_self))
      (fun _ hz => hd.rel.pair.dir (coordinateEvaluation_boolLinear _) hz) hv'
    simpa [input11,ki,kj,kt] using eq
  apply balanced_of_shift (inst11_of_inst37 h.inst) hb hv'
  intro l hl
  by_cases e : l = t
  · exact e.symm ▸ kt
  have hm := (real l).mpr ⟨hl,e⟩
  by_cases h' : l ∈ [u,i,j]
  · simp at h'
    rcases h' with rfl | rfl | rfl <;> assumption
  simp [d,a,xorDir,ew l hm h',hz' _ hm (lone _ hm h'),rest _ hl e (fun e => h' (by simp [e]))]

theorem _root_.KnuthNet.Ports.direct {n : Net} {a : Nat → Nat} (h : Ports τ n a) (hi : Inst37 τ)
    (hr : Relates τ [u,i,j]) : Direct τ u i j := by
  obtain ⟨_,_,_,hm,mem⟩ := h u (hr.real _ List.mem_cons_self) hr.not_isolated
  exact hm.direct.of_group hi mem hr

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q p i j u : Nat}
  {g : Box} {b : Bool}

structure ExactBlock (σ τ : State145) (n : Net) (a : Nat → Nat) (q p : Nat) (b : Bool) : Prop
    extends MainCase σ n a where
  prim : Primary σ n q (a q) p
  chart : τ = cut11 σ (input11 (a q)) p b
  unbalanced : ¬Balanced σ
  aligned : Aligned τ
  direct : ∀ {r s t}, Relates τ [r,s,t] → Direct τ r s t

theorem RepeatedAnd.exact (h : RepeatedAnd σ τ n a q g p b) : ExactBlock σ τ n a q p b := by
  obtain ⟨_,_,_,pr⟩ := h.project
  exact ⟨h.toMainCase,h.prim,h.chart,h.unbalanced,h.aligned,(h.ports_after pr).direct h.cut.clean⟩

namespace ExactBlock

variable (h : ExactBlock σ τ n a q p b)
include h

theorem cut : IsolatedCut σ τ (a q) (xor (σ.sign (a q)) b) := by
  rw [h.chart]
  exact (isolated_of_free h.free h.prim.real).primary h.inst h.prim.real
    (by have := h.big; omega) h.prim.pivot h.prim.odd b

theorem face : Face σ τ (input11 (a q)) b := by
  have := h.cut.clean
  rw [h.chart] at this ⊢
  exact Face.cut h.inst h.free (coordinateEvaluation_boolLinear _) h.prim.pivot h.prim.odd this

theorem negative (hd : Direct τ u (a i) j) (hi : i ∈ n.X)
    (hc : Contact n q i) : NegativeFour σ u (a i) j (a q) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨W,hw⟩ := h.face.quartet h.prim.real hd
  have hp := h.big
  obtain ⟨ρ,hr,real,rank,price,free,nb,sub,ans,same⟩ := hw.merge (by omega) h.unbalanced hn
  have nc := nonconstant h.inst (by omega)
  have ne : q ≠ i := fun e => h.face.outside hd.rel.pair.left (congrArg a e.symm)
  have run := (h.opt.run.restrict sub).target (Same.of_eq ans)
  have read (l) (hl : l ∈ n.X) := (h.reads _ hl).2.restrict sub
  have nr := nonconstant hr (by omega)
  obtain ⟨k,hk,hx,hv,pv,no⟩ := run.identify h.prim.input hi ne
    ((read i hi).trans (same.trans (read q h.prim.input).symm)) nr
  have other : Same ρ.Dom (coord u) (coord j) := by
    apply Same.of_diff
    intro x hx y hy
    have e := hw.relation _ (difference_direction (sub _ hx) (sub _ hy))
    have ev := same.diff hx hy
    change xorDir x y (a i) = xorDir x y (a q) at ev
    rw [ev,Bool.xor_comm] at e
    exact (Bool.xor_left_inj.mp e).symm
  have fit : Fit ρ k := by
    refine ⟨inst11_of_inst37 hr,hk,?_⟩
    intro l hl
    rw [hx] at hl
    obtain ⟨ne,hl⟩ := (List.Nodup.mem_erase_iff h.fit.run.lin.inputs).mp hl
    have hm := hw.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hl))
    rw [hv]
    apply atom_iff.mpr
    right
    rcases List.mem_cons.mp hm with e | e
    · exact ⟨j,hr.normal.realSub _ (by rw [real]; simp),(read _ hl).trans (by rw [e]; exact other)⟩
    have mem := (List.mem_cons.mp e).resolve_left (fun he => ne (h.reads.injective h.opt nc hl hi he))
    exact ⟨a l,hr.normal.realSub _ (real.symm ▸ mem),read _ hl⟩
  apply no _ (fit.opt_of_low nr ?_) hc
  intro m hm
  have := h.below.sharp _ hr (by omega) (by omega) free nb _ hm
  have := h.price
  omega

theorem no_flip (hd : Direct τ u i j) (hn : NegativeFour σ u i j (a q)) :
    ¬FlipPair σ (a q) u := by
  intro hf
  apply h.unbalanced
  apply h.face.complete_flip h.cut.real h.aligned hd hf
  have bal := h.aligned.single h.cut.clean hd (h.face.lone hd hf)
  have old (t) (ht : t ∈ τ.Re) : signBit τ τ.x0 t = signBit σ τ.x0 t := by
    have eq : τ.sign t = σ.sign t := by
      rw [h.chart] at ht ⊢
      exact primary_sign h.inst h.free h.prim.real h.prim.odd b ht
    simp [signBit,xorDir,eq]
  have ht : triple τ u i j = !(xor (σ.sign (a q)) b) := by
    simp only [triple,parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false,
      old _ (hd.rel.real _ List.mem_cons_self),old _ hd.rel.pair.left,old _ hd.rel.pair.right,
      hn _ (h.face.sub.dom _ (base τ)),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    have eq : τ.x0 (a q) = b := ((h.face.dom _).mp (base τ)).2
    simp [signBit,xorDir,eq]
  have hc : bias τ % 3 = (bias σ + wt37 σ.sign (a q) * signZ b) % 3 := by
    rw [h.chart]
    exact primary_coefficient h.fit.inst h.prim.real h.prim.pivot h.prim.odd b
  rw [ht] at bal
  cases b <;> cases hs : σ.sign (a q) <;> simp [wt37,hs,signZ] at hc bal <;> omega

theorem second {η : State145} {m : Net} {p' : Nat} {b' : Bool}
    (hd : Direct τ u (a i) j) (h' : ExactBlock σ η m a i p' b') :
    FlipPair σ (a q) u := by
  obtain ⟨W,hw⟩ := h.face.quartet h.prim.real hd
  have ne := hw.disjoint hw.main
  have hq := (h'.cut.real _).mpr ⟨h.prim.real,ne.2.1⟩
  have hu := (h'.cut.real _).mpr ⟨hw.mobile.real.1,hw.mobile.distinct.1.symm⟩
  have hj := (h'.cut.real _).mpr ⟨hw.mobile.real.2.2,hw.mobile.distinct.2.2.symm⟩
  have pair : PairAt η (input11 u) (a q) j := by
    refine ⟨hq,hj,fun l hl => ?_⟩
    have hz : Shift η (η.dir l) := generator η hl
    have ei : η.dir l (a i) = false := h'.face.zero hz
    have eq := hw.relation _ (hz.lift h'.face.sub.dom)
    rw [ei,Bool.false_xor] at eq
    simp [input11,eq,Bool.xor_left_comm]
  have d := h'.direct (pair.relates h'.cut.clean hu)
  obtain ⟨_,hm⟩ := (h'.face.mobile d).left
  exact ⟨_,hm.shift,hm.first,hm.second,hm.rest⟩

end ExactBlock

namespace RepeatedAnd

variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem once (hd : Direct τ u (a i) j) (hi : i ∈ n.X)
    (hc : Contact n q i) (ha : AndInput n i) : n.d i = 1 := by
  have ⟨_,_⟩ := h.degrees hi
  by_cases e : n.d i = 2
  · obtain ⟨r,hr,he,hri⟩ := ha
    obtain ⟨_,_,_,h'⟩ := h.repeated hi e hr he hri
    exact (h.exact.no_flip hd (h.exact.negative hd hi hc) (h.exact.second hd h'.exact)).elim
  omega

theorem no_partner (hd : Direct τ u (a i) j) (hi : i ∈ n.X) : ¬g.reads i := by
  intro hr
  have ne : i ≠ q := fun e => h.face.outside hd.rel.pair.left (congrArg a e)
  have := h.once hd hi (.inr ⟨_,h.gate,h.arg,hr⟩) ⟨_,h.gate,h.conj,hr⟩
  have := h.partner hi ne hr
  omega

#print axioms no_partner

end RepeatedAnd

end KnuthNet
