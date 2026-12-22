import KnuthConjecture.Network.PairMotion

set_option autoImplicit false

/-! # Triangles on one affine hyperplane of a triangle-free list -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

structure Face (σ τ : State145) (l : Signal11) (b : Bool) : Prop where
  inst : Inst37 σ
  clean : Inst37 τ
  free : TriangleFree σ
  linear : BoolLinearForm l
  sub : Sub σ τ
  dom : ∀ x, τ.Dom x ↔ σ.Dom x ∧ l x = b
  old : ∀ i ∈ τ.Re, i ∈ σ.Re

variable {σ τ : State145} {l : Signal11} {i j u v r s t p : Nat} {x y z : Bits} {b : Bool}

theorem Face.cut (hi : Inst37 σ) (ht : TriangleFree σ) (hl : BoolLinearForm l)
    (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) (hc : Inst37 (cut11 σ l p b)) :
    Face σ (cut11 σ l p b) l b := by
  have h := inst11_of_inst37 hi
  let P := sect145 σ l p b
  exact ⟨hi,hc,ht,hl,X11.netCutSub h hl hp ho b,cut_dom11 h hl hp ho b,
    fun i he => real_of_mem hi ((mem_nz145 P _).mp
      ((mem_reps145 P _).mp (hc.normal.realSub i he)).1).1⟩

theorem Face.zero (h : Face σ τ l b) (hz : Shift τ z) : l z = false := by
  have hh := ((h.dom _).mp (dom_translate (base τ) hz)).2
  rw [h.linear.map_xor,((h.dom _).mp (base τ)).2] at hh
  cases b <;> simpa using hh

theorem Face.on_plane (h : Face σ τ l b) (hz : Shift σ z) (he : l z = false) :
    Shift τ z := by
  obtain ⟨hx,hx'⟩ := (h.dom _).mp (base τ)
  exact Shift.of_dom (base τ) ((h.dom _).mpr ⟨dom_translate hx hz,
    by rw [h.linear.map_xor,hx',he,Bool.xor_false]⟩)

/-- Each three-term dependence on the face lifts to the defining
    linear form. The other possible lift would be an old triangle. -/
theorem Face.frequency (h : Face σ τ l b) (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (hu : u ∈ σ.Re)
    (he : ∀ z, Shift τ z → xor (z i) (z j) = z u) (hz : Shift σ z) :
    xor (z i) (z j) = xor (z u) (l z) := by
  cases eq : l z
  · rw [Bool.xor_false]
    exact he _ (h.on_plane hz eq)
  obtain ⟨p,hp,hn⟩ := h.free _ hi _ hj _ hu
  have hd := generator σ hp
  have hl : l (σ.dir p) = true :=
    Classical.byContradiction fun e => hn (he _ (h.on_plane hd (Bool.eq_false_iff.mpr e)))
  have hh := he _ (h.on_plane (hz.add hd) (by rw [h.linear.map_xor,eq,hl];rfl))
  unfold xorDir at hh
  rw [xor_exchange, Bool.eq_not_of_ne hn] at hh
  have swap (a b c : Bool) : xor a (!c) = xor b c → a = xor b true := by
    intro e
    rw [Bool.xor_not, Bool.not_eq_eq_eq_not, ← Bool.not_xor] at e
    rw [Bool.xor_true]
    exact Bool.xor_left_inj.mp e
  exact swap _ _ _ hh

theorem Face.phase (h : Face σ τ l b) (hr : Relates τ [u,i,j]) (hx : τ.Dom x)
    (hy : σ.Dom y) (ho : l y = !b) (ex : signBit σ x j = signBit σ x u)
    (ey : signBit σ y j = signBit σ y u) : y i ≠ x i := by
  have hu := hr.real u (by simp)
  have he := h.frequency (h.old _ hr.pair.left) (h.old _ hr.pair.right) (h.old _ hu)
    (fun _ hz => hr.pair.dir (coordinateEvaluation_boolLinear _) hz)
    (difference_direction hy (h.sub.dom _ hx))
  rw [h.linear.map_xor,ho,((h.dom _).mp hx).2] at he
  intro hi
  have eq : xor (y j) (x j) = xor (y u) (x u) := by
    have hh : xor (signBit σ y j) (signBit σ x j) = xor (signBit σ y u) (signBit σ x u) := by rw [ey,ex]
    unfold signBit xorDir at hh
    rwa [xor_exchange,xor_exchange (σ.sign u),Bool.xor_self,Bool.xor_self,
      Bool.false_xor,Bool.false_xor] at hh
  simp [xorDir,hi,eq] at he

theorem _root_.KnuthNet.Same.shift {σ : State145} (h : Same σ.Dom (coord i) (coord j))
    (hz : Shift σ z) : z i = z j := by
  have he := h.diff (base σ) (dom_translate (base σ) hz)
  simpa [coord,xorDir] using he

/-- All three projected names come from singleton classes. -/
theorem Face.singleton (h : Face σ τ l b) (hr : Relates τ [u,i,j]) (ht : t ∈ σ.Re)
    (he : Same τ.Dom (coord t) (coord u)) : t = u := by
  have hu := h.old _ (hr.real u (by simp))
  have hi := h.old _ hr.pair.left
  have hj := h.old _ hr.pair.right
  have eq (z) (hz : Shift τ z) : xor (z i) (z j) = z u :=
    hr.pair.dir (coordinateEvaluation_boolLinear _) hz
  have eq' (z) (hz : Shift τ z) : xor (z i) (z j) = z t := (eq _ hz).trans (Same.shift he hz).symm
  apply Classical.byContradiction
  intro hn
  obtain ⟨p,hp,hd⟩ := (inst11_of_inst37 h.inst).distinct t (h.inst.normal.realSub _ ht)
    u (h.inst.normal.realSub _ hu) hn
  exact hd (Bool.xor_left_inj.mp ((h.frequency hi hj ht eq' (generator σ hp)).symm.trans
    (h.frequency hi hj hu eq (generator σ hp))))

#print axioms Face.phase
#print axioms Face.singleton

theorem Face.motion (h : Face σ τ l b) (hr : Relates τ [u,i,j]) (hz : FlipPair τ i u) :
    ∃ z, Motion σ l i u z := by
  obtain ⟨z,ht,hi,hu,ho⟩ := hz
  refine ⟨z,ht.lift h.sub.dom,h.zero ht,hi,hu,?_⟩
  intro t he hti htu
  have ha := h.sub.atoms (coord t)
    (atom_iff.mpr (.inr ⟨_,h.inst.normal.realSub t he,Same.refl _ _⟩))
  rcases atom_iff.mp ha with hc | ⟨s,hs,hh⟩
  · have eq := hc.eq (base τ) (dom_translate (base τ) ht)
    change τ.x0 t = xor (τ.x0 t) (z t) at eq
    cases e : τ.x0 t <;> simpa [e] using eq
  have se : s ≠ u := fun e => htu (h.singleton hr he (e ▸ hh))
  have si : s ≠ i := fun e => hti (h.singleton (hr.perm (.swap _ _ _)) he (e ▸ hh))
  exact (hh.shift ht).trans (ho s (real_of_mem h.clean hs) si se)

theorem Face.mobile (h : Face σ τ l b) (hg : Direct τ u i j) : Mobile σ l u i j := by
  have ht := hg.rel
  have hu := h.old _ (ht.real _ (by simp : u ∈ [u,i,j]))
  have hi := h.old _ ht.pair.left
  have hj := h.old _ ht.pair.right
  have hh := ht.nd
  simp at hh
  exact ⟨⟨hu,hi,hj⟩,⟨by omega,by omega,by omega⟩,h.motion ht hg.left,
    h.motion hg.swap.rel hg.right⟩

theorem Face.other (h : Face σ τ l b) (hr : Relates τ [u,i,j]) :
    ∃ x, σ.Dom x ∧ l x = !b := by
  have hu := h.old _ (hr.real _ (by simp : u ∈ [u,i,j]))
  have hi := h.old _ hr.pair.left
  have hj := h.old _ hr.pair.right
  obtain ⟨p,hp,hn⟩ := h.free _ hi _ hj _ hu
  have hd := generator σ hp
  have hl : l (σ.dir p) = true := Classical.byContradiction fun e => hn
    (hr.pair.dir (coordinateEvaluation_boolLinear _) (h.on_plane hd (Bool.eq_false_iff.mpr e)))
  obtain ⟨hx,he⟩ := (h.dom _).mp (base τ)
  exact ⟨_,dom_translate hx hd,by rw [h.linear.map_xor,he,hl,Bool.xor_true]⟩

#print axioms Face.mobile


end KnuthChart
