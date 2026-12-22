import KnuthConjecture.Network.MergedPorts

set_option autoImplicit false

/-! # The exterior of a linked triangle

The two complementary shifts on the light restrictions yield a
shift changing just the two read signs. If a third sign still has
freedom over the exterior then the triangle is direct. -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {W : List Nat} {u i j : Nat} {z : Bits}

structure Outside (σ ρ : State145) (W : List Nat) (u i j : Nat) : Prop where
  clean : Inst37 ρ
  real : ρ.Re = W
  rank : ρ.Fp.length + 1 = σ.Fp.length
  price : phi11 ρ = phi11 σ
  cut : SignCut σ ρ i (!triple σ u i j)
  view : View σ ρ W
  constant : bias ρ % 3 = (bias σ - signZ (triple σ u i j)) % 3
  answer : ∀ x, ρ.Dom x → target ρ x = target σ x

namespace Merged

variable (h : Merged σ τ W u i j)
include h

theorem pair (g : Merged σ η W u j i) (ha : Balanced τ) (hb : Balanced η) :
    FlipPair σ i j := by
  obtain ⟨x,hx,ax⟩ := balanced_flip (inst11_of_inst37 h.clean) ha
  obtain ⟨y,hy,ay⟩ := balanced_flip (inst11_of_inst37 g.clean) hb
  obtain ⟨hx,ex⟩ := h.cut.shift.mp hx
  obtain ⟨hy,ey⟩ := g.cut.shift.mp hy
  have xi := ax j (by rw [h.real]; simp)
  have yi := ay i (by rw [g.real]; simp)
  have xu := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hx
  have yu := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hy
  refine ⟨_,hx.add hy,by simp [xorDir,ex,yi],by simp [xorDir,ey,xi],?_⟩
  intro l hl ne ne'
  rcases List.mem_cons.mp (h.perm.mem_iff.mp hl) with rfl | hl
  · unfold input11 at xu yu
    simp [xorDir,← xu,← yu,ex,ey,xi,yi]
  have hw := (List.mem_cons.mp ((List.mem_cons.mp hl).resolve_left ne)).resolve_left ne'
  simp [xorDir,ax _ (h.new hw),ay _ (g.new hw)]

theorem determined (hn : ¬HasDirect σ) (hf : FlipPair σ i j) (hz : Shift σ z)
    (hi : z i = false) (rest : ∀ l ∈ W, z l = false) : z = fun _ => false := by
  have hu := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hz
  rw [hi,Bool.false_xor] at hu
  cases eq : z j
  · apply hz.zero_of_real h.inst
    intro l hl
    rcases List.mem_cons.mp (h.perm.mem_iff.mp hl) with rfl | hl
    · exact hu.symm.trans eq
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hi
    rcases List.mem_cons.mp hl with rfl | hl
    · exact eq
    exact rest _ hl
  apply (hn ?_).elim
  refine ⟨j,i,u,h.sep.swap.pair.relates h.inst h.sep.pair.left,hf,z,hz,hu.symm.trans eq,eq,?_⟩
  intro l hl ne ne'
  rcases List.mem_cons.mp ((List.mem_cons.mp (h.perm.mem_iff.mp hl)).resolve_left ne) with
    rfl | hl
  · exact hi
  exact rest _ ((List.mem_cons.mp hl).resolve_left ne')

theorem outside (hp : 10 < phi11 σ) (hn : ¬HasDirect σ) (hf : FlipPair σ i j) :
    ∃ ρ, Outside σ ρ W u i j := by
  let d := triple σ u i j
  obtain ⟨z,hz,hi,hj,rest⟩ := hf
  obtain ⟨η,he,hr,hd,_⟩ := impose (inst11_of_inst37 h.inst) hz
    (coordinateEvaluation_boolLinear _) hi (xor (σ.sign i) (!d))
  have cut : SignCut σ η i (!d) := by
    intro x
    rw [hd]
    have eq (a u v : Bool) : u = xor a v ↔ xor a u = v := by decide +revert
    rw [eq]
    rfl
  have ext (v) (hv : Shift σ v) : ∃ w, Shift η w ∧ ∀ t ∈ W, w t = v t := by
    cases e : v i
    · exact ⟨_,cut.shift.mpr ⟨hv,e⟩,fun _ _ => rfl⟩
    refine ⟨_,cut.shift.mpr ⟨hv.add hz,by simp [xorDir,e,hi]⟩,?_⟩
    intro t ht
    simp [xorDir,rest _ (h.old ht) (h.disjoint ht).2.1 (h.disjoint ht).2.2]
  have nd := (List.nodup_cons.mp (h.real ▸ h.clean.normal.Renodup : (j::W).Nodup)).2
  have co : Coordinates η W := by
    apply Coordinates.of_extension h.inst nd h.old _ ext
    intro v hv zero
    exact h.determined hn ⟨z,hz,hi,hj,rest⟩ (cut.shift.mp hv).1 (cut.shift.mp hv).2 zero
  obtain ⟨ρ,ht⟩ := co.present he σ.sign (bias σ - signZ d)
  have eq : phi11 ρ = phi11 σ := by
    rw [ht.phi,phi11,h.inst.noAux,h.perm.length_eq]
    simp only [List.length_cons]; omega
  have dom : SignCut σ ρ i (!d) := fun x => (ht.points _).trans (cut x)
  refine ⟨ρ,ht.clean ?_,ht.real,by rw [ht.rank]; exact hr,eq,dom,
    ⟨h.old,by rw [ht.real]; exact List.Subset.refl _,fun _ _ => by rw [ht.signs],dom.sub,?_⟩,
    ht.constant,?_⟩
  · omega
  · intro v hv
    obtain ⟨w,hw,hh⟩ := ext _ hv
    exact ⟨_,ht.shift.mpr hw,hh⟩
  intro x hx
  obtain ⟨hx,hi⟩ := (dom _).mp hx
  apply Bool.eq_iff_iff.mpr
  rw [target_iff ht.inst,ht.real,h.rel.formula h.inst h.perm hx,ite_eq_right (by rw [hi]; simp [d])]
  have hh : term ρ x = term σ x := by funext t; simp [term,signBit,ht.signs]
  rw [hh]
  have eq := ht.constant
  unfold d at eq
  omega

end Merged

theorem Outside.not_balanced (h : Outside σ ρ W u i j) (g : Merged σ τ W u i j)
    (ha : Balanced τ) : ¬Balanced ρ := by
  intro hb
  have hv : bias ρ % 3 = 0 := hb.1
  have hv' : bias τ % 3 = 0 := ha.1
  have he := h.constant
  have he' := g.constant
  rcases signZ_pm (triple σ u i j) with hh | hh <;> omega

#print axioms Merged.outside

end KnuthChart
