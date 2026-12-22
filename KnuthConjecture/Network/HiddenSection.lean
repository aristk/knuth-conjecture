import KnuthConjecture.Network.UnreadTriple
import KnuthConjecture.Network.SparseSigns

set_option autoImplicit false

/-! # Cancelling two signs of an unread triangle preserves the whole network -/

namespace KnuthChart

open KnuthMatrix KnuthNet

structure HiddenSection (σ τ : State145) (W : List Nat) (u i j : Nat) : Prop where
  inst : Inst37 σ
  sep : SeparateTriangle σ i j u
  perm : σ.Re.Perm (u::i::j::W)
  clean : Inst37 τ
  real : τ.Re = W
  rank : τ.Fp.length + 1 = σ.Fp.length
  price : phi11 τ = phi11 σ
  cut : SignCut σ τ i (!triple σ u i j)
  constant : bias τ % 3 = (bias σ - signZ (triple σ u i j)) % 3
  signs : τ.sign = σ.sign
  answer : ∀ x, τ.Dom x → target τ x = target σ x

namespace HiddenSection

variable {σ τ : State145} {W : List Nat} {u i j t : Nat}
    (h : HiddenSection σ τ W u i j)
include h

theorem rel : Relates σ [u,i,j] :=
  h.sep.reverse.swap.pair.relates h.inst h.sep.pair.right

theorem old : W ⊆ σ.Re := fun _ hm => h.perm.mem_iff.mpr (by simp [hm])

theorem disjoint (ht : t ∈ W) : t ≠ u ∧ t ≠ i ∧ t ≠ j := by
  have nd := (List.nodup_append.mp
    (show ([u,i,j] ++ W).Nodup from h.perm.nodup_iff.mp h.inst.normal.Renodup)).2.2
  simpa using show t ∉ [u,i,j] from fun e => nd _ e _ ht rfl

theorem index (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) :
    τ.Re.length + 5 ≤ 2 * τ.Fp.length := by
  rw [h.real]
  have := h.rank
  rw [h.perm.length_eq] at hk
  simp only [List.length_cons] at hk
  omega

end HiddenSection
end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {W : List Nat} {u i j : Nat}

structure Hidden (σ : State145) (n : Net) (a : Nat → Nat) (W : List Nat) (u i j : Nat) : Prop
    extends IsolatedReads σ n a where
  big : 20 ≤ phi11 σ
  index4 : σ.Re.length + 4 ≤ 2 * σ.Fp.length
  rel : Relates σ [u,i,j]
  perm : σ.Re.Perm (u::i::j::W)

namespace Hidden

variable (h : Hidden σ n a W u i j)
include h

theorem swap : Hidden σ n a W u j i :=
  ⟨h.toIsolatedReads,h.big,h.index4,h.rel.perm ((List.Perm.swap _ _ _).cons _),
    h.perm.trans ((List.Perm.swap _ _ _).cons _)⟩

theorem turn : Hidden σ n a W i u j :=
  ⟨h.toIsolatedReads,h.big,h.index4,h.rel.perm (.swap _ _ _),h.perm.trans (.swap _ _ _)⟩

theorem covers : n.X.map a ⊆ W := h.outside h.perm h.rel

theorem span_outside (z) (hz : Shift σ z) (zero : ∀ t ∈ W, z t = false) :
    z = fun _ => false :=
  h.reads.invisible_iff.mp h.separates _ ⟨hz,fun _ hm => zero _ (h.covers (List.mem_map_of_mem hm))⟩

theorem section_exists : ∃ τ, HiddenSection σ τ W u i j := by
  let d := triple σ u i j
  have hi := h.rel.pair.left
  have sep := h.separate (h.rel.perm (.swap _ _ _))
  have sp := sep.reverse
  obtain ⟨p,hp,ho⟩ := h.inst.normal.nonzero i (h.inst.normal.realSub _ hi)
  obtain ⟨η,he,hr,hd,_⟩ := impose h.fit.inst (generator σ hp)
    (coordinateEvaluation_boolLinear _) ho (xor (σ.sign i) (!d))
  have cut : SignCut σ η i (!d) := by
    intro x
    rw [hd]
    have eq (a u v : Bool) : u = xor a v ↔ xor a u = v := by decide +revert
    rw [eq]
    rfl
  have hw : ([u,i,j] ++ W).Nodup := h.perm.nodup_iff.mp h.inst.normal.Renodup
  have nd := List.nodup_append.mp hw
  have dis (t) (ht : t ∈ W) : t ≠ u ∧ t ≠ i ∧ t ≠ j := by
    simpa using show t ∉ [u,i,j] from fun e => nd.2.2 _ e _ ht rfl
  have old (t) (ht : t ∈ W) := h.perm.mem_iff.mpr (by simp [ht] : t ∈ u::i::j::W)
  have co : Coordinates η W := by
    refine ⟨nd.2.1,fun z hz => h.span_outside z (cut.shift.mp hz).1,?_,?_⟩
    · exact fun t ht => cut.nz h.inst hi (old _ ht) (dis _ ht).2.1
    intro t ht r hr ne
    apply cut.sep h.inst (old _ ht) (old _ hr) ne
    exact fun e => (sep.first _ _ e).elim (dis _ ht).1 (dis _ ht).2.2
  obtain ⟨τ,ht⟩ := co.present he σ.sign (bias σ - signZ d)
  have eq : phi11 τ = phi11 σ := by
    rw [ht.phi,phi11,h.inst.noAux,h.perm.length_eq]
    simp only [List.length_cons]; omega
  have dom : SignCut σ τ i (!d) := fun x => (ht.points _).trans (cut x)
  refine ⟨τ,h.inst,sp,h.perm,ht.clean (by have := h.big; omega),ht.real,
    by rw [ht.rank]; exact hr,eq,dom,ht.constant,ht.signs,?_⟩
  intro x hx
  obtain ⟨hx,hi⟩ := (dom _).mp hx
  apply Bool.eq_iff_iff.mpr
  rw [ht.test,h.rel.formula h.inst h.perm hx,ite_eq_right (by rw [hi]; simp [d])]
  change (bias σ - signZ d + (W.map (term σ x)).sum) % 3 = 0 ↔ _
  unfold d
  omega

theorem project (hs : HiddenSection σ τ W u i j) : Equality τ n a := by
  have hr := (h.fit.run.restrict hs.cut.sub).target (Same.of_eq hs.answer)
  have ha : Reads τ n a := fun _ hm => ⟨hs.clean.normal.realSub _
    (hs.real.symm ▸ h.covers (List.mem_map_of_mem hm)),(h.reads _ hm).2.restrict hs.cut.sub⟩
  have cost := hs.price.trans h.price
  have hp := hs.price
  have := h.big
  have lt : τ.Fp.length < σ.Fp.length := Nat.le_of_eq hs.rank
  exact ⟨hs.clean,by omega,cost,
    h.lowerIH.same (ha.fit (inst11_of_inst37 hs.clean) hr) (by omega) lt cost,
    h.basic,ha,fun _ ht hd => h.lowerIH _ ht (by omega),fun _ ht hd => h.rankIH _ ht (by omega)⟩

end Hidden

#print axioms Hidden.section_exists
#print axioms Hidden.project

end KnuthNet
