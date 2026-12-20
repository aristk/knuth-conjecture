import KnuthConjecture.Network.Solo

set_option autoImplicit false

/-! # Preserving a sublist of signed coordinates under restriction -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ ρ : State145} {W L : List Nat} {z : Bits} {u i j : Nat}

structure View (σ τ : State145) (W : List Nat) : Prop where
  old : W ⊆ σ.Re
  new : W ⊆ τ.Re
  signs : ∀ i ∈ W, τ.sign i = σ.sign i
  sub : ∀ x, τ.Dom x → σ.Dom x
  extend : ∀ z, Shift σ z → ∃ w, Shift τ w ∧ ∀ t ∈ W, w t = z t

theorem View.trans (h : View σ τ W) (k : View τ ρ W) : View σ ρ W := by
  refine ⟨h.old,k.new,fun _ hm => (k.signs _ hm).trans (h.signs _ hm),
    fun _ hx => h.sub _ (k.sub _ hx),?_⟩
  intro z hz
  obtain ⟨w,hw,he⟩ := h.extend _ hz
  obtain ⟨v,hv,he'⟩ := k.extend _ hw
  exact ⟨v,hv,fun _ hm => (he' _ hm).trans (he _ hm)⟩

theorem View.relation (h : View σ τ W) (hl : L ⊆ W) : Relates τ L ↔ Relates σ L := by
  constructor
  · intro r
    refine ⟨r.nd,fun _ hm => h.old (hl hm),?_⟩
    intro p hp
    obtain ⟨z,hz,he⟩ := h.extend _ (generator σ hp)
    rw [← par_congr (x := z) (r := L) (y := σ.dir p) (fun _ hm => he _ (hl hm))]
    exact r.direction hz
  intro r
  exact ⟨r.nd,fun _ hm => h.new (hl hm),fun _ hp => r.direction (Shift.lift (generator τ hp) h.sub)⟩

theorem View.phase (h : View σ τ W) (hl : [u,i,j] ⊆ W) (hr : Relates σ [u,i,j]) :
    triple τ u i j = triple σ u i j := by
  unfold triple
  rw [← hr.signs (h.sub _ (base τ)) (base σ)]
  exact par_congr (fun _ hm => by simp [signBit,xorDir,h.signs _ (hl hm)])

theorem View.point (h : View σ τ W) (x : Bits) (hx : σ.Dom x) :
    ∃ y, τ.Dom y ∧ ∀ i ∈ W, y i = x i := by
  obtain ⟨z,hz,hh⟩ := h.extend _ (difference_direction (h.sub _ (base τ)) hx)
  exact ⟨_,dom_translate (base τ) hz,fun i hi => by simp [xorDir,hh _ hi]⟩

theorem Coordinates.of_extension (hi : Inst37 σ) (hn : W.Nodup) (hs : W ⊆ σ.Re)
    (ht : ∀ z, Shift τ z → (∀ t ∈ W, z t = false) → z = fun _ => false)
    (he : ∀ z, Shift σ z → ∃ w, Shift τ w ∧ ∀ t ∈ W, w t = z t) : Coordinates τ W := by
  have hc := inst11_of_inst37 hi
  have mem (i) (hm : i ∈ W) := hi.normal.realSub i (hs hm)
  refine ⟨hn,ht,?_,?_⟩
  · intro i hm
    obtain ⟨p,hp,ho⟩ := hc.nonzero _ (mem _ hm)
    obtain ⟨w,hw,hv⟩ := he _ (generator σ hp)
    exact ⟨_,hw,(hv _ hm).trans ho⟩
  intro i hm j hm' ne
  obtain ⟨p,hp,ho⟩ := hc.distinct _ (mem _ hm) _ (mem _ hm') ne
  obtain ⟨w,hw,hv⟩ := he _ (generator σ hp)
  exact ⟨_,hw,by rw [hv _ hm,hv _ hm']; exact ho⟩

theorem Shift.zero_of_real (h : Shift σ z) (hi : Inst37 σ) (hz : ∀ t ∈ σ.Re, z t = false) :
    z = fun _ => false := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,hp,he⟩ := h.nonzero (inst11_of_inst37 hi) ne
  exact Bool.false_ne_true ((hz _ (real_of_mem hi (hi.normal.pivotsSub _ hp))).symm.trans he)

/-- Fixing a freely variable bit leaves the other coordinates unchanged. -/
theorem Solo.drop (h : Solo σ i z) (hi : Inst37 σ) (hp : 14 < phi11 σ)
    (hw : σ.Re.Perm (i :: W)) (b : Bool) (c : Int) :
    ∃ τ, Inst37 τ ∧ τ.Re = W ∧ τ.Fp.length + 1 = σ.Fp.length ∧ phi11 τ = phi11 σ - 4 ∧
      View σ τ W ∧ (∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = b) ∧
      bias τ % 3 = c % 3 := by
  obtain ⟨η,he,hr,hd,hs⟩ := impose (inst11_of_inst37 hi) h.shift
    (coordinateEvaluation_boolLinear _) h.flip (xor (σ.sign i) b)
  obtain ⟨hn,hnd⟩ := List.nodup_cons.mp (hw.nodup_iff.mp hi.normal.Renodup)
  have old : W ⊆ σ.Re := fun _ hm => hw.mem_iff.mpr (List.mem_cons_of_mem _ hm)
  have ext (v) (hv : Shift σ v) : ∃ w, Shift η w ∧ ∀ t ∈ W, w t = v t := by
    cases e : v i
    · exact ⟨_,(hs _).mpr ⟨hv,e⟩,fun _ _ => rfl⟩
    refine ⟨_,(hs _).mpr ⟨hv.add h.shift,by simp [xorDir,e,h.flip]⟩,?_⟩
    intro t ht
    simp [xorDir,h.rest _ (old ht) (fun e => hn (e ▸ ht))]
  have co : Coordinates η W := by
    apply Coordinates.of_extension hi hnd old _ ext
    intro v hv hz
    obtain ⟨hv,he⟩ := (hs _).mp hv
    apply hv.zero_of_real hi
    intro t ht
    rcases List.mem_cons.mp (hw.mem_iff.mp ht) with rfl | hm
    · exact he
    exact hz _ hm
  obtain ⟨τ,ht⟩ := co.present he σ.sign c
  have hv : phi11 τ = phi11 σ - 4 := by
    rw [ht.phi,phi11,hi.noAux,hw.length_eq,List.length_cons]
    omega
  have dom (x) : τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = b := by
    rw [ht.points,hd]
    have eq (a u v : Bool) : u = xor a v ↔ xor a u = v := by decide +revert
    rw [eq]
    rfl
  refine ⟨τ,ht.clean (by omega),ht.real,by rw [ht.rank]; exact hr,hv,
    ⟨old,by rw [ht.real]; exact fun _ e => e,fun _ _ => by rw [ht.signs],
      fun _ hx => ((dom _).mp hx).1,fun v hv => ?_⟩,dom,ht.constant⟩
  obtain ⟨w,hw,hh⟩ := ext _ hv
  exact ⟨_,ht.shift.mpr hw,hh⟩

#print axioms Solo.drop

end KnuthChart
