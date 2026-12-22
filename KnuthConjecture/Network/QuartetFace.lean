import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.RepeatedAnd
import KnuthConjecture.Network.Identify

set_option autoImplicit false

/-! # A four-term relation with two independent pair changes -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {W : List Nat} {t i j u : Nat} {b : Bool} {z : Bits}

structure Quartet (σ : State145) (W : List Nat) (u i j t : Nat) : Prop where
  inst : Inst37 σ
  free : TriangleFree σ
  perm : σ.Re.Perm (u::i::j::W)
  main : t ∈ W
  mobile : Mobile σ (input11 t) u i j
  relation : ∀ z, Shift σ z → xor (z i) (z j) = xor (z u) (z t)

theorem Face.quartet (h : Face σ τ (input11 t) b) (ht : t ∈ σ.Re) (hd : Direct τ u i j) :
    ∃ W, Quartet σ W u i j t := by
  obtain ⟨W,hw⟩ := hd.rel.split (fun _ e => h.old _ (hd.rel.real _ e))
  have hm := h.mobile hd
  refine ⟨W,h.inst,h.free,hw,?_,hm,fun _ hz =>
    h.frequency hm.real.2.1 hm.real.2.2 hm.real.1
      (fun _ he => hd.rel.pair.dir (coordinateEvaluation_boolLinear _) he) hz⟩
  have ne {r} (hr : r ∈ [u,i,j]) : t ≠ r := (h.outside (hd.rel.real _ hr)).symm
  have := hw.mem_iff.mp ht
  simpa [ne (by simp : u ∈ [u,i,j]),ne (by simp : i ∈ [u,i,j]),ne (by simp : j ∈ [u,i,j])] using this

def NegativeFour (σ : State145) (u i j t : Nat) : Prop :=
  ∀ x, σ.Dom x → xor (signBit σ x i) (signBit σ x j) = xor (signBit σ x u) (!signBit σ x t)

namespace Quartet

variable (h : Quartet σ W u i j t)
include h

theorem swap : Quartet σ W u j i t :=
  ⟨h.inst,h.free,h.perm.trans ((List.Perm.swap _ _ _).cons _),h.main,h.mobile.swap,
    fun z hz => (Bool.xor_comm _ _).trans (h.relation z hz)⟩

theorem nd : ([u,i,j] ++ W).Nodup := h.perm.nodup_iff.mp h.inst.normal.Renodup

theorem old {r} (hr : r ∈ W) : r ∈ σ.Re := h.perm.mem_iff.mpr (by simp [hr])

theorem disjoint {r} (hr : r ∈ W) : r ≠ u ∧ r ≠ i ∧ r ≠ j := by
  have hn := (List.nodup_append.mp h.nd).2.2
  exact ⟨(hn u (by simp) _ hr).symm,(hn i (by simp) _ hr).symm,(hn j (by simp) _ hr).symm⟩

theorem positive (hn : ¬NegativeFour σ u i j t) {x} (hx : σ.Dom x) :
    xor (signBit σ x i) (signBit σ x j) = xor (signBit σ x u) (signBit σ x t) := by
  apply Classical.byContradiction
  intro ne
  apply hn
  intro y hy
  have eq := h.relation _ (difference_direction hx hy)
  have ex (a b c d e f g k : Bool) (hx : xor a b ≠ xor c d)
      (he : xor (xor a e) (xor b f) = xor (xor c g) (xor d k)) : xor e f = xor g (!k) :=
    by
      rw [xor_exchange, xor_exchange c g, Bool.eq_not_of_ne hx, Bool.not_xor,
        ← Bool.xor_not, Bool.xor_right_inj] at he
      rw [Bool.xor_not, ← Bool.not_eq_eq_eq_not]
      exact he
  apply ex _ _ _ _ _ _ _ _ ne
  have id (s k t : Bool) : xor (xor s k) (xor s t) = xor k t := xor_cancel_phase _ _ _
  unfold signBit xorDir
  simp only [id]
  exact eq

theorem extend (hv : Shift σ z) :
    ∃ w, Shift σ w ∧ w i = w t ∧ ∀ l ∈ j :: W, w l = z l := by
  by_cases e : z i = z t
  · exact ⟨_,hv,e,fun _ _ => rfl⟩
  obtain ⟨v,hv'⟩ := h.mobile.left
  have et : v t = false := hv'.fixed
  refine ⟨_,hv.add hv'.shift,by simp [xorDir,hv'.first,et,Bool.eq_not_of_ne e],?_⟩
  intro l hl
  have hl' : l ∈ σ.Re := h.perm.mem_iff.mpr (by simp [hl])
  have ne : l ≠ i ∧ l ≠ u := by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨h.mobile.distinct.2.2.symm,h.mobile.distinct.2.1⟩
    exact ⟨(h.disjoint hl).2.1,(h.disjoint hl).1⟩
  simp [xorDir,hv'.rest _ hl' ne.1 ne.2]

theorem coordinates (hs : ∀ w, Shift τ w ↔ Shift σ w ∧ w i = w t) :
    Coordinates τ (j :: W) := by
  have hi := inst11_of_inst37 h.inst
  have mem (r) (hr : r ∈ j :: W) : r ∈ σ.S :=
    h.inst.normal.realSub r (h.perm.mem_iff.mpr (by simp [hr]))
  refine ⟨(List.nodup_cons.mp (List.nodup_cons.mp h.nd).2).2,?_,?_,?_⟩
  · intro z hz ho
    obtain ⟨hz',ei⟩ := (hs z).mp hz
    have et := ho t (by simp [h.main])
    have ej := ho j (by simp)
    have eu := h.relation z hz'
    rw [ei,et,ej,Bool.xor_false,Bool.xor_false] at eu
    apply Classical.byContradiction
    intro hn
    obtain ⟨p,hp,he⟩ := hz'.nonzero hi hn
    rcases List.mem_cons.mp (h.perm.mem_iff.mp (real_of_mem h.inst (h.inst.normal.pivotsSub _ hp)))
      with rfl | hm
    · exact Bool.false_ne_true (eu.trans he)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Bool.false_ne_true ((ei.trans et).symm.trans he)
    exact Bool.false_ne_true ((ho _ hm).symm.trans he)
  · intro r hr
    obtain ⟨p,hp,he⟩ := hi.nonzero _ (mem _ hr)
    obtain ⟨_,hw,eq,rest⟩ := h.extend (generator σ hp)
    exact ⟨_,(hs _).mpr ⟨hw,eq⟩,(rest _ hr).trans he⟩
  intro a ha b hb hn
  obtain ⟨p,hp,he⟩ := hi.distinct a (mem _ ha) b (mem _ hb) hn
  obtain ⟨_,hw,eq,rest⟩ := h.extend (generator σ hp)
  exact ⟨_,(hs _).mpr ⟨hw,eq⟩,by rw [rest _ ha,rest _ hb]; exact he⟩

theorem merge (hp : 16 ≤ phi11 σ) (hu : ¬Balanced σ) (hn : ¬NegativeFour σ u i j t) :
    ∃ ρ, Inst37 ρ ∧ ρ.Re = j :: W ∧ ρ.Fp.length + 1 = σ.Fp.length ∧
      phi11 ρ = phi11 σ - 2 ∧ TriangleFree ρ ∧ ¬Balanced ρ ∧
      (∀ x, ρ.Dom x → σ.Dom x) ∧ (∀ x, ρ.Dom x → target ρ x = target σ x) ∧
      Same ρ.Dom (coord i) (coord t) := by
  obtain ⟨v,hv⟩ := h.mobile.left
  have ht : v t = false := hv.fixed
  obtain ⟨η,hi,hr,hd,hs⟩ := impose (inst11_of_inst37 h.inst) hv.shift
    (boolLinear_pair114 i t) (by simp [ht,hv.first]) (xor (σ.sign i) (σ.sign t))
  simp at hs
  let s (l : Nat) := if l = t ∨ l = j then !σ.sign l else σ.sign l
  obtain ⟨ρ,pr⟩ := (h.coordinates hs).present hi s (bias σ)
  have size : phi11 ρ = phi11 σ - 2 := by
    rw [pr.phi,phi11,h.inst.noAux,h.perm.length_eq]
    simp only [List.length_cons]
    omega
  have sub (x) (hx : ρ.Dom x) := (hd x).mp ((pr.points _).mp hx)
  have hσ := inst11_of_inst37 h.inst
  refine ⟨ρ,pr.clean (by omega),pr.real,by rwa [pr.rank],size,?_,?_,fun _ hx => (sub _ hx).1,?_,
    ⟨xor (σ.sign i) (σ.sign t),fun _ hx => (sub _ hx).2⟩⟩
  · apply Classical.byContradiction
    intro ht'
    obtain ⟨a,b,c,he⟩ := exists_triple (pr.clean (by omega)) ht'
    have old (r) (hm : r ∈ ρ.Re) : r ∈ σ.Re := by
      rw [pr.real] at hm
      exact h.perm.mem_iff.mpr (by simp [hm])
    have ha := he.real _ List.mem_cons_self
    obtain ⟨p,hp',ne⟩ := h.free _ (old _ he.pair.left) _ (old _ he.pair.right) _ (old _ ha)
    obtain ⟨_,hw,eq,rest⟩ := h.extend (generator σ hp')
    have e := he.pair.dir (coordinateEvaluation_boolLinear _) (pr.shift.mpr ((hs _).mpr ⟨hw,eq⟩))
    unfold input11 at e
    rw [← pr.real] at rest
    rw [rest _ he.pair.left,rest _ he.pair.right,rest _ ha] at e
    exact ne e
  · intro hb
    obtain ⟨z,hz,hf⟩ := balanced_flip pr.inst hb
    obtain ⟨hz',eq⟩ := (hs z).mp (pr.shift.mp hz)
    rw [pr.real] at hf
    apply hu
    apply balanced_of_shift hσ (pr.constant.symm.trans hb.1) hz'
    intro l hl
    have et := hf _ (List.mem_cons_of_mem _ h.main)
    have ei := eq.trans et
    rcases List.mem_cons.mp (h.perm.mem_iff.mp hl) with rfl | hl
    · have := h.relation _ hz'
      simpa [ei,et,hf _ List.mem_cons_self] using this
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ei
    exact hf _ hl
  intro x hx
  obtain ⟨hx',eq⟩ := sub _ hx
  have ei : signBit σ x i = signBit σ x t := by
    have lemma' (s v a b : Bool) : xor a b = xor s v → xor s a = xor v b := (xor_balance _ _ _ _).mp
    exact lemma' _ _ _ _ eq
  have eu : signBit σ x u = signBit σ x j := by
    have e := h.positive hn hx'
    rw [ei,Bool.xor_comm] at e
    exact (Bool.xor_left_inj.mp e).symm
  have perm := List.perm_cons_erase h.main
  have rest (l) (hl : l ∈ W.erase t) : signZ (xor (s l) (x l)) = term σ x l := by
    obtain ⟨ne,hl⟩ := (List.Nodup.mem_erase_iff (List.nodup_append.mp h.nd).2.1).mp hl
    simp [s,ne,(h.disjoint hl).2.2,term,signBit,xorDir]
  have flip (l) (e : l = t ∨ l = j) : signZ (xor (s l) (x l)) = -term σ x l := by
    simp only [s,ite_eq_left e,term,signBit,xorDir]
    cases σ.sign l <;> cases x l <;> decide
  apply Bool.eq_iff_iff.mpr
  rw [pr.test,target_iff hσ,sum_map_perm_int145 _ h.perm]
  simp only [List.map_cons,List.sum_cons,flip j (.inr rfl),sum_map_perm_int145 _ perm,
    flip t (.inl rfl),List.map_congr_left rest]
  rw [show term σ x u = term σ x j from congrArg signZ eu,
      show term σ x i = term σ x t from congrArg signZ ei]
  omega

#print axioms merge

end Quartet

end KnuthChart
