import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.LinkedTriangle

set_option autoImplicit false

/-! # Cancelling one triangle input against an exterior sign

The other input survives as the only sign fixed by a complementary
shift. Thus every triangle on the new face must contain that input.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {W : List Nat} {u i j t : Nat}

structure Exchange (σ ρ : State145) (W : List Nat) (u i j t : Nat) : Prop where
  clean : Inst37 ρ
  real : ρ.Re = j :: u :: W.erase t
  rank : ρ.Fp.length + 1 = σ.Fp.length
  price : phi11 ρ = phi11 σ - 2
  bias_ne : bias ρ % 3 ≠ 0
  sub : ∀ x, ρ.Dom x → σ.Dom x
  answer : ∀ x, ρ.Dom x → target ρ x = target σ x
  same : Same ρ.Dom (coord i) (coord t)
  flip : ∃ z, Shift ρ z ∧ ∀ l ∈ ρ.Re, l ≠ j → z l = true

theorem Exchange.linked (h : Exchange σ ρ W u i j t) (ha : Aligned ρ) :
    ¬Isolated ρ j := by
  intro hi
  apply h.bias_ne
  have ht : TriangleFree ρ := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨k,l,m,hr⟩ := exists_triple h.clean hn
    obtain ⟨z,hz,hf⟩ := h.flip
    have ne {r a b} (g : Relates ρ [r,a,b]) : r ≠ j := fun e => g.not_isolated (e.symm ▸ hi)
    have ek := hf _ (hr.real _ List.mem_cons_self) (ne hr)
    have el := hf _ hr.pair.left (ne (hr.perm (.swap _ _ _)))
    have em := hf _ hr.pair.right (ne (hr.perm (List.perm_middle (l₁ := [k,l]) (l₂ := []))))
    have := hr.pair.dir (coordinateEvaluation_boolLinear _) hz
    simp [input11,ek,el,em] at this
  exact (ha.balanced h.clean ht).1

namespace Linked

variable (h : Linked σ W u i j)
include h

private theorem coordinates (ht : t ∈ W)
    (hs : ∀ w, Shift τ w ↔ Shift σ w ∧ xor (w i) (w t) = false) :
    Coordinates τ (j :: u :: W.erase t) := by
  have hi := inst11_of_inst37 h.inst
  have hu := h.rel.real _ List.mem_cons_self
  have nd := h.perm.nodup_iff.mp h.inst.normal.Renodup
  have hj : j ≠ u := h.rel.pair.swap.primary_ne h.inst
  have hn := List.nodup_cons.mp nd
  have hn' := List.nodup_cons.mp (List.nodup_cons.mp hn.2).2
  have hn'' : (j :: u :: W.erase t).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,hn'.2.erase t⟩⟩
    · exact fun e => hn'.1 (List.mem_of_mem_erase ((List.mem_cons.mp e).resolve_left hj))
    exact fun e => hn.1 (by simp [List.mem_of_mem_erase e])
  have old : u :: W ⊆ σ.Re := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hu
    exact h.old hk
  have ext (v) (hv : Shift σ v) : ∃ w, Shift τ w ∧ ∀ l ∈ u :: W, w l = v l := by
    obtain ⟨z,hz,zi,_,rest⟩ := h.pair
    have zero (l) (hl : l ∈ u :: W) : z l = false := by
      apply rest _ (old hl)
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Ne.symm (h.rel.pair.primary_ne h.inst)
        exact (h.disjoint hl).2.1
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hj.symm
      exact (h.disjoint hl).2.2
    by_cases e : v i = v t
    · exact ⟨_,(hs _).mpr ⟨hv,by rw [e,Bool.xor_self]⟩,fun _ _ => rfl⟩
    exact ⟨_,(hs _).mpr ⟨hv.add hz,by simp [xorDir,zi,zero t (by simp [ht]),Bool.eq_not_of_ne e]⟩,
      fun l hl => by simp [xorDir,zero _ hl]⟩
  obtain ⟨z,hz,ez,hf⟩ := h.flip
  have onz : Shift τ z := (hs _).mpr ⟨hz,by
    rw [hf _ h.rel.pair.left (fun e => by have := h.rel.nd; simp [e] at this),
      hf _ (h.old ht) (h.disjoint ht).2.2,Bool.xor_self]⟩
  have one (l) (hl : l ∈ u :: W.erase t) : z l = true := by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hf _ hu hj.symm
    exact hf _ (h.old (List.mem_of_mem_erase hl)) (h.disjoint (List.mem_of_mem_erase hl)).2.2
  refine ⟨hn'',?_,?_,?_⟩
  · intro w hw zero
    obtain ⟨hw,e⟩ := (hs w).mp hw
    have ej := zero j (by simp)
    have eu := zero u (by simp)
    have ei := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hw
    rw [ej,Bool.xor_false] at ei
    have eq : w i = false := ei.trans eu
    rw [eq,Bool.false_xor] at e
    apply hw.zero_of_real h.inst
    intro l hl
    rcases List.mem_cons.mp (h.perm.mem_iff.mp hl) with rfl | hl
    · exact eu
    rcases List.mem_cons.mp hl with rfl | hl
    · exact eq
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ej
    by_cases a : l = t
    · exact a.symm ▸ e
    exact zero _ (by simp [(List.mem_erase_of_ne a).mpr hl])
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨p,hp,ne⟩ := hi.distinct _ (hi.pre.realSub _ (h.old ht)) _
        (hi.pre.realSub _ hu) (h.disjoint ht).1
      obtain ⟨w,hw,he⟩ := ext _ (generator σ hp)
      obtain ⟨hd,eq⟩ := (hs w).mp hw
      have prod : xor (w i) (w k) = w u := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hd
      refine ⟨_,hw,?_⟩
      cases e : w k
      · apply (ne ?_).elim
        rw [← he t (by simp [ht]),← he u (by simp),← bxor_false145 eq,← prod,e,Bool.xor_false]
      rfl
    exact ⟨_,onz,one _ hk⟩
  intro k hk l hl ne
  rcases List.mem_cons.mp hk with rfl | hk'
  · exact ⟨_,onz,by rw [ez,one _ ((List.mem_cons.mp hl).resolve_left ne.symm)]; decide⟩
  rcases List.mem_cons.mp hl with rfl | hl
  · exact ⟨_,onz,by rw [ez,one _ hk']; decide⟩
  have sub : u :: W.erase t ⊆ u :: W := List.Sublist.subset (List.erase_sublist.cons_cons _)
  obtain ⟨p,hp,hd⟩ := hi.distinct _ (hi.pre.realSub _ (old (sub hk'))) _
    (hi.pre.realSub _ (old (sub hl))) ne
  obtain ⟨w,hw,he⟩ := ext _ (generator σ hp)
  exact ⟨_,hw,by rw [he _ (sub hk'),he _ (sub hl)]; exact hd⟩

theorem exchange (ht : t ∈ W) (hp : 20 ≤ phi11 σ) :
    ∃ ρ, Exchange σ ρ W u i j t := by
  let d := !(xor (σ.sign i) (σ.sign t))
  obtain ⟨z,hz,zi,_,rest⟩ := h.pair
  have zt := rest t (h.old ht) (h.disjoint ht).2.1 (h.disjoint ht).2.2
  obtain ⟨τ,he,hr,hd,hs⟩ := impose (inst11_of_inst37 h.inst) hz
    (boolLinear_pair114 i t) (by rw [zi,zt]; rfl) d
  obtain ⟨ρ,hp'⟩ := (h.coordinates ht hs).present he σ.sign (bias σ)
  have hc : phi11 ρ = phi11 σ - 2 := by
    have := List.length_pos_of_mem ht
    rw [hp'.phi,phi11,h.inst.noAux,h.perm.length_eq,List.length_cons,List.length_cons,
      List.length_erase_of_mem ht]
    simp only [List.length_cons]; omega
  have dom (x) (hx : ρ.Dom x) := (hd _).mp ((hp'.points x).mp hx)
  refine ⟨ρ,hp'.clean (by omega),hp'.real,hp'.rank.symm ▸ hr,hc,
    fun e => h.bias_ne (hp'.constant.symm.trans e),fun _ hx => (dom _ hx).1,?_,
    ⟨d,fun _ hx => (dom _ hx).2⟩,?_⟩
  · intro x hx
    have eq : term σ x i = -term σ x t := by
      have hh := (dom _ hx).2
      have lemma' (p q a b : Bool) (e : xor a b = !(xor p q)) :
          signZ (xor p a) = -signZ (xor q b) := by
          rw [xor_opposite _ _ _ _ e,signZ_not]
      exact lemma' _ _ _ _ hh
    apply Bool.eq_iff_iff.mpr
    rw [hp'.test,target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ h.perm,
      List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    change (bias σ + (term σ x j + (term σ x u + ((W.erase t).map (term σ x)).sum))) % 3 = 0 ↔ _
    simp only [List.map_cons,List.sum_cons]
    rw [sum_map_perm_int145 _ (List.perm_cons_erase ht)]
    simp only [List.map_cons,List.sum_cons]; omega
  obtain ⟨w,hw,_,flip⟩ := h.flip
  have wi := flip _ h.rel.pair.left (fun e => by have := h.rel.nd; simp [e] at this)
  have wt := flip _ (h.old ht) (h.disjoint ht).2.2
  refine ⟨w,hp'.shift.mpr ((hs _).mpr ⟨hw,by rw [wi,wt]; rfl⟩),?_⟩
  intro l hl ne
  rw [hp'.real] at hl
  apply flip _ _ ne
  rcases List.mem_cons.mp ((List.mem_cons.mp hl).resolve_left ne) with rfl | hl
  · exact h.rel.real _ List.mem_cons_self
  exact h.old (List.mem_of_mem_erase hl)

end Linked

#print axioms Linked.exchange
#print axioms Exchange.linked

end KnuthChart
