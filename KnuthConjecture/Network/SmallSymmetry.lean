import KnuthConjecture.Network.AsymTest
import KnuthConjecture.Network.SmallVariation

set_option autoImplicit false

/-! # Critical equality on four independent or six dependent signs -/

namespace KnuthChart

open KnuthMatrix KnuthNet

theorem Solo.excluded {σ : State145} {i : Nat} {z : Bits} {L : List Nat}
    (h : Solo σ i z) (hr : Relates σ L) : i ∉ L := by
  intro hi
  have eq (k) (hk : k ∈ L) : z k = unitDir i k := by
    by_cases ne : k = i
    · simp [ne,h.flip,unitDir]
    simp [h.rest _ (hr.real _ hk) ne,unitDir,ne]
  have := hr.direction h.shift
  rw [par_congr eq,count_unit,count_once hr.nd hi] at this
  contradiction

end KnuthChart

namespace KnuthNet.Equality

open KnuthMatrix KnuthChart KnuthEquality TableSearch TableSearch.Variation

variable {σ : State145} {n : Net} {a : Nat → Nat} {i : Nat} {z : Bits} (h : Equality σ n a)
include h

theorem four_inputs (hd : σ.Fp.length = 4) (hm : σ.Re.length = 4) (hb : Balanced σ) :
    Symmetry σ n a := by
  have hp : phi11 σ = 16 := by rw [phi11,h.inst.noAux,hd,hm]; decide
  obtain ⟨m,he,hy,hand,_⟩ := h.expose_small (by
    have := h.span.length; have := h.price; unfold Net.price at *; unfold Net.surplus; omega)
  apply Symmetry.transfer _ h.fit.run he.fit.run h.reads he.reads hand
  apply Classical.byContradiction
  intro hn
  obtain ⟨act,_,hg⟩ := he.ordinary hy
  obtain ⟨e,f,hf,hl,err⟩ := he.independent_table hn hb (hm.trans hd.symm) (.refl _)
    (L := Variation.four) (by rw [hm]; rfl) (by simp [Variation.four])
  have := he.price
  have := he.span.length
  unfold Net.price at *
  exact Bool.false_ne_true (all_four.symm.trans (Variation.plain act hf (by omega) (by rw [hl]) err))

private theorem frame (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (hb : Balanced σ) (hs : Solo σ i z) :
    ∃ u L R, σ.Re.Perm (u :: (L ++ R)) ∧ L.length = 3 ∧ Relates σ (u :: L) ∧
      (n.X.length = 5 → u ∉ n.X.map a) := by
  obtain ⟨T,hr,ht⟩ := real_dependency h.inst (by omega)
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ ht
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ T, n.X.length = 5 → u ∉ n.X.map a := by
    by_cases len : n.X.length = 5
    · apply Classical.byContradiction
      intro no
      have sub (t) (ht : t ∈ T) : t ∈ n.X.map a :=
        Classical.byContradiction (fun he => no ⟨t,ht,fun _ => he⟩)
      obtain ⟨v,hv,eq⟩ := (h.free (by omega)).unit j
      have := hr.direction hv
      rw [par_congr (fun t ht => eq _ (sub t ht)),count_unit,count_once hr.nd hj] at this
      contradiction
    exact ⟨j,hj,fun e => (len e).elim⟩
  have k := hr.three_le h.inst ht
  have upper := nodup_length_le145 _ (σ.Re.erase i) hr.nd (fun t ht =>
    h.inst.normal.Renodup.mem_erase_iff.mpr ⟨fun e => hs.excluded hr (e ▸ ht),hr.real _ ht⟩)
  rw [List.length_erase_of_mem hs.real] at upper
  obtain ⟨w,hw,flip⟩ := balanced_flip h.fit.inst hb
  have eq := hr.direction hw
  rw [parityOver_filter145,List.filter_eq_self.mpr (fun k hk => flip k (hr.real _ hk)),
    decide_eq_false_iff_not] at eq
  have len : (T.erase u).length = 3 := by rw [List.length_erase_of_mem hu]; omega
  obtain ⟨R,perm⟩ := split_subset h.inst.normal.Renodup hr.nd (fun _ => hr.real _)
  exact ⟨u,_,R,perm.trans ((List.perm_cons_erase hu).append_right R),len,
    hr.perm (List.perm_cons_erase hu),hu'⟩

private theorem check_six (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (hb : Balanced σ) (hs : Solo σ i z) (ha : AndPorts n) (hy : n.Y = []) :
    Symmetry σ n a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨act,empty,hg⟩ := h.ordinary hy
  obtain ⟨u,L,R,perm,hl,hr,hu⟩ := h.frame hd hm hb hs
  let B := L ++ R
  let p := parityOver (u :: L) (oriented σ false σ.x0)
  have len : B.length = 5 := by
    have := perm.length_eq
    change σ.Re.length = B.length + 1 at this
    omega
  obtain ⟨f,hf⟩ := Six.label_list (perm.nodup_iff.mp h.inst.normal.Renodup)
    (V := six p) (by rw [← perm.length_eq,hm]; rfl)
  have he : (six p).Perm (σ.Re.map f) := hf ▸ (perm.map f).symm
  have hd' : f u = neg p (codeXor (Seven.five.take 3)) ∧ B.map f = Seven.five :=
    List.cons.inj hf
  have eq : L.map f = Seven.five.take 3 := by
    rw [← hd'.2,← hl,← List.map_take,show B = L ++ R from rfl,List.take_left]
  have ho : Oriented σ false false := hb.1
  obtain ⟨e,he'⟩ := ho.table h.fit.inst f he (by
    intro k hk
    obtain ⟨x,hx,ht⟩ := (hr.basis h.inst perm (len.trans hd.symm)).oriented false
      (fun r => (f r).testBit k)
    refine ⟨x,hx,fun j hj => ?_⟩
    rcases List.mem_cons.mp (perm.mem_iff.mp hj) with rfl | hj
    · rw [hr.value false hx,hd'.1,neg_bit _ _ _ hk,← eq,codeXor_bit]
      exact congrArg (xor p) (par_congr (fun t ht' => ht t (hr.sub perm t ht')))
    exact ht _ hj)
  have bad := h.failed hn he' he (by simp [six,Seven.five])
  have disp : Displays e n.v n.X (f ∘ a) := fun j hj =>
    (he' _ (real_of_mem h.inst (h.reads _ hj).1)).same (h.reads j hj).2
  have hp : phi11 σ = 18 := by rw [phi11,h.inst.noAux,hd,hm]; decide
  have nd := h.reads.nd h.opt (nonconstant h.inst (by omega))
  have := h.price
  have := h.span.length
  have := h.read_count
  unfold Net.price at *
  by_cases hx : n.X.length = 5
  · have sub : (n.X.map a).Perm B := by
      apply perm_of_nodup_subset145 _ _ nd _ (by rw [List.length_map]; omega)
      exact fun _ hj => (List.mem_cons.mp (perm.mem_iff.mp (h.read_subset hj))).resolve_left
        (fun e => hu hx (e ▸ hj))
    apply Bool.false_ne_true
    apply (trio p).symm.trans
    exact marked act disp (by omega) (by rw [← List.map_map,← hd'.2]; exact (sub.map f).symm)
      bad ha empty
  have sub := perm_of_nodup_subset145 _ _ nd h.read_subset (by rw [List.length_map]; omega)
  apply Bool.false_ne_true
  apply (trio_all p).symm.trans
  exact marked act disp (by omega) (by rw [← List.map_map]; exact he.trans (sub.map f).symm)
    bad ha empty

theorem six_inputs (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (hb : Balanced σ) (hs : Solo σ i z) (ha : AndPorts n) : Symmetry σ n a := by
  have hp : phi11 σ = 18 := by rw [phi11,h.inst.noAux,hd,hm]; decide
  obtain ⟨m,he,hy,hand,ap⟩ := h.expose_small (by
    have := h.span.length; have := h.price; unfold Net.price at *; unfold Net.surplus; omega)
  exact (he.check_six hd hm hb hs (ap ha) hy).transfer h.fit.run he.fit.run h.reads he.reads hand

#print axioms four_inputs
#print axioms six_inputs

end KnuthNet.Equality
