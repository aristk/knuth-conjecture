import KnuthConjecture.Network.RarePair
import KnuthConjecture.Network.FiveOddTable

set_option autoImplicit false

/-! # A five-sign lower bound forces a private leaf -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n : Net} {r : Row} {q i j p : Nat} {b : Bool} {g : Box}
    {e : Nat} {W : List Nat} {s₁ : Row}

open TableSearch

private theorem five_zero_search (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Fp.length = 4)
    (hm : σ.Re.length = 5) (hr : Relates σ σ.Re) (hc : bias σ % 3 = 0)
    (hv : n.price ≤ 10) :
    ∃ p, let z := neg p (codeXor Five.four)
         let t := goal false (z :: Five.four)
         possible t 6 Five.four = true ∨ possible t 5 (z :: Five.four) = true := by
  have hp : phi11 σ = 14 := by rw [phi11,hi.noAux,hd,hm];rfl
  have nc := nonconstant hi (by omega)
  obtain ⟨m,ho,hb,le⟩ := h.best nc
  obtain ⟨a,ha⟩ := ho.src.reads
  have ht := (ho.toOpt.fit h.inst).two_inputs hi (by omega)
  have := (ha.span ho.run hi (by omega) (.inl (by omega))).length
  have nd := ha.nd ho.toOpt nc
  have sub (j) (hj : j ∈ m.X.map a) : j ∈ σ.Re := by
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  obtain ⟨u,W,perm,cases⟩ : ∃ u W, σ.Re.Perm (u::W) ∧
      (m.X.map a = W ∨ (m.X.map a).Perm (u::W)) := by
    by_cases large : σ.Re.length ≤ (m.X.map a).length
    · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < σ.Re.length))
      exact ⟨_,_,List.perm_cons_erase hu,.inr ((perm_of_nodup_subset145 _ _ nd sub large).trans
        (List.perm_cons_erase hu))⟩
    obtain ⟨R,perm⟩ := split_subset hi.normal.Renodup nd sub
    have eq := perm.length_eq
    rw [List.length_append,List.length_map] at eq
    rw [List.length_map] at large
    have one : R.length = 1 := by omega
    obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp one
    exact ⟨u,_,perm.trans List.perm_append_comm,.inl rfl⟩
  have len := perm.length_eq
  rw [List.length_cons] at len
  let p := parityOver (u::W) (oriented σ false σ.x0)
  let z := neg p (codeXor Five.four)
  obtain ⟨f,hf⟩ := Six.label_list (perm.nodup_iff.mp hi.normal.Renodup)
    (V := z :: Five.four) (by rw [← perm.length_eq,hm];rfl)
  have hw : (z :: Five.four).Perm (σ.Re.map f) := hf ▸ (perm.map f).symm
  obtain ⟨hu,hl⟩ := List.cons.inj hf
  have orient : Oriented σ false false := hc
  have rel := hr.perm perm
  obtain ⟨sample,shown⟩ := orient.table h.inst f hw (by
    intro k hk
    obtain ⟨x,hx,eq⟩ := (rel.basis hi perm (by omega)).oriented false
      (fun r => (f r).testBit k)
    refine ⟨x,hx,fun j hj => ?_⟩
    rcases List.mem_cons.mp (perm.mem_iff.mp hj) with rfl | hj
    · rw [rel.value false hx,hu,show z = neg p _ from rfl,neg_bit _ _ _ hk,← hl,codeXor_bit]
      exact congrArg (xor p) (par_congr eq)
    exact eq j hj)
  obtain ⟨g,G,w,o,active,hlen,hw'⟩ := ho.toOpt.active hb nc (by unfold Net.surplus;unfold Net.price at *;omega) ht
  have disp : Displays sample w m.X (f ∘ a) := by
    intro i hi'
    rw [hw' _ hi']
    exact (shown _ (real_of_mem hi (ha _ hi').1)).same (ha _ hi').2
  refine ⟨p,?_⟩
  rcases cases with eq | eq
  · have := congrArg List.length eq
    rw [List.length_map] at this
    exact .inl (adequate sample 6 active disp (by unfold Net.price at *;omega)
      (by rw [← List.map_map,eq,hl]))
  have := eq.length_eq
  rw [List.length_cons,List.length_map] at this
  exact .inr (adequate sample 5 active disp (by unfold Net.price at *;omega)
    (by rw [← List.map_map];exact (hf ▸ (eq.map f).symm)))

theorem five_zero_price (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Fp.length = 4)
    (hm : σ.Re.length = 5) (hr : Relates σ σ.Re) (hc : bias σ % 3 = 0) : 11 ≤ n.price := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨p,hp⟩ := five_zero_search h hi hd hm hr hc (by omega)
  rcases hp with hp | hp
  · exact Bool.false_ne_true ((Five.missing p).symm.trans hp)
  exact Bool.false_ne_true ((Five.full p).symm.trans hp)

#print axioms five_zero_price

/-! ## A private pair must have a leaf with no outside occurrence -/

namespace RarePair
variable (h : RarePair σ n a q i j r p g e s₁ W)
include h

theorem one (cmp : KnuthChart.Comparison σ τ (a i) (a j) p b) :
    n.d i = 1 ∨ n.d j = 1 := by
  obtain ⟨ρ,d,view,rel,same⟩ := h.zero_slice cmp
  have fi : Fixed ρ.Dom (n.port i) :=
    ((h.reads _ h.left).2.restrict view.sub).fixed ⟨d,fun _ e => ((view.dom _).mp e).2.2⟩
  have fj : Fixed ρ.Dom (n.port j) := by
    have sub (x) (hx : ρ.Dom x) : τ.Dom x :=
      (cmp.dom x).mpr ⟨view.sub x hx,((view.dom x).mp hx).2.1⟩
    apply ((h.reads _ h.right).2.restrict view.sub).fixed
    apply (cmp.same.symm.restrict sub).fixed
    exact ⟨d,fun _ e => ((view.dom _).mp e).2.2⟩
  have run := (h.fit.run.restrict view.sub).target same
  obtain ⟨_,_,mv,fee⟩ := run.lin.fix_pair run.holds h.left h.right h.ne fi fj
  have := h.potential
  have := view.price
  obtain ⟨m,f,tr,hx,price⟩ := run.move h.basic (nonconstant view.clean (by omega)) mv
  have fit : Fit ρ m := by
    refine ⟨inst11_of_inst37 view.clean,tr.run,?_⟩
    intro w hw
    rw [tr.val]
    obtain ⟨nj,hw⟩ := (h.fit.run.lin.inputs.erase i).mem_erase_iff.mp
      (show w ∈ (n.X.erase i).erase j from hx ▸ hw)
    obtain ⟨ni,hw⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hw
    have inj {x} := h.reads.injective (j := x) h.opt (nonconstant h.inst (by omega)) hw
    have mem : a w ∈ ρ.Re := by
      have := view.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hw))
      simpa [mt (inj h.left) ni,mt (inj h.right) nj] using this
    exact atom_iff.mpr (.inr ⟨_,view.clean.normal.realSub _ mem,(h.reads _ hw).2.restrict view.sub⟩)
  have := view.rank
  have := h.rank6
  have len := view.perm.length_eq
  rw [h.seven,List.length_cons,List.length_cons] at len
  have := five_zero_price fit view.clean (by omega) (by omega) rel view.constant
  have := h.price16
  have := h.degrees h.left
  have := h.degrees h.right
  unfold Net.linearCost at price
  unfold Net.d Net.L at *
  omega

end RarePair

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem rare : ∃ W, RarePair σ n a q i j r p g e s₁ W := by
  obtain ⟨_,_,_,cmp⟩ := h.comparison
  rcases cmp with cmp|cmp
  · exact h.unusual cmp
  obtain ⟨W,rare⟩ := h.reverse.unusual cmp
  exact ⟨W,rare.rev⟩

theorem single_input : n.d i = 1 ∨ n.d j = 1 := by
  obtain ⟨_,rare⟩ := h.rare
  obtain ⟨_,_,_,cmp⟩ := h.comparison
  rcases cmp with cmp|cmp
  · exact rare.one cmp
  exact (rare.rev.one cmp).symm

end ClosePair

end KnuthNet
