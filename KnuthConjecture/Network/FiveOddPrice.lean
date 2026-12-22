import KnuthConjecture.Network.RarePair
import KnuthConjecture.Network.OddSeven

set_option autoImplicit false

/-! # A five-sign lower bound forces a private leaf -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n : Net} {r : Row} {q i j p : Nat} {b : Bool} {g : Box}
    {e : Nat} {W : List Nat} {s₁ : Row}

open Restriction in
/-- Orient the five signs so their bits have odd parity. With one
    sign omitted the circuit needs seven gates on the four free bits.
    With all signs it needs six gates, and pays for one more read. -/
theorem five_zero_price (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Fp.length = 4)
    (hm : σ.Re.length = 5) (hr : Relates σ σ.Re) (hc : bias σ % 3 = 0) : 11 ≤ n.price := by
  apply Nat.le_of_not_gt
  intro small
  have hv : n.price ≤ 10 := by omega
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
  let b := !(parityOver (u :: W) (signBit σ σ.x0))
  have orient : Oriented σ b false := by cases b <;> simp [Oriented] <;> omega
  have par : parityOver (u :: W) (oriented σ b σ.x0) = true := by
    unfold oriented
    rw [parityOver_xor (u :: W) (fun _ => b)]
    have e : parityOver (u :: W) (fun _ => b) = b := by
      cases b
      · rw [parityOver_filter145,List.filter_eq_nil_iff.mpr (fun _ _ => by decide)];rfl
      rw [parityOver_filter145,List.filter_eq_self.mpr (fun _ _ => rfl),← perm.length_eq,hm]
      rfl
    rw [e]
    simp [b]
  obtain ⟨l,hl,hu,real⟩ := dependent (L := quad) hi perm (hr.perm perm)
    (by omega) ⟨[],by simp⟩ (by change _ = 4;omega) b
  rw [par,show W.length = 4 by omega,show quad.take 4 = quad from rfl] at hu
  have lab : (u :: W).map l = signedFive true := by rw [List.map_cons,hl,hu];rfl
  have pm : (signedFive true).Perm (σ.Re.map l) := lab ▸ (perm.map l).symm
  obtain ⟨g,G,v,o,act,size,eq⟩ := ho.toOpt.active hb nc
    (by unfold Net.surplus; unfold Net.price at *;omega) ht
  have read (i) (hi' : i ∈ m.X) : a i ∈ σ.Re ∧ Same σ.Dom (wire v i) (coord (a i)) := by
    rw [eq _ hi']
    exact ⟨real_of_mem hi (ha _ hi').1,(ha _ hi').2⟩
  have cost {L : List (Quad → Bool)} {d : Nat} (perm : L.Perm ((m.X.map a).map l))
      (low : Restriction.Lower Odd.one L d) : d ≤ m.gates := by
    obtain ⟨model⟩ := signed h.inst orient l pm perm read real
    rw [as_five] at model
    have := low.cost act.chain act.sound act.result act.nd model
    omega
  unfold Net.price at le hv
  rcases cases with missing|full
  · have := cost (by rw [missing,hl]) Odd.seven
    omega
  have := cost (by rw [← lab];exact (full.map l).symm) Odd.six
  have := full.length_eq
  rw [List.length_map,← perm.length_eq,hm] at this
  omega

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
