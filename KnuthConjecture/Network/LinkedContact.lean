import KnuthConjecture.Network.ContactSaving
import KnuthConjecture.Network.InputEquation
import KnuthConjecture.Network.LinkedExchange

set_option autoImplicit false

/-! # The private reads of a linked triangle have no linear contacts

Suppose q meets the exterior input t. Put their signs opposite and
replace t by the XOR of the other read s and the missing triangle
sign. The resulting equality needs s at a private AND, although the
new linear equation uses it.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ ρ : State145} {n m : Net} {a : Nat → Nat} {W : List Nat} {u q s i t : Nat}

theorem Ports.row_isolated (h : Ports σ n a) (he : Equality σ n a)
    (hi : i ∈ n.X) (hr : i ∈ n.R.flatten) : Isolated σ (a i) := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,hm,mem⟩ := h _ (real_of_mem he.inst (he.reads _ hi).1) hn
  obtain ⟨g,hg,_,ha,hb⟩ := hm.shared
  have inj {r} (hr : r ∈ n.X) := he.reads.injective he.opt
    (nonconstant he.inst (by have := he.large; omega)) hi hr
  simp at mem
  rcases mem with e | e | e
  · exact hm.unread (List.mem_map.mpr ⟨_,hi,e⟩)
  · exact (Net.private_reader hm.left hm.first hg ha).1 ((inj hm.left e) ▸ hr)
  exact (Net.private_reader hm.right hm.second hg hb).1 ((inj hm.right e) ▸ hr)

theorem Below.row_isolated (ih : Below Lower σ) (ip : Below PortStep σ)
    (hi : Inst37 ρ) (hd : ρ.Fp.length < σ.Fp.length) (hp : 16 ≤ phi11 ρ)
    (hm : Fit ρ m) (he : (m.price : Int) + 6 ≤ phi11 ρ)
    (hq : q ∈ m.X) (hr : q ∈ m.R.flatten) (ht : t ∈ ρ.Re)
    (hv : Same ρ.Dom (m.port q) (coord t)) : Isolated ρ t := by
  have := ih.large hm (by omega) hd
  obtain ⟨k,ho,hb,cost,hx,hw,_,_,_,cnt⟩ := (ih.same hm (by omega) hd (by omega)).tidy_with
    (nonconstant hi (by omega)) hm.run.holds
  obtain ⟨d,hread⟩ := ho.src.reads
  have eq : Equality ρ k d :=
    ⟨hi,hp,by omega,ho,hb,hread,fun _ hu hh => ih _ hu (by omega),
      fun _ hu hh => ih.fullRank _ hu (by omega)⟩
  have hq' : q ∈ k.X := hx.symm ▸ hq
  have e : d q = t := ((hread q hq').2.symm.trans (by rwa [Net.port,hw])).name
    hm.inst (hread _ hq').1 (hi.normal.realSub _ ht)
  rw [← e]
  exact (ip _ hi hd _ _ eq).row_isolated eq hq'
    (List.count_pos_iff.mp (by rw [cnt q hq]; exact List.count_pos_iff.mpr hr))

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

private theorem restore (he : Exchange σ ρ W u (a q) (a s) (a t))
    (hm : Runs ρ.Dom (target ρ) m) (hx : m.X = n.X.erase q) (hv : m.v = n.v)
    (ht : t ∈ n.X) (nt : t ≠ q) (ns : t ≠ s) :
    ∃ k, Fit ρ k ∧ k.price = m.price + 1 ∧ s ∈ k.X ∧ s ∈ k.R.flatten ∧
      Same ρ.Dom (k.port s) (coord (a s)) := by
  have mt : t ∈ m.X := by rw [hx]; exact (List.mem_erase_of_ne nt).mpr ht
  have ms : s ∈ m.X := by rw [hx]; exact (List.mem_erase_of_ne h.ne).mpr h.right
  have read (l) (hl : l ∈ n.X) : Same ρ.Dom (m.port l) (coord (a l)) := by
    rw [Net.port,hv]; exact (h.reads _ hl).2.restrict he.sub
  have hr := h.sep.pair
  have prod : Same ρ.Dom (m.port t) (fun x => xor (coord u x) (parityOver [s] (m.v x))) := by
    apply ((read _ ht).trans he.same.symm).trans
    have hh : Same ρ.Dom (coord (a q)) (fun x => xor (coord u x) (coord (a s) x)) := by
      apply Same.of_diff
      intro x hx y hy
      rw [xor_exchange (coord u x)]
      exact (hr.swap.dir (coordinateEvaluation_boolLinear _)
        (difference_direction (he.sub _ hx) (he.sub _ hy))).symm
    apply hh.trans
    simpa [coord,parityOver,Net.port,wire] using
      (Same.refl ρ.Dom (coord u)).xor (read _ h.right).symm
  have sub : [s] ⊆ m.X.erase t := by simpa using (List.mem_erase_of_ne ns.symm).mpr ms
  obtain ⟨k,r,run,inputs,fresh,keep,row,price⟩ := hm.replace_input mt sub (by simp) _ prod
  refine ⟨k,⟨inst11_of_inst37 he.clean,run,?_⟩,price,
    by rw [inputs]; exact List.mem_cons_of_mem _ (sub List.mem_cons_self),
    row _ List.mem_cons_self,by rw [keep _ ms]; exact read _ h.right⟩
  intro l hl
  rw [inputs] at hl
  change Atom ρ (k.port l)
  apply atom_iff.mpr
  rcases List.mem_cons.mp hl with rfl | hl
  · exact .inr ⟨u,he.clean.normal.realSub _ (by rw [he.real]; simp),by rw [fresh]; exact Same.refl _ _⟩
  obtain ⟨ne,hl⟩ := hm.lin.inputs.mem_erase_iff.mp hl
  rw [keep _ hl]
  obtain ⟨neq,hl⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp (hx ▸ hl)
  refine .inr ⟨a l,he.clean.normal.realSub _ ?_,read _ hl⟩
  rw [he.real]
  by_cases eq : l = s
  · simp [eq]
  have e : a l ≠ a t := fun e => ne
    (h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) hl ht e)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).mpr
    (h.outside_mem l hl neq eq)))

theorem no_exterior_contact (hl : Linked σ W u (a q) (a s))
    (hn : ¬HasDirect σ) (ib : Below BalanceStep σ) (ip : Below PortStep σ)
    (ht : t ∈ n.X) (nt : t ≠ q) (ns : t ≠ s) : ¬Contact n q t := by
  intro hc
  have hp := h.big
  have hw := h.outside_mem t ht nt ns
  obtain ⟨ρ,he⟩ := hl.exchange hw hp
  have hd : ρ.Fp.length < σ.Fp.length := Nat.le_of_eq he.rank
  have pr := he.price
  have run := (h.fit.run.restrict he.sub).target (Same.of_eq he.answer)
  have same := ((h.reads _ h.left).2.restrict he.sub).trans
    (he.same.trans ((h.reads _ ht).2.restrict he.sub).symm)
  obtain ⟨m,hm,hx,hv,cost⟩ := hc.save run h.basic (nonconstant he.clean (by omega))
    h.left ht nt.symm h.once same (fun g hg hq ht' => Bool.eq_false_iff.mpr fun e => nt.symm
      (h.outside_partner hp ip hl.rel.not_free hn ht (hl.isolated _ hw) hg e ht' h.left h.once hq))
  obtain ⟨k,hk,ck,hs,row,read⟩ := h.restore he hm hx hv ht nt ns
  have := h.price
  obtain ⟨_,_,eq,_⟩ := h.lowerIH.equality h.rankIH he.clean hd (by omega) hk (by omega)
  apply he.linked (ib _ he.clean hd _ _ eq)
  exact h.lowerIH.row_isolated ip he.clean hd (by omega) hk (by omega) hs row
    (by rw [he.real]; simp) read

end ReadTriangle

#print axioms ReadTriangle.no_exterior_contact

end KnuthNet
