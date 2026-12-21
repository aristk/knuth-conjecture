import KnuthConjecture.Network.OpenSum

set_option autoImplicit false

/-! # Freedom to set the common bit and the cost of the remaining network -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

def Opp (σ : State145) (i j : Nat) (b : Bool) : Domain :=
  fun v => σ.Dom v ∧ xor11 i j v = !b

namespace OpenSum
variable (h : OpenSum σ n a q i j r p b)
include h

theorem varies : ¬Fixed (Opp σ (a i) (a j) b) (target σ) := by
  obtain ⟨ρ,hr⟩ := h.rest false
  intro e
  apply nonconstant hr.clean (by have := h.big;have := hr.price;omega)
  exact (Same.of_eq (fun _ hx => hr.answer _ (hr.sub _ hx) (hr.side _ hx))).fixed
    (e.restrict fun _ hx => ⟨hr.sub _ hx,hr.side _ hx⟩)

theorem due (run : Runs (Opp σ (a i) (a j) b) (target σ) m)
    (hx : ∀ t ∈ m.X, t ∈ n.X ∧ t ≠ i ∧ t ≠ j)
    (hv : ∀ t ∈ m.X, ∀ v, Opp σ (a i) (a j) b v → m.v v t = n.v v t) :
    n.price ≤ m.price + 8 ∧ (m.price + 8 ≤ n.price → 24 ≤ phi11 σ) := by
  obtain ⟨ρ,hr⟩ := h.rest false
  have sub (v) (e : ρ.Dom v) : Opp σ (a i) (a j) b v := ⟨hr.sub _ e,hr.side _ e⟩
  have fit : Fit ρ m := by
    refine ⟨inst11_of_inst37 hr.clean,(run.restrict sub).target
      (Same.of_eq fun _ e => hr.answer _ (hr.sub _ e) (hr.side _ e)),?_⟩
    intro t ht
    obtain ⟨tx,ti,tj⟩ := hx _ ht
    have inj {s} (hs : s ∈ n.X) := h.reads.injective h.opt
      (nonconstant h.inst (by have := h.big;omega)) tx hs
    have mem : a t ∈ ρ.Re := by
      have := hr.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem tx))
      simpa [show a t ≠ a i from fun e => ti (inj h.left e),
        show a t ≠ a j from fun e => tj (inj h.right e)] using this
    exact atom_iff.mpr (.inr ⟨_,hr.clean.normal.realSub _ mem,
      (Same.of_eq fun v e => hv _ ht v (sub _ e)).trans ((h.reads _ tx).2.restrict hr.sub)⟩)
  have := h.cost hr fit
  have := hr.price
  omega

theorem fixed_q : Fixed (Opp σ (a i) (a j) b) (n.port q) :=
  (h.output.restrict fun _ e => e.1).fixed ⟨!b,fun _ e => e.2⟩

theorem change (v) (hv : Opp σ (a i) (a j) b v) :
    ∃ w, Opp σ (a i) (a j) b w ∧ target σ v = target σ w ∧ n.v v i ≠ n.v w i ∧
      n.v v q = n.v w q ∧ ∀ t ∈ n.X, t ≠ i → t ≠ j → n.v v t = n.v w t := by
  obtain ⟨ρ,hr⟩ := h.rest false
  obtain ⟨z,hz,zi,zj,rest⟩ := h.flip
  let w := xorDir v z
  have hw : Opp σ (a i) (a j) b w :=
    ⟨dom_translate hv.1 hz,by rw [← hv.2];simp [w,xor11,xorDir,zi,zj]⟩
  have same (t) (ht : t ∈ σ.Re) (ti : t ≠ a i) (tj : t ≠ a j) : v t = w t := by
    simp [w,xorDir,rest _ ht ti tj]
  have sub (t) (ht : t ∈ ρ.Re) : v t = w t := by
    have nd := List.nodup_cons.mp (hr.perm.nodup_iff.mp h.inst.normal.Renodup)
    exact same t (hr.perm.mem_iff.mpr (by simp [ht]))
      (fun e => (List.nodup_cons.mp nd.2).1 (e ▸ ht)) (fun e => nd.1 (by simp [← e,ht]))
  refine ⟨_,hw,?_,?_,h.fixed_q.eq hv hw,?_⟩
  · rw [← hr.answer _ hv.1 hv.2,← hr.answer _ hw.1 hw.2,Bool.eq_iff_iff,
      target_iff (inst11_of_inst37 hr.clean),target_iff (inst11_of_inst37 hr.clean)]
    rw [List.map_congr_left (show ∀ l ∈ ρ.Re, term ρ v l = term ρ w l from
      fun l hl => congrArg signZ ((signBit_eq ρ _).mpr (sub _ hl)))]
  · intro e
    have : v (a i) = w (a i) := (h.reads i h.left).2.symm.agree hv.1 hw.1 e
    simp [w,xorDir,zi] at this
  intro t ht ti tj
  have inj {s} (hs : s ∈ n.X) := h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) ht hs
  exact (h.reads _ ht).2.agree hv.1 hw.1 (same _ (h.read_real (List.mem_map_of_mem ht))
    (mt (inj h.left) ti) (mt (inj h.right) tj))

theorem linear_i (hg : g ∈ n.G) (gi : g.reads i) : g.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro cg
  have := (h.ports h.balanced _ hg cg _ h.left gi).1
  exact (Net.private_reader h.left this hg gi).1 (List.mem_flatten.mpr ⟨_,h.turn.row,h.ir⟩)

theorem no_meet (hg : g ∈ n.G) (gi : g.reads i) (gq : g.reads q) : False := by
  apply h.opt.no_copy (nonconstant h.inst (by have := h.big;omega)) hg (List.mem_append_left _ h.right)
  have op := h.opt.run.sound g hg
  rw [Box.ok,h.linear_i hg gi] at op
  obtain ⟨c,hc⟩ := h.signal.phase
  apply Same.trans op
  apply Same.of_phase (b := c)
  intro x hx
  have eq : n.v x q = xor c (xor (n.v x i) (n.v x j)) := hc x hx
  change xor (n.v x g.a) (n.v x g.b) = xor c (n.v x j)
  rcases Box.inputs gi gq (h.fit.run.lin.sep h.left h.turn.aux) with ⟨u,v⟩ | ⟨u,v⟩ <;>
    rw [u,v,eq] <;> simp [Bool.xor_left_comm,Bool.xor_comm]

end OpenSum

#print axioms OpenSum.change
#print axioms OpenSum.due
end KnuthNet
