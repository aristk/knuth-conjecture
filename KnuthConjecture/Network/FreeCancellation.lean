import KnuthConjecture.Network.PaidBound
import KnuthConjecture.Network.PairFix

set_option autoImplicit false

/-! # Paying for a cancelled direction on a tight section -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

theorem Below.free_zero (ih : Below Lower σ) (ht : Fit τ m) (hp : 10 ≤ phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (hc : (m.price : Int) + 3 ≤ phi11 τ)
    (hi : i ∈ τ.S) (hr : i ∉ τ.Re) :
    ∃ z, Shift τ z ∧ z i = true ∧ ∀ j ∈ τ.S, j ≠ i → z j = false := by
  apply Classical.byContradiction
  intro hn
  have g : Grant τ m (coord i) :=
    ⟨ht.inst,ht.run,coordinateEvaluation_boolLinear _,fun t e => .inl (ht.atoms t e)⟩
  obtain ⟨ρ,gr,dim,_,_,_,_,phi⟩ := g.refund hi hr (fun _ _ he => he) hn
  have := ih.extra_input.paid_bound gr (gr.inst.accepts (by omega)) (by omega) (by omega)
  omega

open RowPair
namespace BranchRow

variable (h : BranchRow σ n a q i j r p)
include h

theorem free_phase (he : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6) :
    ∃ b, let τ := side σ a i j p b
         ∀ x, τ.Dom x → ∃ y, τ.Dom y ∧ target τ x = target τ y ∧
           n.v x i ≠ n.v y i ∧ ∀ w ∈ n.X, w ≠ i → w ≠ j → n.v x w = n.v y w := by
  have nc := nonconstant h.inst (by have := h.big; omega)
  obtain ⟨b,hm,hn,_,hc⟩ := cancelling_phase h.inst h.pivot h.pair.left h.pair.right
    (h.pair.ne h.pivot h.odd) (h.pair.survives h.inst h.pivot h.odd) (h.pair.equal h.pivot h.odd)
  let τ := side σ a i j p b
  let P := sect145 σ (xor11 (a i) (a j)) p b
  let k := rep145 P (a i)
  have ht := h.fit.sub (h.sub b)
  have hp := h.big
  have hd := h.rank b
  have := h.price
  have := h.branch
  have hfee : phi11 σ - phi11 (side σ a i j p b) = 6 := he b
  obtain ⟨_,m,_,_,_,fit,_,_,_,fee,_⟩ := h.project b (by omega)
  obtain ⟨z,hz,hk,hf⟩ := h.lowerIH.free_zero fit (by omega) (by omega) (by omega) hm hn
  refine ⟨b,?_⟩
  intro τ' x hx
  let y := xorDir x z
  have hy : τ.Dom y := dom_translate hx hz
  have eq : τ.Re.map (term τ y) = τ.Re.map (term τ x) := by
    apply List.map_congr_left
    intro w hw
    have hh := hf w (ht.inst.pre.realSub _ hw) (fun e => hn (e ▸ hw))
    simp [y,term,signBit,xorDir,hh]
  refine ⟨y,hy,?_,?_,?_⟩
  · rw [Bool.eq_iff_iff,target_iff ht.inst,target_iff ht.inst]
    unfold τ at eq
    rw [eq]
  · have hs := ((h.reads _ h.left).2.restrict (h.sub b).dom).trans
      (same_of_col ht.inst (rep_colEq145 P (h.reads _ h.left).1).2)
    intro e
    have hh := hs.symm.agree hx hy e
    change x k = xor (x k) (z k) at hh
    change z k = true at hk
    simp [hk] at hh
  intro w hw ni nj
  have hu := h.reads _ hw
  have nd : a w ≠ a i := fun e => ni (h.reads.injective h.opt nc hw h.left e)
  have ne : a w ≠ a j := fun e => nj (h.reads.injective h.opt nc hw h.right e)
  have h0 : z (a w) = false := by
    by_cases hz' : zeroCol145 P.Fp P.dir (a w) = true
    · exact hz.zero_col hz'
    have hcol := (rep_colEq145 P hu.1).2
    rw [hz.col hcol]
    apply hf _ (rep_mem_reps145 P ((mem_nz145 P _).mpr ⟨hu.1,Bool.eq_false_iff.mpr hz'⟩))
    intro e
    rw [e] at hcol
    exact (hc _ ((mem_cls145 _ _ _).mpr ⟨hu.1,colEq_symm145 hcol⟩)).elim nd ne
  exact (hu.2.restrict (h.sub b).dom).agree hx hy (by simp [coord,y,xorDir,h0])

theorem apart (he : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6) :
    Apart [q,i] n.G := by
  let l := xor11 (a i) (a j)
  have no := nonconstant h.inst (by have := h.big; omega)
  have nq := h.opt.run.lin.sep h.left h.turn.aux
  have coll : FourAt σ (a i) := by
    obtain ⟨b,hm,hn,_,_⟩ := cancelling_phase h.inst h.pivot h.pair.left h.pair.right
      (h.pair.ne h.pivot h.odd) (h.pair.survives h.inst h.pivot h.odd) (h.pair.equal h.pivot h.odd)
    have hu := opposite_real h.inst h.pivot hm hn
    let τ := side σ a i j p (!b)
    have sub : τ.S ⊆ σ.Re := by
      intro w hw
      have hh := (mem_reps145 (sect145 σ _ p (!b)) w).mp hw
      exact real_of_mem h.inst ((mem_nz145 _ w).mp hh.1).1
    obtain ⟨v,hv,hnv⟩ := collision_zero h.inst (h.sub (!b)).inst (h.rank _) sub
      (Int.le_of_eq (he _).symm) h.pair.left h.pair.right (h.pair.ne h.pivot h.odd)
      (same_of_col (h.sub (!b)).inst (h.pair.equal h.pivot h.odd))
    have hvc := (mem_cancel_iff h.inst h.pivot).mpr ⟨hv,hnv⟩
    obtain ⟨w,hw,eq⟩ := PairAt.of_cancel h.inst h.odd hvc (sub hv) (colEq_refl145 _ _ _)
    have nv : v ≠ a i := by rintro rfl; exact hnv (eq ▸ hu)
    have nw : w ≠ a i := by
      rintro rfl
      have hh := (hw.members h.inst h.pivot h.odd (!b)).2.1
      exact hnv ((hh.trans eq) ▸ hu)
    refine ⟨a j,(List.mem_erase_of_ne (h.pair.ne h.pivot h.odd).symm).mpr (h.reads _ h.right).1,
      v,(List.mem_erase_of_ne nv).mpr (h.inst.normal.realSub _ hw.left),
      w,(List.mem_erase_of_ne nw).mpr (h.inst.normal.realSub _ hw.right),?_⟩
    intro t ht
    rw [Bool.xor_assoc,hw.sum _ ht]
    simp [xor11,Bool.xor_left_comm]
  intro g hg ha hb
  have diff := h.opt.different no _ hg
  have rd : g.reads i ∧ g.reads q := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    unfold Box.reads
    grind
  cases cg : g.conj with
  | true =>
    have hd := h.turn.one h.basic i (List.mem_append_left _ h.left) h.ir
    have hu : 0 < (n.turn q r).d i := List.count_pos_iff.mpr (List.mem_append_right _
      (mem_ports.mpr ⟨rd.1.mem (box_refs hg n.o).1 (box_refs hg n.o).2,
        h.turn.names.mem_iff.mp (List.mem_append_left _ h.left)⟩))
    have := h.degrees h.left
    obtain ⟨_,_,_,hc⟩ := h.repeated h.left (by omega) hg cg rd.1
    exact hc.no_four coll
  | false =>
    apply h.opt.no_copy no hg (List.mem_append_left _ h.right)
    have op := h.opt.run.sound g hg
    unfold Box.ok at op
    rw [cg] at op
    obtain ⟨c,hc⟩ := h.signal.phase
    apply Same.trans op
    apply Same.of_phase (b := c)
    intro x hx
    have eq : n.v x q = xor c (xor (n.v x i) (n.v x j)) := hc x hx
    change xor (n.v x g.a) (n.v x g.b) = xor c (n.v x j)
    rcases Box.inputs rd.1 rd.2 nq with ⟨u,v⟩ | ⟨u,v⟩ <;>
      rw [u,v,eq] <;> simp [Bool.xor_left_comm,Bool.xor_comm]

#print axioms free_phase
#print axioms apart

end BranchRow
end KnuthNet
