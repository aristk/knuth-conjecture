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
theorem MainCase.free_phase (h : MainCase σ n a) (left : i ∈ n.X) (right : j ∈ n.X)
    (pivot : p ∈ σ.Fp) (odd : xor11 (a i) (a j) (σ.dir p) = true)
    (cost : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6)
    (price : ∀ b, ∃ m, Fit (side σ a i j p b) m ∧ (m.price : Int) + 3 ≤ phi11 (side σ a i j p b)) :
    ∃ b, let τ := side σ a i j p b
         ∀ x, τ.Dom x → ∃ y, τ.Dom y ∧ target τ x = target τ y ∧
           n.v x i ≠ n.v y i ∧ ∀ w ∈ n.X, w ≠ i → w ≠ j → n.v x w = n.v y w := by
  have pair : PairAt σ (xor11 (a i) (a j)) (a i) (a j) :=
    ⟨h.read_real (List.mem_map_of_mem left),h.read_real (List.mem_map_of_mem right),fun _ _ => rfl⟩
  have nc := nonconstant h.inst (by have := h.big; omega)
  obtain ⟨b,hm,hn,_,hc⟩ := cancelling_phase h.inst pivot pair.left pair.right
    (pair.ne pivot odd) (pair.survives h.inst pivot odd) (pair.equal pivot odd)
  let τ := side σ a i j p b
  let P := sect145 σ (xor11 (a i) (a j)) p b
  let k := rep145 P (a i)
  have sub : Sub σ (side σ a i j p b) := X11.netCutSub h.fit.inst (boolLinear_pair114 _ _) pivot odd b
  have ht := h.fit.sub sub
  obtain ⟨m,fit,fee⟩ := price b
  have : (side σ a i j p b).Fp.length + 1 = σ.Fp.length := cut_dim11 _ pivot b
  have := h.big
  have side_cost : phi11 σ - phi11 (side σ a i j p b) = 6 := cost b
  obtain ⟨z,hz,hk,hf⟩ := h.lowerIH.free_zero fit (by omega) (by omega) fee hm hn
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
  · have hs := ((h.reads _ left).2.restrict sub.dom).trans
      (same_of_col ht.inst (rep_colEq145 P (h.reads _ left).1).2)
    intro e
    have hh := hs.symm.agree hx hy e
    change x k = xor (x k) (z k) at hh
    change z k = true at hk
    simp [hk] at hh
  intro w hw ni nj
  have hu := h.reads _ hw
  have nd : a w ≠ a i := fun e => ni (h.reads.injective h.opt nc hw left e)
  have ne : a w ≠ a j := fun e => nj (h.reads.injective h.opt nc hw right e)
  have h0 : z (a w) = false := by
    by_cases hz' : zeroCol145 P.Fp P.dir (a w) = true
    · exact hz.zero_col hz'
    have hcol := (rep_colEq145 P hu.1).2
    rw [hz.col hcol]
    apply hf _ (rep_mem_reps145 P ((mem_nz145 P _).mpr ⟨hu.1,Bool.eq_false_iff.mpr hz'⟩))
    intro e
    rw [e] at hcol
    exact (hc _ ((mem_cls145 _ _ _).mpr ⟨hu.1,colEq_symm145 hcol⟩)).elim nd ne
  exact (hu.2.restrict sub.dom).agree hx hy (by simp [coord,y,xorDir,h0])

theorem _root_.KnuthChart.PairAt.four_at (pair : PairAt σ (xor11 i j) i j)
    (hi : Inst37 σ) (pivot : p ∈ σ.Fp) (odd : xor11 i j (σ.dir p) = true)
    (he : ∀ b, cost11 σ (xor11 i j) p b = 6) : FourAt σ i := by
  obtain ⟨b,hm,hn,_,_⟩ := cancelling_phase hi pivot pair.left pair.right
    (pair.ne pivot odd) (pair.survives hi pivot odd) (pair.equal pivot odd)
  have cut : Sub σ (cut11 σ (xor11 i j) p (!b)) := X11.netCutSub (inst11_of_inst37 hi) (boolLinear_pair114 _ _) pivot odd (!b)
  have hu := opposite_real hi pivot hm hn
  let τ := cut11 σ (xor11 i j) p (!b)
  have sub : τ.S ⊆ σ.Re := by
    intro w hw
    have hh := (mem_reps145 (sect145 σ _ p (!b)) w).mp hw
    exact real_of_mem hi ((mem_nz145 _ w).mp hh.1).1
  obtain ⟨v,hv,hnv⟩ := collision_zero hi cut.inst (cut_dim11 _ pivot (!b)) sub
    (Int.le_of_eq (he _).symm) pair.left pair.right (pair.ne pivot odd)
    (same_of_col cut.inst (pair.equal pivot odd))
  have hvc := (mem_cancel_iff hi pivot).mpr ⟨hv,hnv⟩
  obtain ⟨w,hw,eq⟩ := PairAt.of_cancel hi odd hvc (sub hv) (colEq_refl145 _ _ _)
  have nv : v ≠ i := by
    intro e
    have eq' : rep145 (sect145 σ (xor11 i j) p (!b)) i = v :=
      (congrArg _ e.symm).trans eq
    exact hnv (Eq.mp (congrArg (fun l => l ∈ τ.Re) eq') hu)
  have nw : w ≠ i := by
    intro e
    have hh := (hw.members hi pivot odd (!b)).2.1
    have eq' : rep145 (sect145 σ (xor11 i j) p (!b)) i = v :=
      (congrArg _ e.symm).trans (hh.trans eq)
    exact hnv (Eq.mp (congrArg (fun l => l ∈ τ.Re) eq') hu)
  refine ⟨j,(List.mem_erase_of_ne (pair.ne pivot odd).symm).mpr (hi.normal.realSub _ pair.right),
    v,(List.mem_erase_of_ne nv).mpr (hi.normal.realSub _ hw.left),
    w,(List.mem_erase_of_ne nw).mpr (hi.normal.realSub _ hw.right),?_⟩
  intro t ht
  rw [Bool.xor_assoc,hw.sum _ ht]
  simp [xor11,Bool.xor_left_comm]

namespace BranchRow

variable (h : BranchRow σ n a q i j r p)
include h

theorem free_phase (he : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6) :
    ∃ b, let τ := side σ a i j p b
         ∀ x, τ.Dom x → ∃ y, τ.Dom y ∧ target τ x = target τ y ∧
           n.v x i ≠ n.v y i ∧ ∀ w ∈ n.X, w ≠ i → w ≠ j → n.v x w = n.v y w := by
  apply h.toMainCase.free_phase h.left h.right h.pivot h.odd he
  intro b
  have := h.big
  have := h.price
  have := h.branch
  have hfee : phi11 σ - phi11 (side σ a i j p b) = 6 := he b
  obtain ⟨_,m,_,_,_,fit,_,_,_,fee,_⟩ := h.project b (by omega)
  exact ⟨_,fit,by omega⟩

theorem apart (he : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6) :
    Apart [q,i] n.G := by
  let l := xor11 (a i) (a j)
  have no := nonconstant h.inst (by have := h.big; omega)
  have nq := h.opt.run.lin.sep h.left h.turn.aux
  have coll := h.pair.four_at h.inst h.pivot h.odd he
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
