import KnuthConjecture.Network.PrivateRewrite

set_option autoImplicit false

/-! # Corrections of a triangle arm at a single hyperplane -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}


theorem _root_.KnuthChart.Face.arm (h : Face σ τ t b) (hr : Relates τ [i,u,j]) :
    PairAt σ (fun v => xor (v i) (t v)) u j := by
  refine ⟨h.old _ hr.pair.left,h.old _ hr.pair.right,fun p hp => ?_⟩
  exact h.frequency (h.old _ hr.pair.left) (h.old _ hr.pair.right)
    (h.old _ (hr.real _ List.mem_cons_self)) (fun _ hz =>
      hr.pair.dir (coordinateEvaluation_boolLinear _) hz) (generator σ hp)

namespace AuxFace
variable (h : AuxFace σ n a q t p)
include h

theorem constant_port (he : e ∈ n.U) (hf : Fixed (cut11 σ t p b).Dom (n.port e)) : e = q := by
  have aff := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds
  have nc := nonconstant h.inst (by have := h.big;omega)
  rcases Affine.on_half h.linear (aff _ he) h.fit.inst h.pivot h.odd hf with old | shift
  · rcases List.mem_append.mp he with hx | hy
    · exact (h.opt.nonconstant nc _ hx old).elim
    exact (h.opt.aux_varies nc h.basic hy old).elim
  exact h.opt.distinct_wires nc h.basic he (List.mem_append_right _ h.aux) (shift.trans h.value.symm)

theorem shift (he : e ∈ n.U) (hi : i ∈ n.X) (ne : e ≠ i)
    (hs : Same (cut11 σ t p b).Dom (n.port e) (n.port i)) :
    Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i)) := by
  have aff := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds
  have mem : i ∈ n.U := List.mem_append_left _ hi
  rcases Affine.on_half h.linear ((aff _ he).xor (aff _ mem)) h.fit.inst h.pivot h.odd hs with
    old | shift
  · exact (ne (h.opt.distinct_wires (nonconstant h.inst (by have := h.big;omega))
      h.basic he mem old)).elim
  have eq := shift.trans h.value.symm
  simpa only [Net.port,wire,Same,Bool.xor_assoc,Bool.xor_comm (n.v _ i) (n.v _ q)] using eq

theorem arm_of (face : Face σ (cut11 σ t p b) t b)
    (tri : Relates (cut11 σ t p b) [u,a i,j])
    (he : e ∈ n.U) (hi : i ∈ n.X) (ne : e ≠ i)
    (hs : Same (cut11 σ t p b).Dom (n.port e) (n.port i))
    (ha : e ∈ n.Y → Colliding σ n e → ∃ r, PrivateEnd n e r) :
    e ≠ q ∧ (∃ r, PrivateEnd n e r) ∧ Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i)) := by
  have val := h.shift he hi ne hs
  have hy : e ∈ n.Y := by
    rcases List.mem_append.mp he with hx | hy
    · have eq := face.singleton (tri.perm (.swap _ _ _)) (h.read_real (List.mem_map_of_mem hx))
        ((((h.reads _ hx).2.restrict face.sub.dom).symm.trans hs).trans
          ((h.reads _ hi).2.restrict face.sub.dom))
      exact (ne (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hx hi eq)).elim
    exact hy
  have sum : Colliding σ n e := by
    have pr := face.arm (tri.perm (.swap _ _ _))
    refine ⟨_,pr.left,_,pr.right,val.trans (Same.trans ?_ (pr.form
      (linear_xor (coordinateEvaluation_boolLinear _) h.linear)))⟩
    exact (h.value.xor (h.reads _ hi).2).trans (Same.of_eq (by simp [coord,Bool.xor_comm]))
  refine ⟨?_,ha hy sum,val⟩
  rintro rfl
  have fixed := hs.symm.fixed (h.fixed _)
  exact varying_coord face.sub.inst (face.clean.normal.realSub _ tri.pair.left)
    (((h.reads _ hi).2.restrict face.sub.dom).symm.fixed fixed)

theorem arm (face : Face σ (cut11 σ t p b) t b)
    (tri : Relates (cut11 σ t p b) [u,a i,j])
    (he : e ∈ n.U) (hi : i ∈ n.X) (ne : e ≠ i)
    (hs : Same (cut11 σ t p b).Dom (n.port e) (n.port i)) (ha : AndInput n e) :
    e ≠ q ∧ (∃ r, PrivateEnd n e r) ∧ Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i)) := by
  exact h.arm_of face tri he hi ne hs (fun hy sum => h.private_sum hy ha sum)

theorem arm_port (face : Face σ (cut11 σ t p b) t b)
    (tri : Relates (cut11 σ t p b) [u,a i,j])
    (he : e ∈ n.U) (hi : i ∈ n.X) (ne : e ≠ i)
    (hs : Same (cut11 σ t p b).Dom (n.port e) (n.port i))
    (ha : e ∈ n.P) (pack : Packed n) :
    e ≠ q ∧ (∃ r, PrivateEnd n e r) ∧ Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i)) := by
  refine h.arm_of face tri he hi ne hs fun hy sum => ?_
  obtain ⟨_,_,_,hf,pr⟩ := h.comparison_form hy sum
  exact h.private_end hy ha (Nat.le_of_not_gt (fun hd => hf.no_collision pack hd ha pr))

theorem no_arm (face : Face σ (cut11 σ t p b) t b)
    (sum : Colliding σ n q) (aq : AndInput n q)
    (tri : Relates (cut11 σ t p b) [u,a i,j])
    (he : e ∈ n.U) (hi : i ∈ n.X)
    (hs : Same (cut11 σ t p b).Dom (n.port e) (n.port i)) (ha : AndInput n e) : e = i := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨eq,⟨r,er⟩,val⟩ := h.arm face tri he hi ne hs ha
  obtain ⟨s,qs⟩ := h.private_sum h.aux aq sum
  have off := er.separate h.fit.run h.aux qs.single eq
  obtain ⟨_,m,hm,mv,mg,up⟩ := er.grow h.toMainCase h.aux eq hi val
  obtain ⟨hy,deg⟩ := up (.inr off)
  rw [List.count_eq_zero.mpr off,qs.degree] at deg
  refine hm.no_branch_sum hy (by omega) ?_ ?_
  · unfold AndInput;rw [mg.gates];exact aq
  unfold Colliding Net.port at *
  rw [mv]
  exact sum

end AuxFace
end KnuthNet
