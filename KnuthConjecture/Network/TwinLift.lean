import KnuthConjecture.Network.Conditional

set_option autoImplicit false

/-! # Recovering a conditional triangle from a two-sided restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

local notation "F" => cut11 σ t p false

theorem on_outside (hm : Mounted F k a u i j) {W : List Nat}
    (hw : σ.Re.Perm (u::a i::a j::W)) (hz : Shift σ z) (b)
    (he : ∀ l ∈ W, z l = b) : t z = b := by
  obtain ⟨x,hx,y,hy,w,hw,hr⟩ := h.another hm hw
  have hf := h.full false
  have eq := hf.frequency (hf.old _ hr.pair.left) (hf.old _ hr.pair.right)
    (hf.old _ (hr.real _ List.mem_cons_self)) (fun _ hz =>
      hr.pair.dir (coordinateEvaluation_boolLinear _) hz) hz
  rw [he _ hx,he _ hy,he _ hw,Bool.xor_self] at eq
  exact (bxor_false145 eq.symm).symm

theorem balanced_of_rest (hm : Mounted F k a u i j) {W : List Nat}
    (hw : σ.Re.Perm (u::a i::a j::W)) (hs : EqualTriple σ ρ W u (a i) (a j))
    (hb : Balanced ρ) : Balanced σ := by
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 hs.clean) hb
  have lift := Shift.lift hz (fun _ hx => ((hs.dom _).mp hx).1)
  have he (l) (hl : l ∈ W) := hf l (hs.real.symm ▸ hl)
  have et := h.on_outside hm hw lift true he
  obtain ⟨ei,ej⟩ := Face.product (h.full false).toFace hm.direct hs
  have val {l} (hh : Same ρ.Dom (coord l) t) : z l = true := by
    have eq := hh.diff (base ρ) (dom_translate (base ρ) hz)
    simpa [coord,xorDir,h.linear.map_xor,et] using eq
  have eu := (h.full false).frequency (h.full false |>.old _ hm.direct.rel.pair.left)
    ((h.full false).old _ hm.direct.rel.pair.right)
    ((h.full false).old _ (hm.direct.rel.real _ List.mem_cons_self))
    (fun _ hz => hm.direct.rel.pair.dir (coordinateEvaluation_boolLinear _) hz) lift
  rw [val ei,val ej,et,Bool.xor_self] at eu
  refine balanced_of_shift h.fit.inst (hs.constant.symm.trans hb.1) lift ?_
  intro l hl
  rcases List.mem_cons.mp (hw.mem_iff.mp hl) with rfl | hl
  · exact bxor_false145 eu.symm
  rcases List.mem_cons.mp hl with rfl | hl
  · exact val ei
  exact (List.mem_cons.mp hl).elim (fun e => e.symm ▸ val ej) (he _)

theorem conditional (pack : Packed n) (ht : ¬TriangleFree F) :
    ∃ ρ W u i j e d g s L K, Conditional σ ρ n a W u i j q e d g s L K ∧
      (Balanced ρ → Balanced σ) := by
  obtain ⟨u,i,j,hm,hu⟩ := h.unread ht
  obtain ⟨W,hw⟩ := hm.direct.rel.remainder
  have perm := (h.full false).perm.trans hw
  obtain ⟨ρ,hs⟩ := (h.full false).equalize (by have := h.big;omega) hm.direct perm
    (fun _ hz => h.on_outside hm perm hz false)
  obtain ⟨A,ha,hc,ai,aj⟩ := hm.shared
  obtain ⟨g,hg,im⟩ := h.origin ha
  have gc := (Box.of_image im).2.2.2.trans hc
  obtain ⟨e,ge,ei⟩ := Box.reads.preimage im ai
  obtain ⟨d,gd,dj⟩ := Box.reads.preimage im aj
  obtain ⟨s,hl⟩ := h.arm pack hm hu ha aj hg im gc ge ei
  obtain ⟨L,hr⟩ := h.arm pack hm.swap hu ha ai hg im gc gd dj
  have ne : e ≠ d := by
    intro eq
    rw [eq,dj] at ei
    exact hm.direct.mobile.distinct.2.2 (congrArg a (Option.some.inj ei.symm))
  have hg' : FirstAnd n g := by
    have he : e ∈ n.U := List.mem_append_right _ hl.end'.aux
    have hd : d ∈ n.U := List.mem_append_right _ hr.end'.aux
    refine ⟨hg,gc,?_,?_⟩ <;> rcases Box.inputs ge gd ne with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,he,hd]
  have nr : L ≠ s := fun e => hl.end'.separate h.opt.run hr.end'.aux hr.end'.single ne (e ▸ hr.end'.mem)
  have pr := (List.perm_cons_erase hl.end'.row).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne nr).mpr hr.end'.row)).cons _)
  have same := h.value.restrict (fun _ hx => ((hs.dom _).mp hx).1)
  obtain ⟨hi,hj⟩ := Face.product (h.full false).toFace hm.direct hs
  exact ⟨ρ,W,_,_,_,_,_,_,_,_,_,⟨h.toMainCase,hl,hr,⟨hl.end',hr.end',hg',ge,gd,ne,pr⟩,
    hu,perm,⟨_,(h.full false).mobile hm.direct⟩,hs,same.trans hi.symm,same.trans hj.symm⟩,
      h.balanced_of_rest hm perm hs⟩

end TwinPivot
#print axioms TwinPivot.conditional
end KnuthNet
