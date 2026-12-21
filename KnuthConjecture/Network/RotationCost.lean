import KnuthConjecture.Network.RotationRun

set_option autoImplicit false

/-! # Preservation of primary degrees and failure of the all-flip labeling -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

variable {S L M' : Row}

namespace Rotation
variable (h : Rotation σ n a q i j r p x y α β c S L M' R g)
include h

theorem branching : 3 ≤ h.net.d β := by
  have he : β ∈ h.net.U := List.mem_append_right _ h.right_aux
  rw [h.net.degree he]
  have pos := List.count_pos_iff.mpr (h.arg'.refs h.gate n.o)
  change 3 ≤ (r::S::[β,x,y]::[c,β,q]::R).flatten.count β + (refs n.G n.o).count β
  simp only [List.flatten_cons,List.count_append,List.count_cons_self,List.count_cons]
  omega

theorem retained (he : e ∈ n.X) (old : e ∉ n.R.flatten) : e ∉ h.net.R.flatten := by
  have nx : e ≠ x := fun eq => old (List.mem_flatten.mpr
    ⟨S,h.rows.mem_iff.mpr (by simp),eq.symm ▸ h.firstRow.mem_iff.mpr (by simp)⟩)
  have ny : e ≠ y := fun eq => old (List.mem_flatten.mpr
    ⟨L,h.rows.mem_iff.mpr (by simp),eq.symm ▸ h.secondRow.mem_iff.mpr (by simp)⟩)
  intro mem
  obtain ⟨s,hs,es⟩ := List.mem_flatten.mp mem
  change s ∈ r::S::[β,x,y]::[c,β,q]::R at hs
  by_cases hm : s ∈ r::S::R
  · exact old (List.mem_flatten.mpr ⟨_,(h.clean _ hm).2,es⟩)
  have new' : s = [β,x,y] ∨ s = [c,β,q] := by simp at hm hs;grind
  rcases new' with rfl | rfl
  · simp [nx,ny,h.fit.run.lin.sep he h.right_aux] at es
  simp [h.fit.run.lin.sep he h.mix,h.fit.run.lin.sep he h.right_aux,h.fit.run.lin.sep he h.turn.aux] at es

theorem ports' : AndPorts h.net := by
  intro C hc ac e he ce
  obtain ⟨one,rest⟩ := h.ports h.balanced C hc ac e he ce
  have old := (Net.private_reader (n := n) he one hc ce).1
  refine ⟨?_,rest⟩
  rw [n.degree (List.mem_append_left _ he),List.count_eq_zero.mpr old] at one
  rw [h.net.degree (List.mem_append_left _ he),List.count_eq_zero.mpr (h.retained he old)]
  exact one

theorem odd (hz : Shift σ w) (hf : ∀ l ∈ σ.Re, w l = true) :
    xor (n.v σ.x0 α) (n.v (xorDir σ.x0 w) α) = true := by
  have hv := dom_translate (base σ) hz
  have key (e) (he : e ∈ n.X) :=
    (h.reads.delta hz (base σ) _ he).trans (hf _ (h.read_real (List.mem_map_of_mem he)))
  have eq := h.signal.diff (base σ) hv
  rw [xor_exchange,key _ h.left,key _ h.right,Bool.xor_self] at eq
  have he := (h.first.signal h.fit.run).diff (base σ) hv
  change xor (n.v σ.x0 q) (n.v (xorDir σ.x0 w) q) = false at eq
  rw [xor_exchange,eq,key _ h.dx] at he
  exact he

theorem asym (hm : Equality σ m a) (gl : RowGlue h.net m) (val : m.v = h.net.v) :
    ¬Symmetry σ m a := by
  intro sy
  obtain ha | ⟨hb,w,hw,hin,_⟩ := sy.classify hm.fit.run hm.reads h.inst (by have := h.index;omega)
  · have := ha.limit h.inst
    have := h.big
    omega
  have hg : g ∈ m.G := gl.gates.symm ▸ h.gate
  obtain ⟨v,hv,flip⟩ := balanced_flip h.fit.inst hb
  have inputs (e) (he : e ∈ m.X) :=
    (hm.reads.delta hv (base σ) _ he).trans
      ((flip _ (hm.read_real (List.mem_map_of_mem he))).trans (hin e he).symm)
  have eq := hw.diff hm.fit.run (base σ) (dom_translate (base σ) hv) inputs α
    (hm.fit.run.chain.cover _ (h.arg.refs hg _))
  have zero : w α = false := by
    obtain ⟨a,b⟩ := (hw.gates _ hg).2 h.conj
    rcases h.arg with e|e <;> simp [e,a,b]
  have ne : α ≠ β := by have := h.distinct;simp at this;grind
  have old (v) : m.v v α = n.v v α := by rw [val];exact congrFun (h.old ne) v
  rw [old,old,h.odd hv flip,zero] at eq
  contradiction

theorem impossible : False := by
  have rd : Reads σ h.net a := by
    intro e he
    rw [h.input he]
    exact h.reads _ he
  have nc := nonconstant h.inst (by have := h.big;omega)
  have ho : Opt σ.Dom (target σ) (Input σ) h.net :=
    ⟨h.run,⟨by intro i hi;rw [h.input hi];exact h.opt.src.input _ hi⟩,fun t ht hs => h.fee.symm ▸ h.opt.low _ ht hs⟩
  obtain ⟨m,hm,hb,pm,mv,_,gl⟩ := ho.tidy_track nc h.run.holds
  have read : Reads σ m a := fun e he => by
    rw [Net.port,mv]
    exact rd e (gl.inputs ▸ he)
  have eq : Equality σ m a :=
    ⟨h.inst,h.large,by rw [pm,h.fee];exact h.price,hm,hb,read,h.lowerIH,h.rankIH⟩
  have main : MainCase σ m a := by
    refine ⟨eq,h.below,h.big,h.index,h.free,h.asym eq gl mv,?_⟩
    intro _ A ha ac x hx ax
    rw [gl.degree (List.mem_append_left _ hx),gl.inputs]
    exact h.ports' A (gl.gates ▸ ha) ac _ (gl.inputs ▸ hx) ax
  have hy : β ∈ m.Y := gl.keep _ h.right_aux h.branching
  have test : FunctionalPair σ m a β x y := by
    refine ⟨main,hy,by rw [gl.degree (List.mem_append_right _ hy)];exact h.branching,
      gl.inputs.symm ▸ h.dx,gl.inputs.symm ▸ h.dy,h.xy,?_⟩
    have hx : m.port x = n.port x := by rw [Net.port,mv];exact h.input h.dx
    have hy : m.port y = n.port y := by rw [Net.port,mv];exact h.input h.dy
    have hb : m.port β = (fun v => xor (n.v v x) (n.v v y)) := by rw [Net.port,mv];exact h.value
    rw [hb]
    exact Same.of_eq (fun v _ => by rw [show m.v v x = n.v v x from congrFun hx v,
      show m.v v y = n.v v y from congrFun hy v])
  exact test.no_and ⟨g,gl.gates.symm ▸ h.gate,h.conj,h.arg'⟩

end Rotation
end KnuthNet
