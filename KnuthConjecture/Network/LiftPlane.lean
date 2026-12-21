import KnuthConjecture.Network.LiftPair

set_option autoImplicit false

/-! # Equalizing the three signs seen by one projected AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

def toggleBit (x : Bits) (b : Bool) : Bits := fun i => b && x i

theorem toggle_shift (hx : Shift σ x) (b : Bool) : Shift σ (toggleBit x b) := by
  cases b
  · exact Shift.origin σ
  rw [show toggleBit x true = x by funext i; simp [toggleBit]]
  exact hx

theorem _root_.KnuthChart.EqualTriple.flip (hs : EqualTriple σ ρ W u i j) :
    EqualTriple σ ρ W u j i :=
  {hs with dom := fun x => (hs.dom x).trans (and_congr_right (fun _ => and_comm))}

namespace LiftPair
variable (h : LiftPair σ τ n a m d f u i j x y g e c)
include h

theorem rest (hi : q ∈ n.X) (he : q ≠ i) : x (a q) = false :=
  h.first.rest _ (h.read_real (List.mem_map_of_mem hi))
    (fun e => he (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hi h.input e))
    (fun e => h.unread (List.mem_map.mpr ⟨_,hi,e⟩))

theorem parity (hw : σ.Re.Perm (u::a i::a j::W)) (hz : Shift σ z)
    (hf : ∀ t ∈ W, z t = false) : xor (z (a i)) (z (a j)) = z u := by
  let w := xorDir (xorDir z (toggleBit x (z (a i)))) (toggleBit y (z (a j)))
  have he : Invisible σ n a w := by
    refine ⟨(hz.add (toggle_shift h.first.shift _)).add (toggle_shift h.second.shift _),?_⟩
    intro l hl
    by_cases ei : l = i
    · simp [w,toggleBit,xorDir,ei,h.first.first,h.swap.rest h.input h.ne]
    by_cases ej : l = j
    · simp [w,toggleBit,xorDir,ej,h.second.first,h.rest h.swap.input h.ne.symm]
    have hm := hw.mem_iff.mp (h.read_real (List.mem_map_of_mem hl))
    have hv := nonconstant h.inst (by have := h.big;omega)
    simp only [List.mem_cons] at hm
    have hu := ((hm.resolve_left (fun e => h.unread (List.mem_map.mpr ⟨_,hl,e⟩))).resolve_left
      (fun e => ei (h.reads.injective h.opt hv hl h.input e))).resolve_left (fun e => ej (h.reads.injective h.opt hv hl h.swap.input e))
    simp [w,toggleBit,xorDir,hf _ hu,h.rest hl ei,h.swap.rest hl ej]
  have eq := congrFun (h.reads.invisible_iff.mp h.separates _ he) u
  simp [w,xorDir,toggleBit,h.first.second,h.second.second] at eq
  exact eq.symm

theorem plane : ∃ W ρ, σ.Re.Perm (u::a i::a j::W) ∧ EqualTriple σ ρ W u (a i) (a j) := by
  obtain ⟨a₁,a₂,a₃⟩ := h.mobile.distinct
  have hi := (List.mem_erase_of_ne a₁).mpr h.mobile.real.2.1
  have hj := (List.mem_erase_of_ne a₃.symm).mpr ((List.mem_erase_of_ne a₂).mpr h.mobile.real.2.2)
  have hw := (List.perm_cons_erase h.mobile.real.1).trans
    (((List.perm_cons_erase hi).trans ((List.perm_cons_erase hj).cons _)).cons _)
  obtain ⟨ρ,hs⟩ := h.mobile.equalize h.inst (by have := h.big;omega) hw (fun _ => h.parity hw)
  exact ⟨_,_,hw,hs⟩

theorem active (hw : σ.Re.Perm (u::a i::a j::W)) (hs : EqualTriple σ ρ W u (a i) (a j)) :
    ¬Fixed ρ.Dom (n.port i) := by
  intro hi
  have hc := ((h.reads _ h.input).2.symm.restrict hs.sub).fixed hi
  obtain ⟨p,hp,hn⟩ := h.free _ h.mobile.real.2.1 _ h.mobile.real.2.2 _ h.mobile.real.1
  obtain ⟨z,hz,eq⟩ := hs.extend _ (generator σ hp)
  have he := h.parity hw ((show Shift σ (σ.dir p) from generator σ hp).add (hz.lift hs.sub))
    (by intro l hl; simp [xorDir,eq _ hl])
  have hv := (hs.dom _).mp (base ρ)
  have hv' := (hs.dom _).mp (dom_translate (base ρ) hz)
  have ha := hz.still hc
  have hu : z u = false := by
    have := hv'.2.1
    rw [show signBit σ (xorDir ρ.x0 z) (a i) = signBit σ ρ.x0 (a i) from
      (signBit_eq _ _).mpr (by simp [xorDir,ha]),hv.2.1] at this
    cases ea : ρ.x0 u <;> simpa [xorDir,ea] using ((signBit_eq _ _).mp this).symm
  have hj : z (a j) = false := by
    have := hv'.2.2
    rw [show signBit σ (xorDir ρ.x0 z) u = signBit σ ρ.x0 u from
      (signBit_eq _ _).mpr (by simp [xorDir,hu]),← hv.2.2] at this
    cases ea : ρ.x0 (a j) <;> simpa [xorDir,ea] using (signBit_eq _ _).mp this
  exact hn (by simpa [xorDir,ha,hu,hj] using he)

end LiftPair
end KnuthNet
