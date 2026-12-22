import KnuthConjecture.Network.PairColumns

set_option autoImplicit false

/-! # Changing one shifted argument to the difference of the two -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


def Net.switchPair (n : Net) (i j d : Nat) (R : Rows) : Net :=
  {n with R := [d,i,j]::R, v := extend n.v d (fun v => xor (n.v v i) (n.v v j))}

structure PairSwitch (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (r : Row)
    (i j e d : Nat) (g : Box) (R : Rows) : Prop extends MainCase σ n a where
  turn : PivotRow n q r
  pair : ShiftedPair n q r i j e d g
  coupled : Coupled n r e d
  clear : ClearColumn σ n q j d R
  balanced : Balanced σ
  swings : Swings σ n e

namespace PairSwitch
variable {g A B : Box} {u w : Nat} {c e d l : Nat} {s : Row}
variable (h : PairSwitch σ n a q r i j e d g R)
include h

abbrev net (_h : PairSwitch σ n a q r i j e d g R) := n.switchPair i j d R
local notation "N" => h.net


theorem left_aux : e ∈ n.Y := (h.pair.left.aux h.turn h.fit.run.lin).1
theorem right_aux : d ∈ n.Y := (h.pair.right.aux h.turn h.fit.run.lin).1

theorem old (ne : l ≠ d) : (N).port l = n.port l := by
  funext v
  simp [net,Net.switchPair,Net.port,wire,extend,ne]

theorem val : (N).port d = (fun v => xor (n.v v i) (n.v v j)) := by
  funext v
  simp [net,Net.switchPair,Net.port,wire,extend]

theorem input (hl : l ∈ n.X) : (N).port l = n.port l :=
  h.old (h.fit.run.lin.sep hl h.right_aux)

theorem lin : Lin n.X n.Y ([d,i,j]::R) n.P := by
  have hi := h.pair.left.input
  have hj := h.pair.right.input
  have sq := h.clear.lin.square
  refine ⟨h.fit.run.lin.names,?_,h.fit.run.lin.ports,⟨sq.cols,sq.size,?_⟩⟩
  · intro l hl
    rw [List.flatten_cons,List.mem_append] at hl
    rcases hl with hl | hl
    · simp at hl
      rcases hl with rfl | rfl | rfl
      · exact List.mem_append_right _ h.right_aux
      · exact List.mem_append_left _ hi
      exact List.mem_append_left _ hj
    exact h.fit.run.lin.rows _ (h.clear.retained hl)
  intro w hw he
  have qj := h.fit.run.lin.sep hj h.right_aux
  have qd := (h.pair.right.aux h.turn h.fit.run.lin).2
  have zero {l} (hl : l ∈ n.X) : w l = false := hw _ (fun h' => h.fit.run.lin.out h' hl)
  have wd : w d = false := by
    have := he _ List.mem_cons_self
    simpa [parityOver,zero hi,zero hj] using this
  let z l := if l = d then w q else w l
  have all : ∀ l, z l = false := by
    refine sq.det z (fun l hl => ?_) ?_
    · have nd : l ≠ d := fun e => hl (e.symm ▸ h.right_aux)
      simp [z,nd,hw _ hl]
    intro L hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp [parityOver,z,qj,Ne.symm qd,zero hj]
    rw [par_congr (y := w) (fun l hm => ite_eq_right (show l ≠ d from
      fun e => h.clear.away (List.mem_flatten.mpr ⟨_,hl,e ▸ hm⟩)))]
    exact he _ (List.mem_cons_of_mem _ hl)
  intro l
  by_cases e : l = d
  · exact e.symm ▸ wd
  simpa [z,e] using all l

theorem hold : Holds σ.Dom (N).v ([d,i,j]::R) := by
  intro L hl
  rcases List.mem_cons.mp hl with rfl | hl
  · change Fixed σ.Dom (fun v => xor ((N).port d v)
      (xor ((N).port i v) (xor ((N).port j v) false)))
    simp only [h.val,h.input h.pair.left.input,h.input h.pair.right.input]
    simp only [Net.port,wire,Bool.xor_false,Bool.xor_self]
    exact Fixed.const _ _
  have eq : par (N).v L = par n.v L := by
    funext v
    exact par_congr (fun e he => congrFun (h.old
      (fun eq => h.clear.away (List.mem_flatten.mpr ⟨_,hl,eq ▸ he⟩))) v)
  rw [eq]
  exact h.clear.hold _ hl

theorem sound : Sound σ.Dom (N).v n.G := by
  intro A ha
  have nd : A.dst ≠ d := fun e => h.fit.run.chain.sep (List.mem_append_right _ h.right_aux)
    (mem_ids.mpr ⟨_,ha,e⟩)
  by_cases ad : A.reads d
  · obtain ⟨ac,ae⟩ := h.coupled.gates _ ha ad
    have op : Op σ.Dom true ((N).port e) ((N).port d) ((N).port A.dst) := by
      rw [h.old h.pair.ne,h.old nd]
      exact Box.and_shift (n := n) (g := A) (h.fit.run.sound _ ha) ac ae ad h.pair.ne
        (h.pair.shift h.fit.run (by rw [h.val];exact Same.refl _ _))
    rcases Box.inputs ae ad h.pair.ne with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [Box.ok,ac,a,b]
    · exact op
    exact op.swap
  change Op σ.Dom A.conj ((N).port A.a) ((N).port A.b) ((N).port A.dst)
  rw [h.old (Ne.symm (not_or.mp ad).1),h.old (Ne.symm (not_or.mp ad).2),h.old nd]
  exact h.fit.run.sound _ ha

theorem run : Runs σ.Dom (target σ) (N) := by
  refine ⟨h.lin,h.hold,?_,h.fit.run.chain,h.sound,?_⟩
  · intro L hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Nat.le_refl _
    exact h.clear.wide _ hl
  rw [show (N).o = n.o from rfl,h.old h.coupled.out.symm]
  exact h.fit.run.result

end PairSwitch
end KnuthNet
