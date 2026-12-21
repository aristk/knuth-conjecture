import KnuthConjecture.Network.RotationMatrix

set_option autoImplicit false

/-! # A realization with the unshifted sum feeding the conjunction -/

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
abbrev net (_h : Rotation σ n a q i j r p x y α β c S L M' R g) :=
  n.rotatePair q x y β c r S R

local notation "N" => h.net

theorem old (ne : e ≠ β) : (N).port e = n.port e := by
  funext v
  simp [Net.port,wire,net,Net.rotatePair,ne]

theorem value : (N).port β = (fun v => xor (n.v v x) (n.v v y)) := by
  funext v
  simp [Net.port,wire,net,Net.rotatePair]

theorem input (he : e ∈ n.X) : (N).port e = n.port e :=
  h.old (h.fit.run.lin.sep he h.right_aux)

theorem hold : Holds σ.Dom (N).v (N).R := by
  intro t ht
  change t ∈ r::S::[β,x,y]::[c,β,q]::R at ht
  by_cases old : t ∈ r::S::R
  · obtain ⟨hb,ho⟩ := h.clean _ old
    have eq : par (N).v t = par n.v t := by
      funext v
      exact par_congr (fun e he => congrFun (h.old (fun eq => hb (eq ▸ he))) v)
    rw [eq]
    exact h.fit.run.holds _ ho
  have nd := h.distinct
  simp at nd
  have mem : t = [β,x,y] ∨ t = [c,β,q] := by simp at ht old;grind
  rcases mem with rfl | rfl
  · change Fixed σ.Dom (fun v => xor ((N).port β v)
      (xor ((N).port x v) (xor ((N).port y v) false)))
    simp only [h.value,h.input h.dx,h.input h.dy]
    simp only [Net.port,wire,Bool.xor_false,Bool.xor_self]
    exact Fixed.const _ _
  change Fixed σ.Dom (fun v => xor ((N).port c v) (xor ((N).port β v) (xor ((N).port q v) false)))
  simp only [h.value,h.old nd.1.2.1,h.old (Ne.symm nd.2.2),Bool.xor_false]
  simp only [Bool.xor_comm (xor (n.v _ x) (n.v _ y))]
  exact h.signal'

theorem and_ok : g.ok σ.Dom (N).v := by
  have nd := h.distinct
  simp at nd
  have key := h.first.signal h.fit.run
  have same : Same σ.Dom (n.port β) (fun v => xor (n.v v α) ((N).port β v)) := by
    rw [h.value]
    refine (h.second.signal h.fit.run).trans (Same.symm ?_)
    refine (key.xor (Same.refl _ _)).trans (Same.of_eq (fun v _ => ?_))
    have undo (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by decide +revert
    exact undo _ _ _
  have ok := Box.and_shift (t := (N).port β) (h.fit.run.sound _ h.gate) h.conj
    h.arg h.arg' nd.2.1.1 same
  have ne : g.dst ≠ β := fun e => h.fit.run.chain.sep (List.mem_append_right _ h.right_aux)
    (mem_ids.mpr ⟨_,h.gate,e⟩)
  have both : Op σ.Dom true ((N).port α) ((N).port β) ((N).port g.dst) := by
    rw [h.old nd.2.1.1,h.old ne]
    exact ok
  rcases Box.inputs h.arg h.arg' nd.2.1.1 with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rw [Box.ok,h.conj,a,b]
  · exact both
  exact both.swap

theorem run : Runs σ.Dom (target σ) (N) := by
  refine ⟨h.lin,h.hold,h.wide,h.fit.run.chain,?_,?_⟩
  · intro A ha
    by_cases eq : A = g
    · exact eq ▸ h.and_ok
    have no : ¬A.reads β := fun e => eq (h.sole.only A ha e)
    have ne : A.dst ≠ β := fun e => h.fit.run.chain.sep (List.mem_append_right _ h.right_aux)
      (mem_ids.mpr ⟨_,ha,e⟩)
    change Op σ.Dom A.conj ((N).port A.a) ((N).port A.b) ((N).port A.dst)
    rw [h.old (show A.a ≠ β from fun e => no (.inl e.symm)),
      h.old (show A.b ≠ β from fun e => no (.inr e.symm)),h.old ne]
    exact h.fit.run.sound _ ha
  change Same σ.Dom (target σ) ((N).port n.o)
  rw [h.old h.sole.out.symm]
  exact h.fit.run.result

theorem fee : (N).price = n.price := by
  rw [Net.price,Net.gates,Net.price,Net.gates,h.rows.flatten.length_eq,h.rows.length_eq]
  simp only [net,Net.rotatePair,List.flatten_cons,List.length_append,List.length_cons,List.length_nil,
    h.secondRow.length_eq,h.length]

end Rotation
end KnuthNet
