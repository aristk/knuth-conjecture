import KnuthConjecture.Network.TrioStage

set_option autoImplicit false

/-! # Projecting the residue after fixing the third sign -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure TrioProjection (σ τ ρ : State145) (n : Net) (a : Nat → Nat) (q i j u : Nat)
    (r : Row) (t : Sig) (b : Bool) (m k l : Net) (f : Wiring) : Prop
    extends TrioCut σ τ ρ n a q i j u r t b where
  res : TrioResidue σ τ n a q r t b m
  trace : InputTrace ρ.Dom (target ρ) m k [u] f
  merged : Identified k l i j
  optimal : Opt ρ.Dom (target ρ) (Input ρ) l
  labels : Reads ρ l a
  once : m.d u = 1
  zero : bonus f m.G m.o = 0
  aligned : Aligned ρ
  locations : Ports ρ l a
  high : TriangleFree ρ → 16 ≤ phi11 ρ

namespace TrioCut
variable (h : TrioCut σ τ ρ n a q i j u r t b)
include h

theorem restrict (res : TrioResidue σ τ n a q r t b m) :
    Runs ρ.Dom (target ρ) m :=
  (res.run.restrict h.cut.sub).target (Same.of_eq h.output)

theorem third_fixed (res : TrioResidue σ τ n a q r t b m) : Fixed ρ.Dom (m.port u) := by
  apply ((res.reads _ (res.inputs.symm ▸ h.third)).2.restrict h.cut.sub).fixed
  exact Fixed.of_eq fun _ hx _ hy => (signBit_eq τ (a u)).mp
    (((h.cut _).mp hx).2.trans ((h.cut _).mp hy).2.symm)

theorem project (res : TrioResidue σ τ n a q r t b m)
    (hf : phi11 σ = 22 → FlipPair σ (a i) (a j)) :
    ∃ k l f, TrioProjection σ τ ρ n a q i j u r t b m k l f := by
  have run := h.restrict res
  have var := nonconstant h.clean (by have := h.lower;omega)
  have hw (s) (hs : s ∈ m.R) : 2 ≤ (omitNames [u] s).length := by
    have := res.one u h.rotate.swap.in_row h.third
    rw [(List.perm_cons_erase hs).flatten.count_eq,List.flatten_cons,List.count_append] at this
    have eq := length_omit [u] s (by simp)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at eq
    have := run.wide _ hs
    omega
  have ux : u ∈ m.X := res.inputs.symm ▸ h.third
  obtain ⟨k,f,tr⟩ := run.trace_inputs res.live var (show [u] ⊆ m.X by simp [ux])
    (by simp) (by simpa using h.third_fixed res) hw
  have ki : i ∈ k.X := by rw [tr.inputs,mem_omit,res.inputs];simp [h.left,h.distinct.2.1]
  have kj : j ∈ k.X := by rw [tr.inputs,mem_omit,res.inputs];simp [h.right,h.distinct.2.2]
  have rd (x) (hx : x ∈ k.X) : Same ρ.Dom (k.port x) (coord (a x)) := by
    rw [Net.port,tr.val]
    exact (res.reads _ (tr.marked_off hx).1).2.restrict h.cut.sub
  have eq := ((rd _ ki).trans (h.same.trans (rd _ kj).symm)).symm
  obtain ⟨l,hr,merge,_⟩ := tr.run.identify_full ki kj h.distinct.1 eq var
  have read : Reads ρ l a := by
    intro x hx
    rw [merge.inputs] at hx
    obtain ⟨nj,kx⟩ := tr.run.lin.inputs.mem_erase_iff.mp hx
    obtain ⟨mx,nu⟩ := tr.marked_off kx
    rw [res.inputs] at mx
    have inj {w} (hw : w ∈ n.X) := h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) mx hw
    rw [Net.port,merge.values]
    refine ⟨h.clean.normal.realSub _ ((h.real_all _).mpr ⟨h.face.perm.mem_iff.mp
      (h.read_real (List.mem_map_of_mem mx)),fun e => nj (inj h.right e),?_⟩),rd x kx⟩
    exact fun e => nu (List.mem_singleton.mpr (inj h.third e))
  have fee := tr.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] at fee
  have := res.cost
  have := res.used _ h.rotate.swap.in_row h.third
  have := merge.price
  obtain ⟨price,opt,ha,hp,high⟩ := h.exact hf hr read (by omega)
  exact ⟨_,_,_,h,res,tr,merge,opt,read,by omega,by omega,ha,hp,high⟩

end TrioCut
end KnuthNet
