import KnuthConjecture.Network.StageTrace

set_option autoImplicit false

/-! # Exact auxiliary blocks preserve the complementing shift -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure ExactStop (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) : Prop
    extends Stop σ τ n a q t p b g H m f where
  fee : phi11 τ = (m.price : Int) + 6
  high : 16 ≤ phi11 τ
  optimal : Opt τ.Dom (target τ) (Input τ) m
  balanced : Balanced τ
  live : Live H n.o
  stage : ∃ k, Stage σ n q g H k ∧ InputTrace τ.Dom (target τ) k m [q,g.dst] f

def Resolved (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (g : Box) : Prop :=
  ∃ τ t p b H m f, ExactStop σ τ n a q t p b g H m f

def EvenPort (σ : State145) (n : Net) (q : Nat) : Prop :=
  ∃ z, Shift σ z ∧ (∀ i ∈ σ.Re, z i = true) ∧ Steady σ n z q

theorem Resolved.even (h : Resolved σ n a q g) : Balanced σ ∧ EvenPort σ n q := by
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h
  obtain ⟨z,hz,ho⟩ := balanced_flip he.face.sub.inst he.balanced
  refine ⟨he.face.lift_balance he.balanced,z,Shift.lift hz he.face.sub.dom,
    fun _ e => ho _ (he.face.perm.mem_iff.mp e),fun x hx => ?_⟩
  apply he.value.agree hx (dom_translate hx (Shift.lift hz he.face.sub.dom))
  rw [he.linear.map_xor,he.face.zero hz,Bool.xor_false]

namespace Stop
variable (h : Stop σ τ n a q t p b g H m f)
include h

theorem reads_after : Reads τ m a := by
  intro l hl
  have old := h.inputs hl
  rw [Net.port,h.value']
  exact ⟨h.face.clean.normal.realSub _ (h.face.perm.mem_iff.mp
    (h.read_real (List.mem_map_of_mem old))),(h.reads _ old).2.restrict h.face.sub.dom⟩

end Stop

namespace BlockSide
variable (h : BlockSide σ τ n a q t p b g)
include h

theorem five {d : Nat} (after : AfterGate σ n a g H L) (st : Stage σ n q g H k)
    (earn : Earns n k q d) : d ≤ 5 := by
  obtain ⟨_,_,tr⟩ := h.trace after st
  obtain ⟨he,hl⟩ := h.price_trace st earn tr
  have := List.count_pos_iff.mpr after.used
  omega

theorem tight (stp : Stop σ τ n a q t p b g H m f)
    (live : Live H n.o) (st : Stage σ n q g H k)
    (tr : InputTrace τ.Dom (target τ) k m [q,g.dst] f)
    (first : ¬Balanced σ → FirstAnd n g) (price : m.price + 6 ≤ n.price) :
    ExactStop σ τ n a q t p b g H m f := by
  have high := h.large'
  have := h.fee
  have := h.price
  have dim : τ.Fp.length < σ.Fp.length := by have := h.face.rank;omega
  obtain ⟨fee,opt⟩ := h.on_shadow h.face.sub h.face.clean (by omega) dim (by omega)
    stp.run stp.value' stp.inputs (by omega)
  obtain ⟨ha,hp⟩ := h.below.on_optimal h.face.clean (by omega) dim opt stp.reads_after fee (.inl high)
  exact ⟨stp,fee,high,opt,stp.exact first ha hp,live,k,st,tr⟩

theorem exact (first : ¬Balanced σ → FirstAnd n g)
    (after : AfterGate σ n a g H L) (st : Stage σ n q g H k)
    (earn : Earns n k q 5) (hl : L.length ≤ 1) :
    ∃ m f, InputTrace τ.Dom (target τ) k m [q,g.dst] f ∧ ExactStop σ τ n a q t p b g H m f := by
  obtain ⟨m,f,tr⟩ := h.trace after st
  obtain ⟨he,le⟩ := h.price_trace st earn tr
  have := List.count_pos_iff.mpr after.used
  exact ⟨_,_,tr,h.tight (h.stop after st tr hl (by omega) (by omega)) after.live st tr first (by omega)⟩

theorem resolve (first : ¬Balanced σ → FirstAnd n g)
    (after : AfterGate σ n a g H L) (st : Stage σ n q g H k)
    (earn : Earns n k q (4 + L.length)) (enough : Earns n k q 5) :
    Resolved σ n a q g := by
  have := h.five after st earn
  obtain ⟨_,_,_,he⟩ := h.exact first after st enough (by omega)
  exact ⟨_,_,_,_,_,_,_,he⟩

theorem direct (first : ¬Balanced σ → FirstAnd n g)
    (pv : PivotRow n q r) (hw : 5 ≤ saving n q r) : Resolved σ n a q g := by
  obtain ⟨H,L,ha⟩ := h.after_gate h.gate h.conj
  have := ha.staged_price pv h.arg
  exact h.resolve first ha (ha.staged pv) (by unfold Earns;omega) (by unfold Earns;omega)

end BlockSide
#print axioms BlockSide.direct
end KnuthNet
