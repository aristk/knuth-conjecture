import KnuthConjecture.Network.CarryWitness

set_option autoImplicit false

/-! # Replaying the continuation with the replacement signal -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {T' : Box} {P' : Settings} {r' s' δ θ : Bool} {L' R' : Bool → Bool}

namespace CarryCode
variable (h : CarryCode σ τ n a q t p b g H m f u i j A B e c T' P' s δ θ L' R')
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)
local notation "α" => mismatch σ π (a i)
local notation "β" => mismatch σ π (a j)
local notation "χ" => fun x => xor (t x) b

variable {X' Y' D' : Bool}


theorem rebuild (layout : Layout σ t u (a i) (a j) π s X' Y')
    (good : Replaces L' R' X' Y' D') :
    ∃ v, (∀ l ∈ n.U, wire v l = n.port l) ∧
      (∀ x, v x g.dst = xor δ (xor (t x) b && replacement D' (β x))) ∧
      Sound σ.Dom v H ∧ Same σ.Dom (target σ) (wire v n.o) := by
  let change (x : Bits) := xor δ (xor (t x) b && replacement D' (β x))
  obtain ⟨v,hv,ev⟩ := h.chain.set_gates (extend n.v g.dst change) P' σ.Dom
  have keep (l) (hl : l ∈ n.U) : wire v l = n.port l := by
    have ne : l ≠ g.dst := fun e => h.fit.run.chain.sep hl (mem_ids.mpr ⟨_,h.gate,e.symm⟩)
    rw [hv _ (List.mem_cons_of_mem _ hl)]
    funext x;simp [wire,extend,Net.port,ne]
  have atG (x) : v x g.dst = change x := by
    change wire v _ _ = _
    rw [hv _ List.mem_cons_self];simp [wire,extend]
  refine ⟨v,keep,atG,ev.sound,?_⟩
  apply h.fit.run.result.trans
  apply Same.of_eq
  intro x hx
  have agree (y) (hy : σ.Dom y) (C) (hc : C ∈ H) : Unchanged C (v x) (n.v y) := by
    intro ea eb
    rw [ev _ hc _ hx,h.follows _ (h.subG hc) _ hy,ea,eb]
  have hu (l) (hl : l ∈ n.U) : v x l = n.v x l := congrFun (keep _ hl) x
  cases tx : xor (t x) b
  · apply Eq.symm
    refine h.chain.agree_refs ?_ (agree x hx)
    intro l hl _
    rcases List.mem_cons.mp hl with rfl | hl
    · rw [atG,h.formula _ hx]
      simp [change,tx]
    exact hu _ hl
  obtain ⟨y,hf,out,hit⟩ := h.witness layout good hx tx
  have eq : v x A.dst = n.v y A.dst := by
    rw [h.eval _ hx tx _ hu (fun _ hc => ev _ hc _ hx),atG,hit]
    simp [change,tx]
  have same := h.agree h.other h.route hf hu eq (agree _ hf.right)
  exact (h.fit.run.result.symm.agree hx hf.right out).trans same.symm

end CarryCode
end KnuthNet
