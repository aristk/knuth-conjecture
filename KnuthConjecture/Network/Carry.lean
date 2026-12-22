import KnuthConjecture.Network.BeforeStop

set_option autoImplicit false

/-! # A continuation and a separate correction at a common gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {T' : Box} {P' : Settings} {r' s' δ θ : Bool} {L' R' : Bool → Bool}

structure Carry (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring)
    (u i j : Nat) (A B : Box) (e c : Nat) (T : Box) : Prop
    extends Inlet σ τ n a q t p b g H m f u i j A B e where
  other : Inlet σ τ n a q t p b g H m f u j i A B c
  start : FullStop n g H
  route : Continuation g H f i
  next : T ∈ H
  top : T.dst = e
  prev : T.reads g.dst
  raw : T.reads i
  arm : SideArm σ n q j c

def AtGates (P : Settings) (H : Program) (v : Bits) : Prop :=
  ∀ C ∈ H, v C.dst = C.evalAt P (v C.a) (v C.b)

def OnPair (H : Program) (q j : Nat) : Prop :=
  ∃ C ∈ H, C.conj = true ∧ C.reads q ∧ C.reads j

theorem Same.const_phase (h : Same D s t) (b : Bool) : Same D s (fun x => Bool.xor (t x) b) :=
  h.trans (Same.of_phase (b := b) fun x _ => by change t x = Bool.xor b (Bool.xor (t x) b);cases b <;> cases t x <;> rfl)

namespace Carry
variable (h : Carry σ τ n a q t p b g H m f u i j A B e c T')
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)
local notation "α" => mismatch σ π (a i)
local notation "β" => mismatch σ π (a j)
local notation "χ" => fun x => xor (t x) b

theorem primary_phase (hi : w ∈ n.X) : ∃ r : Bool, ∀ x, σ.Dom x →
    n.v x w = xor r (mismatch σ π (a w) x) := by
  obtain ⟨r,hr⟩ := h.reads.phase_sign hi
  exact ⟨xor r π,fun x hx => by rw [hr x hx,mismatch,xor_exchange,Bool.xor_self,Bool.xor_false]⟩

theorem partner : ∃ s δ, (∃ w, g.reads w ∧ w ≠ q ∧ Same σ.Dom s (n.port w)) ∧
    ∀ x, σ.Dom x → n.v x g.dst = xor δ (xor (t x) b && s x) := by
  obtain ⟨w,gw,wn⟩ := h.arg.other (h.opt.different
    (nonconstant h.inst (by have := h.big;omega)) _ h.gate)
  obtain ⟨d,r,l,he⟩ := Box.and_phases (h.fit.run.sound _ h.gate) h.conj h.arg gw wn.symm
  obtain ⟨o,ho⟩ := h.value.phase
  have act : xor d (xor o b) = false := by
    cases ea : xor d (xor o b) <;> try rfl
    exfalso
    obtain ⟨x,y,hx,hy,tx,ty,ne⟩ := h.variation
    have e : xor d (xor o (!b)) = false := by simp [ea]
    apply ne
    rw [he _ hx,he _ hy,show n.v x q = xor o (t x) from ho _ hx,
      show n.v y q = xor o (t y) from ho _ hy,tx,ty,e]
    simp
  refine ⟨fun x => xor r (n.v x w),l,⟨_,gw,wn,
    Same.of_phase (b := r) fun _ _ => rfl⟩,fun x hx => ?_⟩
  have id (d o b x : Bool) (h : xor d (xor o b) = false) :
      xor d (xor o x) = xor x b := by
    rw [← Bool.xor_assoc] at h ⊢
    rw [bxor_false145 h,Bool.xor_comm]
  rw [he _ hx,show n.v x q = xor o (t x) from ho _ hx,id d o b _ act]

theorem right_value (hs : Follows σ.Dom n.v P' n.G) (hx : σ.Dom x)
    (hold : ∀ l ∈ n.U, y l = n.v x l) (ev : AtGates P' H y) : y c = n.v x c := by
  rcases h.arm with ⟨hc,_⟩ | ⟨C,hc,rfl,_,cq,cj⟩
  · exact hold _ (List.mem_append_right _ hc)
  have ne : C ≠ g := by rintro rfl;have := h.other.ei;rw [h.marked] at this;contradiction
  rw [ev _ (h.start.rest _ hc ne),hs _ hc _ hx]
  have hj : j ∈ n.U := List.mem_append_left _ h.right
  have hq : q ∈ n.U := List.mem_append_right _ h.aux
  rcases Box.inputs cj cq (h.fit.run.lin.sep h.right h.aux) with ⟨ea,eb⟩ | ⟨ea,eb⟩ <;>
    rw [ea,eb,hold _ hj,hold _ hq]

end Carry
end KnuthNet
