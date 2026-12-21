import KnuthConjecture.Network.Carry

set_option autoImplicit false

/-! # Truth tables for the two corrected operands -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


variable {T' : Box} {P' : Settings} {r' s' δ θ : Bool} {L' R' : Bool → Bool}

namespace Carry
variable (h : Carry σ τ n a q t p b g H m f u i j A B e c T')
include h

local notation "π" => triple τ u (a i) (a j)
local notation "α" => mismatch σ π (a i)
local notation "β" => mismatch σ π (a j)
local notation "χ" => fun x => xor (t x) b


theorem left_value (hs : Follows σ.Dom n.v P' n.G)
    (hm : ∀ x, τ.Dom x → n.v x g.dst = δ)
    (hr : ∀ x, τ.Dom x → xor r' (n.v x e) = !α x) :
    ∃ L : Bool → Bool, ∀ x, σ.Dom x → ∀ v : Bits,
      (∀ l ∈ n.U, v l = n.v x l) → AtGates P' H v →
      xor r' (v e) = if xor δ (v g.dst) then L (α x) else !α x := by
  have ne : g.dst ≠ i := fun eq => h.fit.run.chain.sep (List.mem_append_left _ h.left)
    (mem_ids.mpr ⟨_,h.gate,eq⟩)
  obtain ⟨F,tab⟩ := T'.ordered P' h.prev h.raw ne
  obtain ⟨d,hd⟩ := h.primary_phase h.left
  have base' (a' : Bool) : xor r' (F δ (xor d a')) = !a' := by
    obtain ⟨x,hx,ei,_⟩ := h.face.choose_pair h.mounted.direct (h.face.sub.dom _ (base τ)) π a' false
    have tx := (h.face.dom _).mpr ⟨hx.right,hx.side.symm.trans ((h.face.dom _).mp (base τ)).2⟩
    have he := hr x tx
    rw [← h.top,hs _ (h.subG h.next) _ hx.right,tab,hm _ tx,hd _ hx.right,ei] at he
    exact he
  refine ⟨fun a => xor r' (F (!δ) (xor d a)),fun x hx v hold ev => ?_⟩
  rw [← h.top,ev _ h.next,tab,hold _ (List.mem_append_left _ h.left),hd _ hx]
  cases eq : xor δ (v g.dst)
  · rw [← bxor_false145 eq];exact base' _
  have he : v g.dst = !δ := by cases δ <;> cases hv : v g.dst <;> simp [hv] at eq ⊢
  rw [he];rfl

theorem right_side (r : Bool) :
    ∃ R : Bool → Bool, (R false = R true → OnPair H q j) ∧
      ∀ x, σ.Dom x → xor (t x) b = true → xor r (n.v x c) = R (β x) := by
  obtain ⟨d,hd⟩ := h.primary_phase h.right
  obtain ⟨l,hl⟩ := h.value.phase
  have eq (x) (hx : σ.Dom x) (hh : xor (t x) b = true) : n.v x q = xor l (!b) := by
    have e : t x = !b := by cases b <;> cases e : t x <;> simp [e] at hh ⊢
    rw [show n.v x q = xor l (t x) from hl _ hx,e]
  rcases h.arm with ⟨_,sum⟩ | ⟨C,hc,rfl,andC,cq,cj⟩
  · obtain ⟨o,ho⟩ := sum.phase
    let l' := xor r (xor o (xor (xor l (!b)) d))
    refine ⟨fun a => xor l' a,?_,fun x hx hh => ?_⟩
    · intro e;simp at e
    rw [show n.v x c = xor o (xor (n.v x q) (n.v x j)) from ho _ hx,eq x hx hh,hd _ hx]
    simp [l']
  obtain ⟨u,v,w,he⟩ := Box.and_phases (h.fit.run.sound _ hc) andC cq cj
    (h.fit.run.lin.sep h.right h.aux).symm
  have ne : C ≠ g := by rintro rfl;have := h.other.ei;rw [h.marked] at this;contradiction
  exact ⟨fun a => xor r (xor w (xor u (xor l (!b)) && xor v (xor d a))),
    fun _ => ⟨_,h.start.rest _ hc ne,andC,cq,cj⟩,fun x hx hh => by rw [he _ hx,eq x hx hh,hd _ hx]⟩

end Carry
end KnuthNet
