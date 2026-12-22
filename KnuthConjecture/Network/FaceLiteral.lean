import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.ThreeSigns

set_option autoImplicit false

/-! # The enabling phase of each projected arm -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem MainCase.many_signs (h : MainCase σ n a) : 3 < σ.Re.length := by
  have : σ.Fp.length ≤ σ.Re.length := Nat.le_trans h.span.length h.read_count
  have := h.six
  omega

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)

theorem exterior (hf : F x y) (l : Nat) (hl : l ∈ m.X) (ni : l ≠ i) (nj : l ≠ j) :
    n.v x l = n.v y l := by
  have nc := nonconstant h.inst (by have := h.big;omega)
  have old := h.inputs hl
  have ne : a l ∉ [u,a i,a j] := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    exact not_or.mpr ⟨fun eq => h.mounted.unread (List.mem_map.mpr ⟨_,hl,eq⟩),
      not_or.mpr ⟨fun eq => ni (h.reads.injective h.opt nc old h.left eq),
        fun eq => nj (h.reads.injective h.opt nc old h.right eq)⟩⟩
  exact (h.reads _ old).2.agree hf.left hf.right
    (hf.rest _ (h.read_real (List.mem_map_of_mem old)) ne)

theorem on_face (hx : τ.Dom x) (hy : τ.Dom y) (hf : F x y) (he : n.v x A.dst = n.v y A.dst) :
    target σ x = target σ y := by
  obtain ⟨nr,si⟩ := h.reader
  obtain ⟨ns,sj⟩ := Net.private_reader h.mounted.right h.mounted.second h.new h.bj
  have eq : m.v x B.dst = m.v y B.dst := by rw [h.value',← (Box.of_image h.image).2.2.1];exact he
  apply (sub_target h.fit.inst h.face.sub).symm.agree hx hy
  refine h.run.observe (fun l => l = i ∨ l = j) ?_ hx hy ?_ ?_ (not_or.mpr ⟨si.out.symm,sj.out.symm⟩)
  · rintro L hl r hr (rfl | rfl)
    · exact (nr (List.mem_flatten.mpr ⟨_,hl,hr⟩)).elim
    exact (ns (List.mem_flatten.mpr ⟨_,hl,hr⟩)).elim
  · intro l hl hn
    rw [h.value']
    exact h.exterior hf l hl (not_or.mp hn).1 (not_or.mp hn).2
  rintro T ht _ r hr (rfl | rfl)
  · rw [si.only _ ht hr];exact eq
  rw [sj.only _ ht hr];exact eq

theorem passes : ¬Fixed (fun v => τ.Dom v ∧ signBit σ v (a i) = π) (n.port A.dst) := by
  intro fix
  obtain ⟨v,hv,side,test⟩ := h.face.sensitive_three h.mounted.direct.rel h.many_signs false
  have ex (b' : Bool) : ∃ x, F v x ∧ τ.Dom x ∧ signBit σ x (a i) = π ∧
      Selected σ π false (a i) (a j) x = !b' := by
    obtain ⟨x,hx,ei,ej⟩ := h.face.choose_pair h.mounted.direct hv π false b'
    refine ⟨_,hx,(h.face.dom _).mpr ⟨hx.right,hx.side.symm.trans (bxor_false145 side)⟩,
      bxor_false145 ei,?_⟩
    rw [Selected,ei,ej]
    cases b' <;> rfl
  obtain ⟨x,hx,tx,xi,sx⟩ := ex false
  obtain ⟨y,hy,ty,yi,sy⟩ := ex true
  have he := test _ _ hx hy (h.on_face tx ty (hx.symm.trans hy) (fix.eq ⟨tx,xi⟩ ⟨ty,yi⟩))
  rw [sx,sy] at he
  contradiction

theorem literal {r s : Bool}
    (out : Same σ.Dom (n.port A.dst) (fun v => xor r (n.v v e) && xor s (n.v v c))) :
    ∀ x, τ.Dom x → xor r (n.v x e) = !mismatch σ π (a i) x := by
  obtain ⟨l,hl⟩ := (h.routed e (h.ae.refs h.old _) i h.ei).phase
  obtain ⟨d,hd⟩ := h.reads.phase_sign h.left
  have form (x) (hx : τ.Dom x) :
      xor r (n.v x e) = xor r (xor l (xor d (signBit σ x (a i)))) := by
    rw [show n.v x e = xor l (n.v x i) from hl x hx,hd x (h.face.sub.dom _ hx)]
  have en : xor r (xor l (xor d π)) = true := by
    cases hn : xor r (xor l (xor d π)) <;> try rfl
    exfalso
    apply h.passes
    apply (out.restrict (fun _ hx => h.face.sub.dom _ hx.1)).fixed
    refine ⟨false,fun x hx => ?_⟩
    simp only [form x hx.1,hx.2,hn,Bool.false_and]
  intro x hx
  rw [form x hx,mismatch]
  have eq (r l d p a : Bool) (he : xor r (xor l (xor d p)) = true) :
      xor r (xor l (xor d a)) = !xor a p := by
    rw [← Bool.xor_assoc, ← Bool.xor_assoc] at he ⊢
    rw [Bool.xor_comm _ p] at he
    rw [← (xor_move _ _ _).mp he.symm]
    simp [Bool.xor_comm]
  exact eq _ _ _ _ _ en

end Inlet
end KnuthNet
