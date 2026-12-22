import KnuthConjecture.Network.TriDeriv

set_option autoImplicit false

/-! # AND gates away from a fixed group -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {a b c : Group} {k : Int} {g : Box}

open Degree

theorem Present.member {r : Word → Bits} {x : Word → Duo} (h : Present v r a x)
    (hi : i ∈ a.names) :
    Input v r i (fun t => (x t).1) ∨ Input v r i (fun t => (x t).2) := by
  rcases List.mem_cons.mp hi with rfl|e
  · exact .inl h.1
  by_cases p : a.paired = true
  · have eq : i = a.right := by simpa [Group.rest,p] using e
    rw [eq]
    exact .inr (h.2 p)
  simp [Group.rest,p] at e

theorem Input.plane {r : Word → Bits} {f : Word → Bool} (h : Input v r i f)
    (lin : ∀ x y, f (Three.plane (xorDir x y)) =
      xor (f (Three.plane x)) (f (Three.plane y))) (z : Bits) :
    ∃ p, ∀ x, v (r (Three.plane (xorDir x z))) i = xor p (v (r (Three.plane x)) i) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨f (Three.plane z),fun x => ?_⟩
  rw [hp,hp,lin,Bool.xor_left_comm (f (Three.plane z)),Bool.xor_comm (f (Three.plane z))]

def avoids (a : Group) (g : Box) : Bool :=
  g.conj && !(a.names.contains g.a || a.names.contains g.b)

namespace Pattern

variable (h : Pattern D s v U G o a b c k)
include h

theorem shift (hi : i ∈ U) (z : Bits) :
    ∃ p, ∀ x, v (h.row (plane (xorDir x z))) i = xor p (v (h.row (plane x)) i) := by
  rcases List.mem_append.mp (h.perm.subset hi) with l|l
  · rcases List.mem_append.mp l with q|q
    · rcases h.fst.member q with e|e <;> exact e.plane (by intros; rfl) z
    rcases h.snd.member q with e|e <;> exact e.plane (by intros; rfl) z
  rcases h.thd.member l with e|e <;> exact e.plane (by intros; rfl) z

theorem away (hb : b.paired = true) :
    b.names.length + c.names.length ≤ (G.filter (avoids a)).length + 1 := by
  let ρ := h.row ∘ plane
  let E : Domain := fun x => ∃ t, x = ρ t
  have incl (x) (hx : E x) : D x := by obtain ⟨y,rfl⟩ := hx; exact h.valid _
  have par : Parity E (sample ρ (fun _ => false) (axes c)) :=
    sample_parity (fun t => ⟨t,rfl⟩)
  have blind : Blind (sample ρ (fun _ => false) (axes c)) v U (axes c).length :=
    sample_blind (fun z _ _ hi => h.shift hi z)
  have fixed (i) (hi : i ∈ a.names) : Fixed E (wire v i) := by
    rcases h.fst.member hi with ⟨p,hp⟩|⟨p,hp⟩ <;> refine ⟨xor p false,?_⟩ <;>
      rintro _ ⟨x,rfl⟩ <;> exact hp (plane x)
  have act (g) (_ : g ∈ G) (hg : g.conj = true) (no : avoids a g = false) :
      Static E v g := by
    simp [avoids,hg] at no
    by_cases h : g.a ∈ a.names
    · exact .inl (fixed _ h)
    exact .inr (fixed _ (no h))
  have len : (axes c).length = b.names.length + c.names.length := by
    cases t : c.paired <;> simp [axes,Group.names,Group.rest,t,hb]
  apply Nat.le_of_not_gt
  intro sm
  have e := blind.useful par h.chain (h.sound.restrict incl) (h.result.restrict incl)
    _ act (by omega)
  rw [sample_eval (ρ := ρ) (f := goal a b c k ∘ plane) (b := false)
    (fun t => (h.out (plane t)).trans (Bool.false_xor _).symm)
    (by simp [axes]),top a b c h.tight.1 hb] at e
  contradiction

end Pattern

end KnuthNet.Restriction.Three
