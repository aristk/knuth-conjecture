import KnuthConjecture.Network.TrioTrials

set_option autoImplicit false

/-! # A transmitted AND input on the two sensitive assignments -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def Driven (D : Domain) (n : Net) (q e : Nat) (x : Bits) : Prop :=
  ∃ y, D y ∧ n.v x q = n.v y q ∧ n.v x e ≠ n.v y e

theorem Driven.not_blocked (h : Driven D n q g.dst x) (hx : D x)
    (hb : Fixed (fun x => D x ∧ n.v x q = b) (wire n.v g.dst)) : n.v x q ≠ b := by
  obtain ⟨_,hy,eq,ne⟩ := h
  exact fun e => ne (hb.eq ⟨hx,e⟩ ⟨hy,eq.symm.trans e⟩)

theorem ArmSource.quiet (h : ArmSource n q i e) (run : Runs D s n) (ne : q ≠ i)
    (hx : D x) (hy : D y) (eq : n.v x q = n.v y q) (ei : n.v x i = n.v y i) :
    n.v x e = n.v y e := by
  rcases h with rfl | mix
  · exact ei
  rcases Mixer.options (Or.symm mix) run ne with ⟨g,hg,rfl,hc,gq,gi⟩ | he
  · obtain ⟨_,_,_,hp⟩ := Box.and_phases (run.sound _ hg) hc gq gi ne
    rw [hp x hx,hp y hy,eq,ei]
  exact he.agree hx hy (by rw [eq,ei])

theorem ArmSource.direct (h : ArmSource n q i e) (run : Runs D s n) (ne : q ≠ i)
    (hx : D x) (hy : D y) (eq : n.v x q ≠ n.v y q) (ei : n.v x i = n.v y i)
    (ee : n.v x e = n.v y e) (dx : Driven D n q e x) (dy : Driven D n q e y) : e = i := by
  rcases h with rfl | mix
  · rfl
  rcases Mixer.options (Or.symm mix) run ne with ⟨g,hg,rfl,hc,gq,gi⟩ | he
  · obtain ⟨b,hb⟩ := Box.blocked_value (run.sound _ hg) hc gq
    exact (eq ((Bool.eq_not_of_ne (dx.not_blocked hx hb)).trans
      (Bool.eq_not_of_ne (dy.not_blocked hy hb)).symm)).elim
  have hh := he.symm.agree hx hy ee
  rw [ei] at hh
  exact (eq (Bool.xor_left_inj.mp hh)).elim

namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem trial_change (hm : Mounted ρ l a w y₁ y₂)
    (hg : g ∈ k.G) (gy : g.reads y₁) (test : PairTrial τ w (a y₁) (a y₂) x)
    (hs : ArmSource m u y₂ c) :
    ∃ z, τ.Dom z ∧ m.v x u = m.v z u ∧ m.v x c = m.v z c ∧ m.v x g.dst ≠ m.v z g.dst := by
  obtain ⟨z,hz,nz,rest⟩ := test.left
  have hx := test.dom
  have hh := h.mount hm
  have old {v} (hv : v ∈ k.X) : v ∈ n.X := h.res.inputs ▸ (h.trace.marked_off hv).1
  have change (v) (hv : v ∈ n.X) (ne : v ≠ y₁) : m.v x v = m.v z v := by
    have neq : a v ≠ w := fun e => h.unread hm (List.mem_map.mpr ⟨_,hv,e⟩)
    have diff : a v ≠ a y₁ := fun e => ne (h.reads.injective h.opt
      (nonconstant h.inst (by have := h.big;omega)) hv (old hh.left) e)
    exact (h.res.reads _ (h.res.inputs.symm ▸ hv)).2.agree hx hz
      (rest _ (h.face.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hv))) neq diff)
  have off : u ≠ y₁ := fun e => (h.trace.marked_off hh.left).2 (by simp [e])
  have off' : u ≠ y₂ := fun e => (h.trace.marked_off hh.right).2 (by simp [e])
  have qu := change _ h.third off
  have yy : y₂ ≠ y₁ := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e.symm)
  exact ⟨z,hz,qu,hs.quiet h.res.run off' hx hz qu (change _ (old hh.right) yy),
    h.trace.routed_change h.res.run h.different h.zero hh.left hh.first hg gy hx hz qu
      (fun _ hv => change _ (old hv)) nz⟩

end TrioProjection
end KnuthNet
