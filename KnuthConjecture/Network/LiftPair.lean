import KnuthConjecture.Network.Channel

set_option autoImplicit false

/-! # Two active inputs of a projected triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

/-- Only marked controls on a transmission to i have to be private. -/
def PrivateControls (n : Net) (f : Wiring) (i : Nat) : Prop :=
  ∀ A ∈ n.G, f A.dst = some i → ∀ B ∈ n.G, A.reads B.dst → f B.dst = none →
    (refs n.G n.o).count B.dst ≤ 1

theorem private_controls (hz : bonus f n.G n.o = 0) : PrivateControls n f i := by
  intro _ _ _ B hb _ ef
  have := bonus.branch (mem_ids.mpr ⟨_,hb,rfl⟩) ef n.o
  omega

def Exposes (σ τ : State145) (n : Net) (e c u i j : Nat) (x : Bits) : Prop :=
  ∀ v, σ.Dom v → signBit σ v i = signBit σ v u → signBit σ v j = signBit σ v u →
    ∃ z, Shift τ z ∧ Steady σ n z e ∧ Steady σ n z c ∧
      target σ (xorDir v z) ≠ target σ (xorDir (xorDir v z) x)

structure LiftPair (σ τ : State145) (n : Net) (a : Nat → Nat) (m : Net) (d : Nat → Nat)
    (f : Wiring) (u i j : Nat) (x y : Bits) (g : Box) (e c : Nat) : Prop
    extends Shadow σ τ n a m d f where
  mounted : Mounted τ m d u i j
  name₁ : d i = a i
  name₂ : d j = a j
  gate : g ∈ n.G
  conj : g.conj = true
  ge : g.reads e
  gc : g.reads c
  ei : f e = some i
  cj : f c = some j
  unread : u ∉ n.X.map a
  mobile : Mobile σ (fun _ => false) u (a i) (a j)
  first : Motion σ (fun _ => false) (a i) u x
  second : Motion σ (fun _ => false) (a j) u y
  private₁ : PrivateControls n f i
  private₂ : PrivateControls n f j
  fixed_right : Steady σ n x c
  fixed_left : Steady σ n y e
  one : Channel σ n f x i g
  two : Channel σ n f y j g
  see₁ : Exposes σ τ n e c u (a i) (a j) x
  see₂ : Exposes σ τ n c e u (a j) (a i) y

namespace LiftPair
variable (h : LiftPair σ τ n a m d f u i j x y g e c)
include h

theorem swap : LiftPair σ τ n a m d f u j i y x g c e :=
  ⟨h.toShadow,h.mounted.swap,h.name₂,h.name₁,h.gate,h.conj,h.gc,h.ge,h.cj,h.ei,
    h.unread,h.mobile.swap,h.second,h.first,h.private₂,h.private₁,h.fixed_left,h.fixed_right,h.two,h.one,h.see₂,h.see₁⟩

theorem input : i ∈ n.X := h.inputs h.mounted.left

theorem ne : i ≠ j := fun r => h.mobile.distinct.2.2 (congrArg a r)

theorem sep : e ≠ c := by
  intro eq
  have he := h.ei
  rw [eq,h.cj] at he
  exact h.ne (Option.some.inj he.symm)

theorem operand : e ∈ n.P ++ ids n.G :=
  h.fit.run.chain.on_ports.cover _ (h.ge.refs h.gate _)

theorem changes (hv : σ.Dom z) (hi : signBit σ z (a i) = signBit σ z u)
    (hj : signBit σ z (a j) = signBit σ z u) : n.v z g.dst ≠ n.v (xorDir z x) g.dst := by
  obtain ⟨w,hw,wi,wj,ne⟩ := h.see₁ _ hv hi hj
  have hl := hw.lift h.sub
  have keep (v) (ha : σ.Dom v) : n.v v g.dst = n.v (xorDir v w) g.dst := by
    obtain ⟨s,t,b,eq⟩ := Box.and_phases (h.fit.run.sound _ h.gate) h.conj h.ge h.gc h.sep
    rw [eq _ ha,eq _ (dom_translate ha hl),wi _ ha,wj _ ha]
  have change := h.one.change h.fit.run h.first.shift (dom_translate hv hl) ne
  have comm : xorDir (xorDir z w) x = xorDir (xorDir z x) w := by
    funext l
    exact Bool.xor_right_comm _ _ _
  rw [comm,← keep _ hv,← keep _ (dom_translate hv h.first.shift)] at change
  exact change

theorem varies (hv : σ.Dom z) (hi : signBit σ z (a i) = signBit σ z u)
    (hj : signBit σ z (a j) = signBit σ z u) : n.v z e ≠ n.v (xorDir z x) e := by
  intro eq
  apply h.changes hv hi hj
  obtain ⟨s,t,b,hs⟩ := Box.and_phases (h.fit.run.sound _ h.gate) h.conj h.ge h.gc h.sep
  rw [hs _ hv,hs _ (dom_translate hv h.first.shift),eq,h.fixed_right _ hv]

theorem fixed (hs : EqualTriple σ ρ W u (a i) (a j)) : Fixed ρ.Dom (n.port c) := by
  obtain ⟨s,t,b,eq⟩ := Box.and_phases (h.fit.run.sound _ h.gate) h.conj h.ge h.gc h.sep
  refine ⟨!t,?_⟩
  intro v hv
  obtain ⟨ha,hi,hj⟩ := (hs.dom _).mp hv
  have hh := h.changes ha hi hj
  rw [eq _ ha,eq _ (dom_translate ha h.first.shift),h.fixed_right _ ha] at hh
  change n.v v c = _
  rw [h.fixed_right _ ha]
  apply Bool.eq_not_of_ne
  intro en
  rw [← en,Bool.xor_self,Bool.and_false,Bool.and_false] at hh
  contradiction

end LiftPair
end KnuthNet
