import KnuthConjecture.Network.AgreementRun

set_option autoImplicit false

/-! # Equality on an arbitrary number of independent inputs

Up to phases, let the two accepting assignments be opposite.
The circuit needs at least twice as many gates as inputs minus
three. Every optimum uses at least one XOR per input after the first. -/

namespace KnuthNet.Agreement

open KnuthMatrix

variable {D : Domain} {x y : Bits} {v : Values} {G : Program} {U : List Nat}
    {o : Nat} {s : Sig}

structure Corners (D : Domain) (s : Sig) (v : Values) (U : List Nat) (x y : Bits) (f : Sig) : Prop where
  left : D x
  right : D y
  accepts : s y = s x
  change : ∀ i ∈ U, moves x y v i = true
  inputs : ∀ z, f z = false → ∃ u, D u ∧ (∀ i ∈ U, Follow x y v z u i) ∧ (s u = s x → u = x ∨ u = y)

theorem rigid_of {f : Sig} (left : D x) (right : D y) (accepts : s y = s x)
    (inputs : ∀ z, f z = false → ∃ u, D u ∧ (∀ i ∈ U, Follow x y v z u i) ∧ (s u = s x → u = x ∨ u = y))
    (ch : Chain U G o)
    (ans : Same D s (wire v o)) {C : List Rule} (ev : Realizes D x y v U G C) :
    ∀ z, Holds C z → f z = false → ∀ i ∈ (U ++ ids G).filter (moves x y v),
      ∀ j ∈ (U ++ ids G).filter (moves x y v), z i = z j := by
  intro z hz good i mi j mj
  obtain ⟨u,hu,inp,e⟩ := inputs z good
  have all := ev _ hz _ hu inp
  have out := all o (ch.cover _ (answer_ref _ _))
  have ok : s u = s x := by
    have := ans.symm.agree right left accepts
    apply ans.agree hu left
    unfold Follow at out
    rw [show wire v o u = _ from out]
    cases z o
    · rfl
    exact this
  have select (k) (m : k ∈ (U ++ ids G).filter (moves x y v)) (p)
      (hp : u = side x y p) : z k = p := by
    obtain ⟨mem,chg⟩ := List.mem_filter.mp m
    have d := all k mem
    unfold Follow at d
    rw [hp] at d
    have r := signed chg (z k) false
    rw [← d,signed chg] at r
    exact (Bool.xor_right_inj.mp r).symm
  obtain ⟨p,hp⟩ : ∃ p, u = side x y p := (e ok).elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
  exact (select _ mi _ hp).trans (select _ mj _ hp).symm

theorem Corners.rigid {f : Sig} (h : Corners D s v U x y f) (ch : Chain U G o)
    (ans : Same D s (wire v o)) {C : List Rule} (ev : Realizes D x y v U G C) :
    ∀ z, Holds C z → f z = false → ∀ i ∈ (U ++ ids G).filter (moves x y v),
      ∀ j ∈ (U ++ ids G).filter (moves x y v), z i = z j :=
  rigid_of h.left h.right h.accepts h.inputs ch ans ev

theorem Corners.cost (h : Corners D s v U x y (fun _ => false)) (ch : Chain U G o)
    (nd : U.Nodup) (live : Live G o) (snd : Sound D v G) (ans : Same D s (wire v o)) :
    2 * U.length ≤ G.length + 3 ∧
    (G.length + 3 ≤ 2 * U.length → U.length ≤ (G.filter (fun g => !g.conj)).length + 1) := by
  obtain ⟨C,ev,l,u,_,_⟩ := system ch nd live snd h.left h.right
  have prop : Rigid C ((U ++ ids G).filter (moves x y v)) :=
    fun z hz => h.rigid ch ans ev z hz rfl
  obtain ⟨small,sharp⟩ := prop.cost ((ch.names nd).filter _)
  rw [List.filter_append,List.length_append,List.filter_eq_self.mpr h.change] at small sharp
  exact ⟨by omega,fun he => by have := sharp (by omega);omega⟩

#print axioms Corners.cost

end KnuthNet.Agreement
