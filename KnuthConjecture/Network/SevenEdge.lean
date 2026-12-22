import KnuthConjecture.Network.SevenFixed
import KnuthConjecture.Network.SwitchBound

set_option autoImplicit false

/-! # Three accepting points with two antipodes on a face -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

open Control Degree

def spike (u : Trio) (w : Quad) : Bool :=
  if W w then agree3 (A w) (B w) (C w) else decide (w.2 = u)

theorem spike.diff (u : Trio) :
    delta (unitDir 0) (spike u ∘ point) = fun x =>
      xor (decide ((plane x).2 = u))
        (xor (indicator false (plane x).2) (indicator true (plane x).2)) := by
  have two (t : Trio) : spike u (true,t) = xor (indicator false t) (indicator true t) := by
    rcases t with ⟨x,y,z⟩
    change agree3 x y z = _
    cases x <;> simp [agree3,indicator,solid] <;> rw [Bool.eq_iff_iff] <;>
      simp [and_congr_right_iff] <;> rintro rfl <;> simp
  funext x
  have e : point (xorDir x (unitDir 0)) = (!x 0,(plane x).2) := by simp [point,plane,xorDir,unitDir]
  simp only [delta,Function.comp_apply,e]
  change xor (spike u (x 0,(plane x).2)) _ = _
  cases x 0
  · rw [Bool.not_false,two]
    rfl
  rw [Bool.xor_comm,two]
  rfl

theorem spike.degree (u : Trio) : FullDegree (spike u) quad := by
  refine ⟨point,[unitDir 0,unitDir 1,unitDir 2,unitDir 3],rfl,by simp,?_,?_⟩
  · intro a ha z _ x
    simp only [quad,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rfl
  have par : Parity (fun _ => True) (Degree.test (fun _ => false) [unitDir 1,unitDir 2,unitDir 3]) :=
    sample_parity (ρ := id) (D := fun _ => True) (x := fun _ => false)
      (Z := [unitDir 1,unitDir 2,unitDir 3]) (fun _ => trivial)
  rw [Degree.test,spike.diff,par.add,par.add,point_mass,singleton,singleton]
  rfl

theorem spike.essential (u : Trio) : Essential (spike u) quad := by
  apply Essential.cons (f := spike u) (a := W) (R := [A,B,C]) _ (fun t : Trio => (true,t))
    ⟨true,fun _ => rfl⟩ Switches.eq_ess
  by_cases h : u = solid false
  · subst u
    exact needs_control true true true Bool.false_ne_true
  apply needs_control false false false
  change decide (solid false = u) ≠ true
  simp [Ne.symm h]

theorem spike.edge (u : Trio) : Edge (spike u) quad (Control.edge false) (Control.edge true) := by
  refine ⟨Switches.side_edge.any,rfl,rfl,?_⟩
  rintro ⟨w,t⟩ fix eq
  have e : w = true := fix _ List.mem_cons_self rfl
  subst w
  exact Switches.side_edge.only _ fix eq

/-- Two antipodal points on one face and one arbitrary point on the other. -/
theorem spike.lower (u : Trio) (p q : Bool) :
    Restriction.Lower (spike u) [xor p ∘ W,xor q ∘ A,B,C] 5 := by
  have low := (spike.edge u).lower (spike.degree u) (spike.essential u) (by decide)
  have rot : quad.Perm [A,W,B,C] := .swap _ _ _
  exact (((low.perm rot).phase q).perm (.swap _ _ _)).phase p

#print axioms spike.lower

end KnuthNet.Seven
