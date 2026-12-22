import KnuthConjecture.Network.ControlCorners
import KnuthConjecture.Network.SampleDegree

set_option autoImplicit false

/-! # The cubic face and the fourth difference -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {g : Box}

open Degree

def point (x : Bits) : Quad := (x 0,x 1,x 2,x 3)

def whole (m : Panel D s v U) := sample (m.row ∘ point) (fun _ => false)
  [unitDir 0,unitDir 1,unitDir 2,unitDir 3]

def plane (x : Bits) : Quad := (false,x 1,x 2,x 3)

def base (m : Panel D s v U) : Domain := fun x => ∃ t, x = m.row (false,t)

def face (m : Panel D s v U) := sample (m.row ∘ plane) (fun _ => false)
  [unitDir 1,unitDir 2,unitDir 3]

def inside (m : Panel D s v U) : Domain := fun x => ∃ t, x = m.row t

theorem sub (m : Panel D s v U) : ∀ x, inside m x → D x := by
  rintro _ ⟨t,rfl⟩
  exact m.valid _

theorem whole_parity (m : Panel D s v U) : Parity (inside m) (whole m) :=
  sample_parity (fun _ => ⟨_,rfl⟩)

theorem face_parity (m : Panel D s v U) : Parity D (face m) :=
  sample_parity (fun _ => m.valid _)

theorem base_parity (m : Panel D s v U) : Parity (base m) (face m) :=
  sample_parity (fun _ => ⟨_,rfl⟩)

theorem base_sub (m : Panel D s v U) : ∀ x, base m x → D x := by
  rintro _ ⟨_,rfl⟩
  exact m.valid _

theorem shift (m : Panel D s v U) (z : Bits) (hi : i ∈ U) :
    ∃ p, ∀ y, v ((m.row ∘ point) (xorDir y z)) i = xor p (v ((m.row ∘ point) y) i) := by
  obtain ⟨p,hp⟩ := m.read i hi
  have lab := m.perm.mem_iff.mpr (List.mem_map_of_mem hi)
  have lin (y : Bits) :
      m.label i (point (xorDir y z)) = xor (m.label i (point y)) (m.label i (point z)) := by
    simp only [quad,List.mem_cons,List.not_mem_nil,or_false] at lab
    rcases lab with a|a|a|a <;> rw [a] <;> rfl
  refine ⟨m.label i (point z),fun y => ?_⟩
  simp only [Function.comp_apply,hp,lin,← Bool.xor_assoc,Bool.xor_comm (m.label i (point z))]

theorem whole_test (m : Panel D s v U) : Blind (whole m) v U 4 :=
  sample_blind (Z := [unitDir 0,unitDir 1,unitDir 2,unitDir 3]) (fun z _ _ => shift m z)

theorem face_test (m : Panel D s v U) : Blind (face m) v U 3 :=
  sample_blind (Z := [unitDir 1,unitDir 2,unitDir 3]) (by
    intro z _ i hi
    let drop (x : Bits) (k : Nat) := if k = 0 then false else x k
    obtain ⟨p,hp⟩ := shift m (drop z) hi
    exact ⟨p,fun t => hp (drop t)⟩)

def solid (p : Bool) : Trio := (p,p,p)

def indicator (p : Bool) (t : Trio) : Bool := decide (t = solid p)

theorem low (t : Trio) : control true (false,t) = indicator false t := by
  rcases t with ⟨x,y,z⟩
  apply Bool.eq_iff_iff.mpr
  simp [control,W,A,B,C,X,Y,Z,indicator,solid,and_assoc]

theorem high (t : Trio) : control true (true,t) = !(indicator false t || indicator true t) := by
  have eq : agree3 (X t) (Y t) (Z t) = (indicator false t || indicator true t) := by
    rcases t with ⟨x,y,z⟩
    apply Bool.eq_iff_iff.mpr
    simp [agree3,X,Y,Z,indicator,solid]
    constructor
    · rintro ⟨rfl,rfl⟩
      cases x <;> simp
    rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp
  exact congrArg Bool.not eq

theorem flip (t : Trio) (ht : t ≠ solid true) :
    control true (false,t) ≠ control true (true,t) := by
  rw [low,high,show indicator true t = false by simp [indicator,ht],Bool.or_false]
  cases indicator false t <;> decide

/-- Each difference removes one factor of the singleton indicator. -/
theorem point_mass (u : Trio) :
    test (fun _ => false) [unitDir 1,unitDir 2,unitDir 3]
      (fun x => decide ((plane x).2 = u)) = true := by
  obtain ⟨p,q,r⟩ := u
  let atom (b : Bool) (i : Nat) (x : Bits) := decide (x i = b)
  have both (b : Bool) (i : Nat) (f : Sig) (h : ∀ x, f (xorDir x (unitDir i)) = f x) :
      delta (unitDir i) (fun x => atom b i x && f x) = f := by
    funext x
    have e : atom b i (xorDir x (unitDir i)) = !atom b i x := by
      cases b <;> simp [atom,xorDir,unitDir]
    simp only [delta,h,e,← Bool.and_xor_distrib_right]
    simp
  have as_prod : (fun x => decide ((plane x).2 = (p,q,r))) =
      fun x => atom p 1 x && (atom q 2 x && atom r 3 x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [plane,atom]
  rw [as_prod,test,both p 1 (fun x => atom q 2 x && atom r 3 x) (by
      intro x; simp [atom,xorDir,unitDir]),test,
    both q 2 (atom r 3) (by intro x; simp [atom,xorDir,unitDir])]
  have endeq := both r 3 (fun _ => true) (fun _ => rfl)
  simp only [Bool.and_true] at endeq
  rw [test,endeq]
  rfl

theorem singleton (b : Bool) :
    test (fun _ => false) [unitDir 1,unitDir 2,unitDir 3]
      (fun x => indicator b (plane x).2) = true := point_mass (solid b)

theorem derivative : delta (unitDir 0) (control true ∘ point) =
    (fun x => !indicator true (plane x).2) := by
  funext x
  have pair (t : Trio) : xor (control true (false,t)) (control true (true,t)) =
      !indicator true t := by
    by_cases h : t = solid true
    · subst t; rfl
    have e := Bool.eq_not_of_ne (flip t h)
    rw [e]
    simp [indicator,h]
  have change : point (xorDir x (unitDir 0)) = (!x 0,(plane x).2) := by
    simp [point,xorDir,unitDir,plane]
  simp only [delta,Function.comp_apply,change]
  change xor (control true (x 0,(plane x).2)) _ = _
  cases x 0
  · exact pair _
  rw [Bool.xor_comm]
  exact pair _

theorem top (m : Panel D s v U) : whole m s = true := by
  obtain ⟨p,hp⟩ := m.out
  unfold whole
  rw [sample_eval (ρ := m.row ∘ point) (f := control true ∘ point) (b := p) (fun _ => hp _) (by simp)]
  rw [test,derivative]
  exact (sample_eval (ρ := id) (Z := [unitDir 1,unitDir 2,unitDir 3])
    (b := true) (s := fun x => !indicator true (plane x).2)
    (f := fun x => indicator true (plane x).2) (fun _ => (Bool.true_xor _).symm)
    (by simp)).trans (singleton true)

theorem bottom (m : Panel D s v U) : face m s = true := by
  obtain ⟨p,hp⟩ := m.out
  unfold face
  rw [sample_eval (ρ := m.row ∘ plane) (f := control true ∘ plane) (b := p) (fun _ => hp _) (by simp)]
  have eq : control true ∘ plane = fun x => indicator false (plane x).2 :=
    funext fun _ => low _
  rw [eq]
  exact singleton false

theorem ands (m : Panel D s v U) (h : Active D s U G v o) :
    3 ≤ (G.filter Box.conj).length := by
  apply Nat.le_of_not_gt
  intro small
  have e := (whole_test m).program (whole_parity m) h.chain (h.sound.restrict (sub m))
    (h.result.restrict (sub m)) (by omega)
  exact Bool.false_ne_true (e.symm.trans (top m))

#print axioms ands

end KnuthNet.Restriction.Control
