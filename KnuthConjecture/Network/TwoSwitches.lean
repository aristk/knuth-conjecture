import KnuthConjecture.Network.QuintDegree

set_option autoImplicit false

/-! # Degrees of the two branches after a mixed XOR -/

namespace KnuthNet.Restriction.Switches

open KnuthMatrix KnuthChart Control Degree

def main (x : Quad) := !W x && major (!A x) (B x) (C x)

def side (x : Quad) :=
  if W x then agree3 (A x) (B x) (C x) else A x && !(B x && C x)

def two (x : Quint) := if Q x then side x.2 else main x.2

def point5 (x : Bits) : Quint := (x 4,point x)

theorem side_delta (t : Trio) :
    xor (side (false,t)) (side (true,t)) = xor (X t) (indicator false t) := by
  change xor (X t && !(Y t && Z t)) (agree3 (X t) (Y t) (Z t)) = _
  rcases t with ⟨x,y,z⟩
  cases x
  · simp [X,Y,Z,agree3,indicator,solid]
    cases y <;> simp
  simp [X,Y,Z,indicator,solid,agree3]
  cases y <;> simp

theorem side_diff : delta (unitDir 0) (side ∘ point) =
    fun x => xor (x 1) (indicator false (plane x).2) := by
  funext x
  have e : point (xorDir x (unitDir 0)) = (!x 0,(plane x).2) := by simp [point,plane,xorDir,unitDir]
  simp only [delta,Function.comp_apply,e]
  change xor (side (x 0,(plane x).2)) _ = _
  cases x 0
  · exact side_delta _
  rw [Bool.xor_comm]
  exact side_delta _

theorem main_diff : delta (unitDir 0) (main ∘ point) =
    fun x => major (!x 1) (x 2) (x 3) := by
  funext x
  simp [delta,main,point,W,A,B,C,X,Y,Z,xorDir,unitDir]
  cases x 0 <;> simp

theorem two_diff : delta (unitDir 4) (two ∘ point5) =
    fun x => xor (main (point x)) (side (point x)) := by
  funext x
  have e : point (xorDir x (unitDir 4)) = point x := by simp [point,xorDir,unitDir]
  simp only [delta,Function.comp_apply,two,point5,Q,e]
  rw [show xorDir x (unitDir 4) 4 = !(x 4) by simp [xorDir,unitDir]]
  by_cases h : x 4 = true <;> simp [h,Bool.xor_comm]

theorem odd_side :
    test (fun _ => false) [unitDir 0,unitDir 1,unitDir 2,unitDir 3] (side ∘ point) = true := by
  have par : Parity (fun _ => True) (test (fun _ => false) [unitDir 1,unitDir 2,unitDir 3]) :=
    by exact sample_parity (ρ := id) (D := fun _ => True) (x := fun _ => false) (Z := [unitDir 1,unitDir 2,unitDir 3]) (fun _ => trivial)
  rw [test,side_diff,par.add,singleton]
  have first : delta (unitDir 1) (fun x => x 1) = fun _ => true := by
    funext x; simp [delta,xorDir,unitDir]
  rw [test,first]
  rfl

theorem side_degree : FullDegree side quad := by
  refine ⟨point,[unitDir 0,unitDir 1,unitDir 2,unitDir 3],rfl,by simp,?_,?_⟩
  · intro a ha z _ x
    simp only [quad,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> rfl
  exact odd_side

theorem main_degree :
    test (fun _ => false) [unitDir 0,unitDir 1,unitDir 2,unitDir 3] (main ∘ point) = false := by
  have first : delta (unitDir 1) (fun x => major (!x 1) (x 2) (x 3)) =
      fun x => xor (x 2) (x 3) := by
    funext x
    simp [delta,xorDir,unitDir]
    cases x 1 <;> cases x 2 <;> simp [major]
  have second : delta (unitDir 2) (fun x => xor (x 2) (x 3)) = fun _ => true := by
    funext x
    simp [delta,xorDir,unitDir]
  rw [test,main_diff,test,first,test,second]
  rfl

theorem two_degree : FullDegree two quint := by
  refine ⟨point5,[unitDir 4,unitDir 0,unitDir 1,unitDir 2,unitDir 3],rfl,by simp,?_,?_⟩
  · intro a ha z _ x
    simp only [quint,pull,quad,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> rfl
  let T := [unitDir 0,unitDir 1,unitDir 2,unitDir 3]
  have par : Parity (fun _ => True) (test (fun _ => false) T) :=
    by exact sample_parity (ρ := id) (D := fun _ => True) (x := fun _ => false) (Z := T) (fun _ => trivial)
  rw [test,two_diff]
  change test _ T (fun x => xor ((main ∘ point) x) ((side ∘ point) x)) = _
  rw [par.add]
  unfold T
  rw [main_degree,Bool.false_xor]
  exact odd_side

#print axioms two_degree

end KnuthNet.Restriction.Switches
