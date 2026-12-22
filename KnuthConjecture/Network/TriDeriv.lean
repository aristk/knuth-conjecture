import KnuthConjecture.Network.TriAngle
import KnuthConjecture.Network.SampleDegree
import KnuthConjecture.Network.UsefulAnd

set_option autoImplicit false

/-! # Fixing a group gives a function of full degree -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

open Degree

def plane (x : Bits) : Word := ((false,false),(x 0,x 1),(x 2,x 3))

def axes (c : Group) : List Bits :=
  [unitDir 0,unitDir 1,unitDir 2] ++ if c.paired then [unitDir 3] else []

def eqBit (p t u e : Bool) := (xor p (t && u) == e)

theorem switch (p t u e : Bool) : xor (eqBit p t u e) (eqBit p (!t) u e) = u := by
  have cmp (x : Bool) : (x == e) = !(xor x e) := by cases e <;> simp
  unfold eqBit
  rw [cmp,cmp,Bool.not_xor,Bool.xor_not,Bool.not_not,xor_exchange,
    Bool.xor_self,Bool.xor_false,xor_exchange,Bool.xor_self,Bool.false_xor,
    ← Bool.and_xor_distrib_right,Bool.xor_not_self,Bool.true_and]

theorem fixed_answer (e x y : Bool) :
    agree3 e x y = ((x == e) && (y == e)) := by
  rw [Bool.eq_iff_iff]
  simp [agree3]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm.trans h.1.symm⟩,
    fun h => ⟨h.1.symm,h.1.trans h.2.symm⟩⟩

def tail (a c : Group) (x : Bits) :=
  eqBit c.phase (x 2) (if c.paired then x 3 else true) a.phase

theorem pair_delta (a b c : Group) {k : Int} (bal : k % 3 = 0) (hb : b.paired = true) :
    delta (unitDir 0) (goal a b c k ∘ plane) = fun x => x 1 && tail a c x := by
  funext x
  have eq (z : Bits) : goal a b c k (plane z) =
      (eqBit b.phase (z 0) (z 1) a.phase && tail a c z) := by
    simp [goal,answer.eq bal,fixed_answer,plane,A,B,C,Group.value,eqBit,tail,hb]
  have same : tail a c (xorDir x (unitDir 0)) = tail a c x := by
    simp [tail,xorDir,unitDir]
  simp only [delta,Function.comp_apply,eq,same,← Bool.and_xor_distrib_right]
  simp [xorDir,unitDir,switch]

theorem top (a b c : Group) {k : Int} (bal : k % 3 = 0) (hb : b.paired = true) :
    test (fun _ => false) (axes c) (goal a b c k ∘ plane) = true := by
  have d : delta (unitDir 1) (fun x => x 1 && tail a c x) = tail a c := by
    funext x
    have same : tail a c (xorDir x (unitDir 1)) = tail a c x := by
      simp [tail,xorDir,unitDir]
    simp [delta,same,← Bool.and_xor_distrib_right,xorDir,unitDir]
  have e : delta (unitDir 2) (tail a c) = fun x => if c.paired then x 3 else true := by
    funext x
    simp [delta,tail,xorDir,unitDir,switch]
  simp only [axes,List.cons_append,List.nil_append,test,pair_delta a b c bal hb,d,e]
  cases t : c.paired <;> simp [test,delta,xorDir,unitDir]

end KnuthNet.Restriction.Three
