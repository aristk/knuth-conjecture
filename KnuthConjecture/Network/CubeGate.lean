import KnuthConjecture.Network.ControlDegree
import KnuthConjecture.Network.Independent

set_option autoImplicit false

/-! # Restricting a circuit to four independent signs -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open KnuthMenu

variable {α : Type} {L : List (α → Bool)} {f : α → Bool}

def Direct (h : Sig) :=
  ∃ w : Wire, wireRefOk 0 w ∧ Same (fun _ => True) (loaded [] w) h

theorem Direct.phase {h : Sig} (d : Direct h) (p : Bool) : Direct (fun x => xor p (h x)) := by
  obtain ⟨w,ok,same⟩ := d
  exact ⟨w,ok,same.trans (Same.of_phase (b := p) (by intro x _;simp))⟩

theorem Direct.bit (i : Nat) : Direct (fun x => x i) :=
  ⟨.inp i,trivial,Same.refl _ _⟩

theorem Direct.const (b : Bool) : Direct (fun _ => b) :=
  ⟨.const b,trivial,Same.refl _ _⟩

theorem Lower.modulo {n r : Nat} (h : KLower n) (large : 1 < knuthK n r)
    (t : Bits → α) (direct : ∀ a ∈ L, Direct (a ∘ t))
    (eq : ∀ x, f (t x) = MOD 3 r n x) (chg : Changes f) : Lower f L (knuthK n r) := by
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  let e := m.row ∘ t
  have sub (x) : D (e x) := m.valid _
  obtain ⟨p,hp⟩ := m.out
  let target (x : Bits) := xor p (s x)
  have he (x) : target (e x) = MOD 3 r n x := by simp [target,e,hp,eq]
  have result : Same D target (wire v o) :=
    (Same.of_phase (b := p) (g := s) (fun _ _ => rfl)).trans ans
  have start (i) (hi : i ∈ U) : Direct (wire v i ∘ e) := by
    obtain ⟨q,hq⟩ := m.read i hi
    have d := direct _ (m.perm.mem_iff.mpr (List.mem_map_of_mem hi))
    have same : wire v i ∘ e = fun x => xor q ((m.label i ∘ t) x) := funext fun _ => hq _
    rw [same]
    exact d.phase q
  obtain ⟨H,j,c,ok,res,live,_,le⟩ := ch.trim_live snd result (fun h =>
    m.varies chg ((Same.of_phase (b := p) (f := target) (g := s)
      (fun _ _ => rfl)).symm.fixed h))
  by_cases nil : H = []
  · subst H
    obtain ⟨w,hw,sw⟩ := start j c
    obtain ⟨b,hb⟩ := ((res.pull sub).trans sw.symm).phase
    let d : Circuit := [⟨.xorLike b,w,.const false⟩]
    have wf : WFFrom 0 d := ⟨hw,trivial,trivial⟩
    have small := h r d wf (fun x => by
      rw [← he,show target (e x) = _ from hb x trivial]
      change xor (xor (loaded [] w x) false) b = _
      rw [Bool.xor_false,Bool.xor_comm])
    exact (Nat.not_le_of_lt large small).elim
  obtain ⟨d,wf,len,out⟩ := c.compile live nil ok res sub (c := []) trivial start
  have low := h r d wf (fun x => (out x).trans (he x))
  rw [len,List.length_nil,Nat.zero_add] at low
  exact Nat.le_trans low le

def fourIndex (c : Bool) : Nat := if c then 1 else 2

theorem four_eq (c) (x : Bits) :
    sumTest c quad (Control.point x) = MOD 3 (fourIndex c) 4 x := by
  have count : ones quad (Control.point x) = popcountBelow 4 x := by
    unfold ones popcountBelow
    rw [← List.countP_eq_length_filter,show List.range 4 = [0,1,2,3] from rfl]
    simp only [quad,List.countP_cons,List.countP_nil,W,A,B,C,X,Y,Z,Control.point]
    rfl
  rw [Bool.eq_iff_iff,sumTest,MOD,decide_eq_true_iff,decide_eq_true_iff,ones.sum,count]
  have len : quad.length = 4 := rfl
  rw [len]
  cases c <;> simp [fourIndex] <;> omega

theorem four_change (c) : Changes (sumTest c quad) := by
  refine ⟨(false,false,false,false),(true,!c,false,false),?_⟩
  cases c <;> exact Bool.false_ne_true

theorem projected_four {L : List (Quad → Bool)} (c : Bool)
    (dirs : ∀ a ∈ L, Direct (a ∘ Control.point)) :
    Lower (sumTest c quad) L (if c then 7 else 6) := by
  have eq : (if c then 7 else 6) = knuthK 4 (fourIndex c) := by cases c <;> rfl
  rw [eq]
  exact Lower.modulo kLower_four (by cases c <;> decide) _ dirs (four_eq c) (four_change c)

#print axioms projected_four

end KnuthNet.Restriction
