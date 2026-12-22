import KnuthConjecture.Network.ControlLast

set_option autoImplicit false

/-! # Opposite singleton indicators need distinct moving wires -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {g : Box}

variable {m : Panel D s v U} {H J : Program}

theorem Read.impossible (r : Read m (H ++ g :: J) o i g j) : False := by
  obtain ⟨k,hk,mg,mk,ans⟩ := r.last
  obtain ⟨a,b,d,f,gate⟩ := r.point
  have off : a = false := by
    cases a
    · rfl
    simp [changing,moves,corner,edge,gate] at mg
  subst a
  obtain ⟨p,hp⟩ := m.out
  obtain ⟨q,hq⟩ := ans.symm.phase
  have pre (t) : v (m.row (false,t)) k = xor (xor d (xor q p)) (indicator false t) := by
    have e := hq _ (m.valid (false,t))
    rw [gate,hp,low] at e
    simp only [Bool.xor_self,Bool.false_and,Bool.xor_false] at e
    rw [Bool.xor_assoc,Bool.xor_assoc,← e]
    simp
  have move : changing m j = true := by
    change xor (v (m.row (true,solid false)) j) (v (m.row (true,solid true)) j) = true
    rw [f,f,show indicator true (solid false) = false from rfl,
      show indicator true (solid true) = true from rfl]
    simp
  have hj := incoming r.chain r.other
  have e := one_wire m (initial r.chain hj)
    (fun _ ht => r.sound _ (List.mem_append_left _ ht))
    (fun _ ht => r.still (List.mem_append_left _ ht)) (Nat.le_of_eq r.before.1)
    hk hj mk move (point_odd m pre) (point_odd m (f false))
  have eq (t) := (pre t).symm.trans ((congrArg (v (m.row (false,t))) e).trans (f false t))
  have impossible := (eq (solid false)).trans
    (show xor b (indicator true (solid false)) = xor b (indicator true (true,false,false)) from rfl)
  exact Ne.symm Bool.false_ne_true (Bool.xor_right_inj.mp (impossible.trans (eq (true,false,false)).symm))

theorem six : Lower (control true) quad 6 := by
  have chg := (control_lower true).changes
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨H,z,h,le⟩ := m.active chg (control_essential true) ch snd ans nd
  obtain ⟨i,hi,e⟩ := List.mem_map.mp (m.perm.mem_iff.mp List.mem_cons_self)
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨g,j,r⟩ := Tight.partner (m := m) ⟨h,hi,e,by omega⟩
  obtain ⟨L,R,eq⟩ := List.append_of_mem r.gate
  subst H
  exact r.impossible

#print axioms six

end KnuthNet.Restriction.Control
