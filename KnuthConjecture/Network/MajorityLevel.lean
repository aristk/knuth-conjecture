import KnuthConjecture.Network.MajoritySlice

set_option autoImplicit false

/-! # Neither level of the switched majority lies in an affine hyperplane -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

variable {f g h m n : Fn} {b p q : Bool}

theorem Lin.span (l : Lin f) (b : Bool) (pin : Pinned (cut b goal) p f) : Const f := by
  obtain ⟨a,r,s,e⟩ := l
  obtain ⟨d,h⟩ := pin
  have eq (u y z) (hu : goal (u,b,y,z) = p) : xor (a u) (xor (r y) (s z)) = d :=
    (e u b y z).symm.trans (h (u,b,y,z) hu)
  have ys (y) := eq (xor p b) y b (by rw [level];cases b <;> simp [major])
  have zs (z) := eq (xor p b) b z (by rw [level];cases b <;> simp [major])
  have er (y) : r y = r b := Bool.xor_left_inj.mp (Bool.xor_right_inj.mp
    ((ys y).trans (ys b).symm))
  have es (z) : s z = s b := Bool.xor_right_inj.mp (Bool.xor_right_inj.mp
    ((zs z).trans (zs b).symm))
  refine ⟨d,?_⟩
  rintro ⟨u,x,y,z⟩
  have h := eq u (xor u p) (xor u p) (by rw [same];simp)
  rw [er,es] at h
  rw [e,er,es,h]

theorem Lin.pinned (l : Lin f) (pin : Pinned goal p f) : Const f := by
  obtain ⟨c,h⟩ := pin
  apply l.span false (p := p)
  refine ⟨c,fun t ht => ?_⟩
  rw [← l.cut_eq false]
  exact h _ ht

theorem not_linear (b) : ¬Lin (cut b goal) := by
  intro l
  obtain ⟨c,h⟩ := l.span b (p := false) ⟨false,fun _ e => e⟩
  have e : goal (false,b,false,false) = goal (true,b,false,false) :=
    (h (false,b,false,false)).trans (h (true,b,false,false)).symm
  rw [same,same] at e
  contradiction

/-- A direct AND is constant at its blocking value of x and must pass x when y ≠ z. -/
structure Direct (n : Fn) (b : Bool) : Prop where
  fixed : Const (cut b n)
  pass : ∀ u z, n (u,false,!z,z) ≠ n (u,true,!z,z)

theorem Direct.not_pinned (dn : Direct n b) (l : Lin (add f n)) (pin : Pinned goal p f) :
    False := by
  obtain ⟨d,hd⟩ := dn.fixed
  obtain ⟨c,hc⟩ := pin
  have rigid : Const (add f n) := by
    refine l.span b (p := p) ⟨xor c d,fun t ht => ?_⟩
    rw [← l.cut_eq b,cut_add,add,hd]
    exact congrArg (fun r => xor r d) (hc _ ht)
  obtain ⟨r,hr⟩ := rigid
  have e (x) : xor c (n (xor p x,x,true,false)) = r := by
    have eq := hr (xor p x,x,true,false)
    have onGate : goal (xor p x,x,true,false) = p := by simp [level,major]
    rw [add,hc _ onGate] at eq
    exact eq
  have same := Bool.xor_right_inj.mp ((e (!b)).trans (e b).symm)
  have low (u) : n (u,b,true,false) = d := hd (u,b,true,false)
  have ne := dn.pass (xor p (!b)) false
  have bad := same.trans ((low _).trans (low (xor p (!b))).symm)
  cases b
  · exact ne bad.symm
  exact ne bad

#print axioms Direct.not_pinned

end KnuthNet.Restriction.Majority
