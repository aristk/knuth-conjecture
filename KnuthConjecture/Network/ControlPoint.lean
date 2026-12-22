import KnuthConjecture.Network.ControlGates

set_option autoImplicit false

/-! # The partner of the control singles out the all-one word -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {g : Box}

variable {m : Panel D s v U}

theorem Tight.alone (h : Tight m G o i) (t : Trio) (a b : Bool) :
    ∀ j ∈ U, j ≠ i → v (m.row (a,t)) j = v (m.row (b,t)) j := by
  intro j hj ne
  obtain ⟨p,hp⟩ := m.read j hj
  obtain ⟨k,_,e⟩ := values m h.mem h.ctrl hj ne
  rw [hp,hp,e,e]

structure Read (m : Panel D s v U) (G : Program) (o i : Nat) (g : Box) (j : Nat)
    extends Tight m G o i where
  gate : g ∈ G
  port : g.reads i
  only : Sole G o i g
  other : g.reads j
  ne : j ≠ i

theorem Tight.partner (h : Tight m G o i) : ∃ g j, Read m G o i g j := by
  obtain ⟨g,hg,r,only⟩ := h.private_control
  rcases r with rfl|rfl
  · exact ⟨g,g.b,h,hg,.inl rfl,only,.inr rfl,Ne.symm (h.different g hg)⟩
  exact ⟨g,g.a,h,hg,.inr rfl,only,.inl rfl,h.different g hg⟩

theorem Read.fixed (r : Read m G o i g j) (t : Trio) (a b : Bool) :
    v (m.row (a,t)) j = v (m.row (b,t)) j :=
  r.only.before r.chain r.sound (m.valid _) (m.valid _) (r.alone t a b) r.gate r.other r.ne

theorem Read.phases (r : Read m G o i g j) :
    ∃ a b d : Bool, ∀ w t, v (m.row (w,t)) g.dst =
      xor d ((xor a w) && (xor b (v (m.row (w,t)) j))) := by
  obtain ⟨a,b,d,f⟩ := Box.and_phases (r.sound g r.gate) (r.read_and r.gate r.port)
    r.port r.other r.ne.symm
  obtain ⟨p,hp⟩ := m.read i r.mem
  exact ⟨xor a p,b,d,fun w t => by rw [f _ (m.valid _),hp,r.ctrl,Bool.xor_assoc];rfl⟩

theorem Read.enabled (r : Read m G o i g j) (b d a : Bool)
    (gate : ∀ w t, v (m.row (w,t)) g.dst =
      xor d ((xor a w) && (xor b (v (m.row (w,t)) j)))) (w : Bool) (t : Trio)
    (ht : t ≠ solid true) : xor b (v (m.row (w,t)) j) = true := by
  obtain ⟨p,hp⟩ := m.out
  have ne : v (m.row (false,t)) o ≠ v (m.row (true,t)) o := by
    intro eq
    have e := r.result.agree (m.valid _) (m.valid _) eq
    rw [hp,hp] at e
    exact flip t ht (Bool.xor_right_inj.mp e)
  have change := r.only.change r.only r.chain r.sound (m.valid _) (m.valid _) (by
    intro k hk diff
    exact .inl (Classical.byContradiction (fun f => diff (r.alone t _ _ _ hk f)))) ne
  apply Classical.byContradiction
  intro bad
  apply change
  rw [gate,gate,r.fixed t false w,r.fixed t true w,Bool.eq_false_iff.mpr bad]
  simp

theorem Read.point (r : Read m G o i g j) :
    ∃ a b d : Bool, (∀ w t, v (m.row (w,t)) j = xor b (indicator true t)) ∧
      ∀ w t, v (m.row (w,t)) g.dst = xor d ((xor a w) && !indicator true t) := by
  obtain ⟨a,b,d,f⟩ := r.phases
  have off : xor b (v (m.row (false,solid true)) j) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    have const : Fixed (inside m) (wire v j) := by
      refine ⟨!b,?_⟩
      rintro _ ⟨⟨w,t⟩,rfl⟩
      have e : xor b (v (m.row (w,t)) j) = true := by
        by_cases ht : t = solid true
        · rw [r.fixed t w false,ht];exact bad
        exact r.enabled _ _ _ f _ _ ht
      exact Bool.xor_right_inj.mp (e.trans (by simp : true = xor b (!b)))
    apply r.effective r.gate (r.read_and r.gate r.port)
    rcases r.other with e|e
    · exact .inl (e ▸ const)
    exact .inr (e ▸ const)
  have on (w t) : xor b (v (m.row (w,t)) j) = !indicator true t := by
    by_cases ht : t = solid true
    · rw [r.fixed t w false,ht,off];rfl
    simp [r.enabled _ _ _ f w t ht,indicator,ht]
  refine ⟨a,!b,d,fun w t => ?_,fun w t => by rw [f,on]⟩
  apply Bool.xor_right_inj (x := b) |>.mp
  rw [on]
  cases b <;> simp

#print axioms Read.point

end KnuthNet.Restriction.Control
