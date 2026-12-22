import KnuthConjecture.Network.TwoSwitches

set_option autoImplicit false

/-! # Seven gates after a mixed XOR -/

namespace KnuthNet.Restriction.Switches

open KnuthMatrix KnuthChart Control Degree

theorem eq_ess : Essential (apply3 agree3) trio := by
  apply essential_of_pairs (by decide)
  intro a b R h
  obtain ⟨c,t,rfl,_,hb,hc,hf⟩ := symmetric_three agree3.swap agree3.last h
  intro det
  have e := det (t (false,false,false)) (t (true,false,false)) (by
    intro k hk
    rcases (by simpa using hk : k = b ∨ k = c) with rfl|rfl
    · exact (congrFun hb _).trans (congrFun hb (true,false,false)).symm
    exact (congrFun hc _).trans (congrFun hc (true,false,false)).symm)
  change (apply3 agree3 ∘ t) _ = (apply3 agree3 ∘ t) _ at e
  rw [hf] at e
  contradiction

theorem side_ess : Essential side quad :=
  Essential.cons (needs_control false false false Bool.false_ne_true)
    (fun t : Trio => (true,t)) ⟨true,fun _ => rfl⟩ eq_ess

theorem two_ess : Essential two quint := by
  apply Essential.cons (f := two) (a := Q) (R := pull (@Prod.snd Bool Quad) quad) _ (fun t : Quad => (true,t)) ⟨true,fun _ => rfl⟩ side_ess
  intro det
  have e := det (false,true,false,false,false) (true,true,false,false,false)
    (by intro a ha;obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha;rfl)
  contradiction

theorem side_edge : Edge side quad (edge false) (edge true) := by
  refine ⟨?_,rfl,rfl,?_⟩
  · intro T l
    change T.length = 4 at l
    match T with
    | [a,b,c,d] => exact ⟨(a,b,c,d),rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at l
  rintro ⟨w,x,y,z⟩ fix eq
  have e : w = true := fix _ List.mem_cons_self rfl
  subst w
  change agree3 x y z = true at eq
  simp [agree3] at eq
  obtain ⟨rfl,rfl⟩ := eq
  cases x
  · exact .inl rfl
  exact .inr rfl

theorem two_edge : Edge two quint (true,edge false) (true,edge true) := by
  refine ⟨quint_assign,rfl,rfl,?_⟩
  rintro ⟨d,x⟩ fix eq
  have e : d = true := fix _ List.mem_cons_self rfl
  subst d
  exact (side_edge.only x (fun a ha h => fix (a ∘ Prod.snd)
    (List.mem_cons_of_mem _ (List.mem_map_of_mem ha)) h) eq).imp
    (congrArg (Prod.mk true)) (congrArg (Prod.mk true))

theorem main_price : Lower main quad 5 := by
  apply Lower.fix (a := W) (R := [A,B,C]) _ .rfl (fun x : Trio => (false,x))
    ⟨false,fun _ => rfl⟩
  · let t (r : Trio) := (!X r,Y r,Z r)
    apply Lower.sample t (majority.phase true)
    · apply List.Perm.of_eq
      simp [pull,Function.comp_def,t,A,B,C]
      exact ⟨rfl,rfl,rfl⟩
    refine ⟨false,fun x => ?_⟩
    simp [main,W,A,B,C,t,X,Y,Z,apply3]
  exact needs_control true true true (Ne.symm Bool.false_ne_true)

theorem side_price : Lower side quad 5 := side_edge.lower side_degree side_ess (by decide)

theorem seven : Lower two quint 7 := by
  have chg := two_ess.changes (by decide)
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨H,r,h,le⟩ := m.active chg two_ess ch snd ans nd
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (m.perm.mem_iff.mp List.mem_cons_self)
  have pm := m.perm.trans ((List.perm_cons_erase hi).map _)
  rw [List.map_cons,eq] at pm
  let t (b : Bool) (x : Quad) : Quint := (b,x)
  have both (b : Bool) : Lower (two ∘ t b) (pull (t b) (pull (@Prod.snd Bool Quad) quad)) 5 := by
    cases b
    · exact main_price
    exact side_price
  have end_ne : i ≠ r := by
    intro e
    have de := h.result.agree (m.valid (true,true,false,false,false))
      (m.valid (true,true,true,false,false)) (by
        obtain ⟨p,hp⟩ := m.read i hi
        simp [wire,← e,hp,eq,Q])
    obtain ⟨_,a⟩ := m.out
    rw [a,a] at de
    exact Ne.symm Bool.false_ne_true (Bool.xor_right_inj.mp de)
  obtain ⟨g,hg,hr⟩ := (of_ref (h.used _ hi)).resolve_left end_ne
  apply Nat.le_of_not_gt
  intro lt
  have hx := Lower.pass (t := t) both m h (by omega) hi pm.cons_inv
    (by rw [eq];intros;rfl) hg hr
  exact two_edge.fixed two_degree m h (by change H.length ≤ 5+1;omega) hg hx hr hi (by rw [eq];rfl)

#print axioms seven

end KnuthNet.Restriction.Switches
