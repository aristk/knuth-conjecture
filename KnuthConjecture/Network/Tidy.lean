import KnuthConjecture.Network.Prune
import KnuthConjecture.Network.FirstBox

set_option autoImplicit false

/-! # Normalizing an optimum without changing any ordinary gate -/

namespace KnuthNet

open KnuthMatrix

variable {n : Net} {D : Domain} {s : Sig} {A : Sig → Prop}
  {X Y P : List Nat} {R : Rows} {a : Row} {q : Nat}

private theorem cancel_lt (h : Lin X Y ((q :: q :: a) :: R) P) :
    cost X Y (a :: R) P < cost X Y ((q :: q :: a) :: R) P := by
  let L := (a :: R).flatten ++ P
  have hh (Z : List Nat) (d : Nat) : excess L Z d ≤ excess (q :: q :: L) Z d := by
    apply excess_mono
    intro i _
    simp only [List.count_cons]
    omega
  have he (Z : List Nat) (d : Nat) (hq : q ∈ Z) (hl : d < L.count q + 2) :
      excess L Z d < excess (q :: q :: L) Z d := by
    rw [excess_erase _ _ hq,excess_erase (q :: q :: L) _ hq,List.count_cons_self,
      List.count_cons_self]
    have := hh (Z.erase q) d
    omega
  change X.length + excess L X 0 + excess L Y 2 <
    X.length + excess (q :: q :: L) X 0 + excess (q :: q :: L) Y 2
  rcases List.mem_append.mp (h.rows q (by simp)) with hx | hy
  · exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left (he X 0 hx (by omega)) _) (hh Y 2)
  have := List.count_pos_iff.mpr (List.mem_append_left P (h.square.cancel.det.mem hy))
  exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_left (hh X 0) _)
    (he Y 2 hy (Nat.lt_add_of_pos_left this))

theorem Opt.distinct_rows (h : Opt D s A n) (ho : ¬Fixed D s) (a) (ha : a ∈ n.R) :
    a.Nodup := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,b,he⟩ := places_dup hn
  have k := (Simplifies.refl h.run.lin h.run.holds).front ha he
  have hk := k.cancel.1
  obtain ⟨Z,S,Q,ht,hb⟩ := hk.lin.normalize hk.holds
  have hs := hk.trans ht
  obtain ⟨f,r,_,hr,hc⟩ := h.run.rebuild h.live h.paid ho hs.lin hs.holds hb hs.route (by
    intro i hi
    apply h.run.chain.sep
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ hi
    exact List.mem_append_right _ (hs.names i hi))
  have := h.low _ hr ⟨h.src.input⟩
  have := Nat.lt_of_le_of_lt ht.cost_le (Nat.lt_of_lt_of_le (cancel_lt k.lin) k.cost_le)
  unfold Net.linearCost at hc
  omega

private theorem Opt.basic_of_program (h : Opt D s A n) (ho : ¬Fixed D s)
    {E : Domain} (he : Holds E n.v n.R)
    (hl : ∀ t : Net, Runs D s t → t.X = n.X → t.v = n.v → t.price ≤ n.price →
      t.G = n.G → t.o = n.o → Holds E t.v t.R →
      (∀ j ∈ n.X, t.R.flatten.count j = n.R.flatten.count j) → n.R.length ≤ t.R.length) : Basic n := by
  refine ⟨⟨h.distinct_rows ho,h.run.wide,h.paid,?_⟩,h.used,h.live⟩
  intro i hi hi2
  apply Nat.le_of_not_gt
  intro lt
  rw [List.count_append] at lt
  obtain ⟨r,s',S,a,b,hp,e,f,ha,hb,hr⟩ := places_two (q := i) (by omega) (h.distinct_rows ho)
  have hu := ((Simplifies.refl h.run.lin h.run.holds).perm hp).row e
  have ht := ((hu.perm (List.Perm.swap _ _ _)).row f).perm (List.Perm.swap _ _ _)
  have hn := (ht.lin.glue hi ha hb hr (List.count_eq_zero.mp (by omega))).1
  let t := {n with Y := n.Y.erase i, R := (a ++ b) :: S}
  have hw (u) (hm : u ∈ r :: s' :: S) := h.run.wide u (hp.mem_iff.mpr hm)
  have run : Runs D s t := by
    refine ⟨hn.program_ports _ _, ht.holds.glue, ?_,
      h.run.chain.narrow (List.erase_sublist.append_left _) hn.ports,h.run.sound,h.run.result⟩
    intro u hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have h1 := hw r (by simp)
      have h2 := hw s' (by simp)
      rw [e.length_eq,List.length_cons] at h1
      rw [f.length_eq,List.length_cons] at h2
      rw [List.length_append]
      omega
    exact hw u (by simp [hm])
  have htprice : t.price ≤ n.price := by
    simp only [t,Net.price,Net.gates,hp.flatten.length_eq,hp.length_eq,List.flatten_cons,
      List.length_append,List.length_cons,e.length_eq,f.length_eq]
    omega
  have hw := ((Simplifies.refl h.run.lin he).perm hp).row e
  have hh := ((hw.perm (List.Perm.swap _ _ _)).row f).perm (List.Perm.swap _ _ _)
  have hc (j) (hj : j ∈ n.X) : t.R.flatten.count j = n.R.flatten.count j := by
    have ne : j ≠ i := fun e => h.run.lin.out hi (e ▸ hj)
    rw [hp.flatten.count_eq]
    simp only [t,List.flatten_cons,List.count_append,e.count_eq,f.count_eq,List.count_cons,
      beq_eq_false_iff_ne.mpr (Ne.symm ne),Bool.false_eq_true,if_false]
    omega
  have := hl t run rfl rfl htprice rfl rfl hh.holds.glue hc
  simp [hp.length_eq,t] at this
  omega

/-- Only glue auxiliary columns with two internal occurrences and no ports.
    The actual primary operands of the AND gates stay in place. -/
theorem Opt.tidy_with (h : Opt D s A n) (ho : ¬Fixed D s) {E : Domain}
    (he : Holds E n.v n.R) :
    ∃ t, Opt D s A t ∧ Basic t ∧ t.price = n.price ∧ t.X = n.X ∧ t.v = n.v ∧
      t.G = n.G ∧ t.o = n.o ∧ Holds E t.v t.R ∧
      ∀ j ∈ n.X, t.R.flatten.count j = n.R.flatten.count j := by
  let P (t : Net) := Runs D s t ∧ t.X = n.X ∧ t.v = n.v ∧ t.price ≤ n.price ∧
    t.G = n.G ∧ t.o = n.o ∧ Holds E t.v t.R ∧
    ∀ j ∈ n.X, t.R.flatten.count j = n.R.flatten.count j
  obtain ⟨m,⟨hr,hx,hw,hp,hg,he,ha,hc⟩,hl⟩ :=
    minimize P (fun t => t.R.length) n ⟨h.run,rfl,rfl,Nat.le_refl _,rfl,rfl,he,fun _ _ => rfl⟩
  have hs := h.src.inherit hw fun _ e => hx ▸ e
  have hv := Nat.le_antisymm hp (h.low m hr hs)
  have hm : Opt D s A m := ⟨hr,hs,fun t ht ha => hv.symm ▸ h.low t ht ha⟩
  exact ⟨m,hm,hm.basic_of_program ho ha (fun t ht hx' hw' hp' hg' he' ha' hc' =>
    hl t ⟨ht,hx'.trans hx,hw'.trans hw,Nat.le_trans hp' hp,hg'.trans hg,he'.trans he,
      ha',fun j hj => (hc' j (hx.symm ▸ hj)).trans (hc _ hj)⟩),hv,hx,hw,hg,he,ha,hc⟩

theorem Opt.tidy (h : Opt D s A n) (ho : ¬Fixed D s) :
    ∃ t, Opt D s A t ∧ Basic t ∧ t.price = n.price ∧ t.X = n.X ∧ t.v = n.v ∧
      t.G = n.G ∧ t.o = n.o := by
  obtain ⟨m,hm,hb,hp,hx,hv,hg,he,_⟩ := h.tidy_with ho h.run.holds
  exact ⟨m,hm,hb,hp,hx,hv,hg,he⟩

#print axioms Opt.tidy

end KnuthNet
