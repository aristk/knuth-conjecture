import KnuthConjecture.Network.Prune
import KnuthConjecture.Network.FirstBox

set_option autoImplicit false

/-! # Normalizing an optimum without changing any ordinary gate -/

namespace KnuthNet

open KnuthMatrix

variable {n : Net} {D : Domain} {s : Sig} {A : Sig → Prop}
  {X Y P : List Nat} {R : Rows} {a : Row} {q : Nat}

theorem cancel_lt (h : Lin X Y ((q :: q :: a) :: R) P) :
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

theorem Runs.distinct_min (h : Runs D s n) (live : Live n.G n.o)
    (paid : Solvent n.Y n.R n.P) (ho : ¬Fixed D s)
    (low : ∀ t : Net, Runs D s t → t.X = n.X → t.v = n.v → n.price ≤ t.price)
    (a) (ha : a ∈ n.R) :
    a.Nodup := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,b,he⟩ := places_dup hn
  have k := (Simplifies.refl h.lin h.holds).front ha he
  have hk := k.cancel.1
  obtain ⟨Z,S,Q,ht,hb⟩ := hk.lin.normalize hk.holds
  have hs := hk.trans ht
  obtain ⟨f,r,_,hr,hc⟩ := h.rebuild live paid ho hs.lin hs.holds hb hs.route (by
    intro i hi
    apply h.chain.sep
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ hi
    exact List.mem_append_right _ (hs.names i hi))
  have := low _ hr rfl rfl
  have := Nat.lt_of_le_of_lt ht.cost_le (Nat.lt_of_lt_of_le (cancel_lt k.lin) k.cost_le)
  unfold Net.linearCost at hc
  omega

theorem Opt.distinct_rows (h : Opt D s A n) (ho : ¬Fixed D s) (a) (ha : a ∈ n.R) :
    a.Nodup :=
  h.run.distinct_min h.live h.paid ho (fun _ hr hx hv =>
    h.low _ hr (h.src.inherit hv fun _ e => hx ▸ e)) a ha

/-- Gluing through degree-two columns preserves counts on the remaining
    names. A new row is always wider than a ternary equation. -/
structure RowGlue (n m : Net) : Prop where
  inputs : m.X = n.X
  gates : m.G = n.G
  out : m.o = n.o
  subset : m.Y ⊆ n.Y
  count : ∀ j ∈ m.U, m.R.flatten.count j = n.R.flatten.count j
  keep : ∀ j ∈ n.Y, 3 ≤ n.d j → j ∈ m.Y
  retained : ∀ r ∈ n.R, r ⊆ m.U → r ∈ m.R
  short : ∀ r ∈ m.R, r.length = 3 → r ∈ n.R
  image : ∀ r ∈ n.R, ∃ s ∈ m.R, ∀ j ∈ r, j ∈ m.U → j ∈ s

namespace RowGlue

variable {m t : Net}

theorem refl (n : Net) : RowGlue n n :=
  ⟨rfl,rfl,rfl,fun _ e => e,fun _ _ => rfl,fun _ e _ => e,fun _ e _ => e,fun _ e _ => e,fun _ e => ⟨_,e,fun _ t _ => t⟩⟩

theorem sub (h : RowGlue n m) : m.U ⊆ n.U := by
  rw [Net.U,Net.U,h.inputs]
  exact fun _ e => List.mem_append.mpr ((List.mem_append.mp e).imp id (fun e => h.subset e))

theorem degree (h : RowGlue n m) (hj : q ∈ m.U) : m.d q = n.d q := by
  rw [m.degree hj,n.degree (h.sub hj),h.count _ hj,h.gates,h.out]

theorem trans (h : RowGlue n m) (ht : RowGlue m t) : RowGlue n t :=
  ⟨ht.inputs.trans h.inputs,ht.gates.trans h.gates,ht.out.trans h.out,fun _ e => h.subset (ht.subset e),
    fun _ e => (ht.count _ e).trans (h.count _ (ht.sub e)),
    fun j e d => ht.keep _ (h.keep _ e d) (by
      rw [h.degree (List.mem_append_right _ (h.keep _ e d))];exact d),
    fun r e sub => ht.retained _ (h.retained r e (fun _ h' => ht.sub (sub h'))) sub,
    fun _ e l => h.short _ (ht.short _ e l) l,by
      intro r hr
      obtain ⟨s,hs,hh⟩ := h.image _ hr
      obtain ⟨u,hu,he⟩ := ht.image _ hs
      exact ⟨_,hu,fun j hj hj' => he j (hh j hj (ht.sub hj')) hj'⟩⟩

end RowGlue

theorem Runs.normal_of_program (h : Runs D s n)
    (distinct : ∀ a ∈ n.R, a.Nodup) (paid : Solvent n.Y n.R n.P)
    {E : Domain} (he : Holds E n.v n.R)
    (hl : ∀ t : Net, Runs D s t → t.X = n.X → t.v = n.v → t.price ≤ n.price →
      t.G = n.G → t.o = n.o → Holds E t.v t.R →
      RowGlue n t → n.R.length ≤ t.R.length) : Normal n.Y n.R n.P := by
  refine ⟨distinct,h.wide,paid,?_⟩
  intro i hi hi2
  apply Nat.le_of_not_gt
  intro lt
  rw [List.count_append] at lt
  obtain ⟨r,s',S,a,b,hp,e,f,ha,hb,hr⟩ := places_two (q := i) (by omega) distinct
  have hu := ((Simplifies.refl h.lin h.holds).perm hp).row e
  have ht := ((hu.perm (List.Perm.swap _ _ _)).row f).perm (List.Perm.swap _ _ _)
  have hn := (ht.lin.glue hi ha hb hr (List.count_eq_zero.mp (by omega))).1
  let t := {n with Y := n.Y.erase i, R := (a ++ b) :: S}
  have wide (u) (hm : u ∈ r :: s' :: S) := h.wide u (hp.mem_iff.mpr hm)
  have run : Runs D s t := by
    refine ⟨hn.program_ports _ _, ht.holds.glue, ?_,
      h.chain.narrow (List.erase_sublist.append_left _) hn.ports,h.sound,h.result⟩
    intro u hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have h1 := wide r (by simp)
      have h2 := wide s' (by simp)
      rw [e.length_eq,List.length_cons] at h1
      rw [f.length_eq,List.length_cons] at h2
      rw [List.length_append]
      omega
    exact wide u (by simp [hm])
  have htprice : t.price ≤ n.price := by
    simp only [t,Net.price,Net.gates,hp.flatten.length_eq,hp.length_eq,List.flatten_cons,
      List.length_append,List.length_cons,e.length_eq,f.length_eq]
    omega
  have hw := ((Simplifies.refl h.lin he).perm hp).row e
  have hh := ((hw.perm (List.Perm.swap _ _ _)).row f).perm (List.Perm.swap _ _ _)
  have gone : i ∉ t.U := by
    intro mem
    rcases List.mem_append.mp mem with x | y
    · exact h.lin.out hi x
    exact (h.lin.square.cols.mem_erase_iff.mp y).1 rfl
  have hc (j) (hj : j ∈ t.U) : t.R.flatten.count j = n.R.flatten.count j := by
    have ne : j ≠ i := fun e => gone (e ▸ hj)
    rw [hp.flatten.count_eq]
    simp only [t,List.flatten_cons,List.count_append,e.count_eq,f.count_eq,List.count_cons,
      beq_eq_false_iff_ne.mpr (Ne.symm ne),Bool.false_eq_true,ite_false]
    omega
  have glue : RowGlue n t := by
    refine ⟨rfl,rfl,rfl,fun _ e => List.mem_of_mem_erase e,hc,?_,?_,?_,?_⟩
    · intro j hj d
      have ne : j ≠ i := by
        intro e
        rw [e,Net.d,Net.L,List.count_append] at d
        omega
      exact (List.mem_erase_of_ne ne).mpr hj
    · intro u hu sub
      rcases List.mem_cons.mp (hp.mem_iff.mp hu) with rfl | hu
      · exact (gone (sub (e.mem_iff.mpr List.mem_cons_self))).elim
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (gone (sub (f.mem_iff.mpr List.mem_cons_self))).elim
      exact List.mem_cons_of_mem _ hu
    · intro u hu len
      rcases List.mem_cons.mp hu with rfl | hu
      · have h1 := wide r (by simp)
        have h2 := wide s' (by simp)
        rw [e.length_eq,List.length_cons] at h1
        rw [f.length_eq,List.length_cons] at h2
        rw [List.length_append] at len
        omega
      exact hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
    intro u hu
    rcases List.mem_cons.mp (hp.mem_iff.mp hu) with rfl | hu
    · exact ⟨a ++ b,List.mem_cons_self,fun j hj ht => List.mem_append_left _
        ((List.mem_cons.mp (e.mem_iff.mp hj)).resolve_left (fun f => gone (f ▸ ht)))⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨a ++ b,List.mem_cons_self,fun j hj ht => List.mem_append_right _
        ((List.mem_cons.mp (f.mem_iff.mp hj)).resolve_left (fun f => gone (f ▸ ht)))⟩
    exact ⟨_,List.mem_cons_of_mem _ hu,fun _ he _ => he⟩
  have := hl t run rfl rfl htprice rfl rfl hh.holds.glue glue
  simp [hp.length_eq,t] at this
  omega

/-- Only glue auxiliary columns with two internal occurrences and no ports.
    The actual primary operands of the AND gates stay in place. -/
theorem Opt.tidy_track (h : Opt D s A n) (ho : ¬Fixed D s) {E : Domain}
    (he : Holds E n.v n.R) :
    ∃ t, Opt D s A t ∧ Basic t ∧ t.price = n.price ∧ t.v = n.v ∧
      Holds E t.v t.R ∧ RowGlue n t := by
  let P (t : Net) := Runs D s t ∧ t.v = n.v ∧ t.price ≤ n.price ∧ Holds E t.v t.R ∧ RowGlue n t
  obtain ⟨m,⟨hr,hw,hp,ha,hc⟩,hl⟩ :=
    minimize P (fun t => t.R.length) n ⟨h.run,rfl,Nat.le_refl _,he,.refl _⟩
  have hs := h.src.inherit hw fun _ e => hc.inputs ▸ e
  have hv := Nat.le_antisymm hp (h.low m hr hs)
  have hm : Opt D s A m := ⟨hr,hs,fun t ht ha => hv.symm ▸ h.low t ht ha⟩
  exact ⟨m,hm,⟨hr.normal_of_program (hm.distinct_rows ho) hm.paid ha (fun t ht _ hw' hp' _ _ ha' hc' =>
    hl t ⟨ht,hw'.trans hw,Nat.le_trans hp' hp,ha',hc.trans hc'⟩),hm.used,hm.live⟩,hv,hw,ha,hc⟩

theorem Opt.tidy_with (h : Opt D s A n) (ho : ¬Fixed D s) {E : Domain}
    (he : Holds E n.v n.R) :
    ∃ t, Opt D s A t ∧ Basic t ∧ t.price = n.price ∧ t.X = n.X ∧ t.v = n.v ∧
      t.G = n.G ∧ t.o = n.o ∧ Holds E t.v t.R ∧
      ∀ j ∈ n.X, t.R.flatten.count j = n.R.flatten.count j := by
  obtain ⟨t,ht,hb,hp,hv,hh,gl⟩ := h.tidy_track ho he
  exact ⟨_,ht,hb,hp,gl.inputs,hv,gl.gates,gl.out,hh,
    fun j hj => gl.count j (List.mem_append_left _ (gl.inputs.symm ▸ hj))⟩

theorem Opt.tidy (h : Opt D s A n) (ho : ¬Fixed D s) :
    ∃ t, Opt D s A t ∧ Basic t ∧ t.price = n.price ∧ t.X = n.X ∧ t.v = n.v ∧
      t.G = n.G ∧ t.o = n.o := by
  obtain ⟨m,hm,hb,hp,hx,hv,hg,he,_⟩ := h.tidy_with ho h.run.holds
  exact ⟨m,hm,hb,hp,hx,hv,hg,he⟩

#print axioms Opt.tidy

end KnuthNet
