import KnuthConjecture.Network.LastBranch

set_option autoImplicit false

/-! # A chain cannot realize the selector

Call the last two primaries a and c. With a and c different, the
remaining primary decides majority, so the first gate T must take
both values. As T misses at least one of a and c, the same is true
on their diagonal. The output must then pass the last gate on both
values of T. Compare the two rows at c = 0. -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

private theorem passthrough (p q r : Bool → Bool → Bool)
    (diag : ∀ t a, r t (q (p t a) a) = a)
    (off : ∀ a i, ∃ t, r t (q (p t a) (!a)) = i) : False := by
  obtain ⟨s,hs⟩ := off true false
  obtain ⟨t,ht⟩ := off true true
  have ne : s ≠ t := fun e => Bool.false_ne_true (hs.symm.trans (e ▸ ht))
  have inj (w u v : Bool) (e : r w u = r w v) : u = v := by
    have d := diag w false
    have h := diag w true
    have h' := transmits (u := r w) (a := q (p w false) false)
      (b := q (p w true) true) (by rw [d,h];decide)
    rw [phase h' u,phase h' v] at e
    simpa using congrArg (xor (r w false)) e
  have d : q (p t true) false ≠ q (p t false) false := by
    intro e
    rw [show (!true) = false from rfl,e,diag] at ht
    contradiction
  have qo := transmits (u := fun x => q x false) d
  have ps : p s true = p s false := by
    have k : q (p s true) false = q (p s false) false :=
      inj s _ _ (hs.trans (diag s false).symm)
    have h (x) : q x false = xor (q false false) x := phase (u := fun i => q i false) qo x
    rw [h (p s true),h (p s false)] at k
    simpa using congrArg (xor (q false false)) k
  obtain ⟨w,hw⟩ := off false false
  have wt : w = t := by
    rcases three_values id w s t with e|e|e
    · change w = s at e
      rw [e,← ps,show (!false) = true from rfl,diag] at hw
      contradiction
    · exact e
    exact (ne e).elim
  subst w
  have same (a : Bool) : q (p t a) false = q (p t a) true := by
    apply inj t
    cases a
    · exact (diag _ _).trans hw.symm
    exact ht.trans (diag _ _).symm
  have use : q (p s false) false = q (p s false) true := by
    rcases three_values id (p s false) (p t false) (p t true) with e|e|e
    · exact (congrArg (fun x => q x false) e).trans
        ((same false).trans (congrArg (fun x => q x true) e.symm))
    · exact (congrArg (fun x => q x false) e).trans
        ((same true).trans (congrArg (fun x => q x true) e.symm))
    exact (d (congrArg (fun x => q x false) e.symm)).elim
  have h := diag s false
  rw [use,← ps,diag] at h
  contradiction

theorem frame_pair {x y : TB} (hx : x ∈ trio) (hy : y ∈ trio) (hne : x ≠ y) :
    ∃ (z : TB) (t : Trio → Trio), trio.Perm [x,y,z] ∧ x ∘ t = X ∧
      y ∘ t = Y ∧ z ∘ t = Z ∧ maj ∘ t = maj := by
  classical
  have p := List.perm_cons_erase hx
  have hp := p.trans ((List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).mpr hy)).cons x)
  obtain ⟨z,t,e,h⟩ := symmetric_three major.swap major.last hp
  rw [e] at hp
  exact ⟨_,_,hp,h⟩

theorem no_nested {E : Cost} (h : Nested E) : False := by
  obtain ⟨t,a,c,b,d,first,ha,hc,u,v,w⟩ := h
  obtain ⟨p,hp⟩ := u.base
  obtain ⟨q,hq⟩ := v.base
  obtain ⟨r,hr⟩ := w.base
  have val (x) : maj x = r (t.1 x) (q (p (t.1 x) (a.1 x)) (c.1 x)) := by
    rw [← hp,← hq];exact hr x
  have A := (basic_in ha).1
  have C := (basic_in hc).1
  have ne : a.1 ≠ c.1 := by
    intro e
    apply first.not_full
    exact full_maj.remove C (fun i j => r j (q (p j i) i))
      (by intro x;rw [val,e])
  obtain ⟨z,m,perm,x,y,zz,ans⟩ := frame_pair A C ne
  let T (i j k : Bool) := t.1 (m (i,j,k))
  have out (i j k) : major i j k = r (T i j k) (q (p (T i j k) i) j) := by
    have h : maj (m (i,j,k)) = major i j k := congrFun ans _
    rw [val,show a.1 (m (i,j,k)) = i from congrFun x _,
      show c.1 (m (i,j,k)) = j from congrFun y _] at h
    exact h.symm
  have mixed (i) : T i (!i) false ≠ T i (!i) true := by
    intro e
    have s := out i (!i) false
    rw [e,← out] at s
    cases i <;> contradiction
  have axis : (∀ i j k, T i j k = T i (!i) k) ∨ (∀ i j k, T i j k = T (!j) j k) := by
    obtain ⟨l,hl,n,hn,s,e⟩ := first.plain
    have ml := perm.mem_iff.mp hl
    have mn := perm.mem_iff.mp hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ml mn
    have free (u : TB) (ne : u ≠ a.1) (mem : u = a.1 ∨ u = c.1 ∨ u = z) (i j k) :
        u (m (i,j,k)) = u (m (!j,j,k)) := by
      rcases mem.resolve_left ne with rfl|rfl
      · exact (congrFun y _).trans (congrFun y (!j,j,k)).symm
      exact (congrFun zz _).trans (congrFun zz (!j,j,k)).symm
    have free' (u : TB) (ne : u ≠ c.1) (mem : u = a.1 ∨ u = c.1 ∨ u = z) (i j k) :
        u (m (i,j,k)) = u (m (i,!i,k)) := by
      rcases mem with rfl|rfl|rfl
      · exact (congrFun x _).trans (congrFun x (i,!i,k)).symm
      · contradiction
      exact (congrFun zz _).trans (congrFun zz (i,!i,k)).symm
    have hit : l = z ∨ n = z := by
      apply Classical.byContradiction
      intro nh
      obtain ⟨u,v⟩ := not_or.mp nh
      have fixed (g : TB) (hg : g = a.1 ∨ g = c.1 ∨ g = z) (ng : g ≠ z) :
          g (m (false,true,false)) = g (m (false,true,true)) := by
        rcases hg with rfl|rfl|rfl
        · exact (congrFun x _).trans (congrFun x (false,true,true)).symm
        · exact (congrFun y _).trans (congrFun y (false,true,true)).symm
        contradiction
      apply mixed false
      unfold T
      simp only [Bool.not_false]
      rw [e,e,fixed l ml u,fixed n mn v]
    have nz : z ≠ a.1 ∧ z ≠ c.1 := by
      constructor
      · intro e
        rw [e,x] at zz
        exact Bool.false_ne_true (congrFun zz (false,false,true))
      intro e
      rw [e,y] at zz
      exact Bool.false_ne_true (congrFun zz (false,false,true))
    by_cases ca : l = c.1 ∨ n = c.1
    · have avoid {u v : TB} (read : u = z ∨ v = z) (read' : u = c.1 ∨ v = c.1) :
          u ≠ a.1 := by
        intro e
        have ev := read.resolve_left (fun k => nz.1 (k.symm.trans e))
        have ev' := read'.resolve_left (fun k => ne (e.symm.trans k))
        exact nz.2 (ev.symm.trans ev')
      have h₁ := avoid hit ca
      have h₂ := avoid hit.symm ca.symm
      exact .inr (by intro i j k;unfold T;rw [e,e,free l h₁ ml,free n h₂ mn])
    obtain ⟨u,v⟩ := not_or.mp ca
    exact .inl (by intro i j k;unfold T;rw [e,e,free' l u ml,free' n v mn])
  apply passthrough p q r
  · intro j i
    have diff : T i i false ≠ T i i true := by
      rcases axis with left|right
      · rw [left i i false,left i i true]
        exact mixed i
      rw [right i i false,right i i true]
      simpa using mixed (!i)
    have ex : ∃ k, T i i k = j := by
      rcases three_values id (T i i false) (T i i true) j with h|h|h
      · exact (diff h).elim
      · exact ⟨false,h⟩
      exact ⟨true,h⟩
    obtain ⟨k,rfl⟩ := ex
    rw [← out]
    cases i <;> simp [major]
  intro i j
  exact ⟨T i (!i) j,by rw [← out];cases i <;> simp [major]⟩

end KnuthNet.Restriction.Edit
