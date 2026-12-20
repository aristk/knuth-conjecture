import KnuthConjecture.Network.InputContact

set_option autoImplicit false

/-! # Two contacts exhaust the uses of a repeated primary -/

namespace KnuthNet

open KnuthMatrix

variable {n : Net} {q i j : Nat} {s : Sig} {D : Domain} {M : List Nat}

def Net.groups (n : Net) : Rows := n.R ++ n.G.map (fun g => [g.a,g.b]) ++ [[n.o]]

theorem Net.group_count (n : Net) (hi : i ∈ n.X) : n.groups.flatten.count i = n.d i := by
  have he (G : Program) (o : Nat) :
      (G.map (fun g => [g.a,g.b])).flatten ++ [o] = refs G o := by
    induction G with
    | nil => rfl
    | cons g G ih => simp [refs,ih]
  rw [n.degree (List.mem_append_left _ hi)]
  simp [groups,List.flatten_append,List.append_assoc,he]

theorem Contact.group (h : Contact n q i) (hr : Runs D s n) (hq : q ∈ n.X)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (nd : [q,i,j].Nodup) :
    ∃ r ∈ n.groups, q ∈ r ∧ i ∈ r ∧ j ∉ r := by
  rcases h with ⟨r,hm,hl,ha,hb⟩ | ⟨g,hm,ha,hb⟩
  · refine ⟨r,List.mem_append_left _ (List.mem_append_left _ hm),ha,hb,?_⟩
    intro hc
    obtain ⟨p,hp,hpr,_⟩ := (hr.lin.square.perm (List.perm_cons_erase hm)).pick
    have nd' : (p::[q,i,j]).Nodup := List.nodup_cons.mpr ⟨by
      have := hr.lin.out hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro (rfl | rfl | rfl) <;> contradiction,nd⟩
    have := nodup_length_le145 _ r nd' (by simp; grind)
    simp [hl] at this
  have hg : [g.a,g.b] ∈ n.groups := List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩))
  have hm' : q ∈ [g.a,g.b] ∧ i ∈ [g.a,g.b] := by simpa [Box.reads] using And.intro ha hb
  refine ⟨_,hg,hm'.1,hm'.2,fun e => ?_⟩
  have := nodup_length_le145 _ [g.a,g.b] nd (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl
    · exact hm'.1
    · exact hm'.2
    exact e)
  contradiction

structure TwoContacts (n : Net) (q i j : Nat) : Prop where
  mem : [q,i,j] ⊆ n.X
  nd : [q,i,j].Nodup
  first : Contact n q i
  second : Contact n q j
  twice : n.d q = 2
  once : n.d i = 1
  other : n.d j = 1
  linear : ∀ g ∈ n.G, g.reads q → g.conj = false

namespace TwoContacts

theorem groups (h : TwoContacts n q i j) (hr : Runs D s n) (r) (hm : r ∈ n.groups) :
    (r.count q = 0 ∧ r.count i = 0 ∧ r.count j = 0) ∨
    (r.count q = 1 ∧ r.count i + r.count j = 1) := by
  have hq := h.mem (by simp : q ∈ [q,i,j])
  have hi := h.mem (by simp : i ∈ [q,i,j])
  have hj := h.mem (by simp : j ∈ [q,i,j])
  obtain ⟨a,ha,haq,hai,haj⟩ := h.first.group hr hq hi hj h.nd
  obtain ⟨b,hb,hbq,hbj,hbi⟩ := h.second.group hr hq hj hi
    (((List.Perm.swap _ _ []).cons q).nodup_iff.mp h.nd)
  have he : n.groups.Perm (a :: b :: (n.groups.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne (show b ≠ a from fun e => haj (e ▸ hbj))).mpr hb)).cons _)
  have cnt (t) (ht : t ∈ n.X) := (he.flatten.count_eq t).symm.trans (n.group_count ht)
  have h1 := cnt q hq
  have h2 := cnt i hi
  have h3 := cnt j hj
  simp only [List.flatten_cons,List.count_append,h.twice,h.once,h.other,
    List.count_eq_zero.mpr haj,List.count_eq_zero.mpr hbi] at h1 h2 h3
  have := List.count_pos_iff.mpr haq
  have := List.count_pos_iff.mpr hai
  have := List.count_pos_iff.mpr hbq
  have := List.count_pos_iff.mpr hbj
  rcases List.mem_cons.mp (he.mem_iff.mp hm) with rfl | hm
  · right
    rw [List.count_eq_zero.mpr haj]
    omega
  rcases List.mem_cons.mp hm with rfl | hm
  · right
    rw [List.count_eq_zero.mpr hbi]
    omega
  left
  have hz (t) (hc : ((n.groups.erase a).erase b).flatten.count t = 0) : r.count t = 0 :=
    List.count_eq_zero.mpr fun e => List.count_eq_zero.mp hc (List.mem_flatten.mpr ⟨_,hm,e⟩)
  exact ⟨hz _ (by omega),hz _ (by omega),hz _ (by omega)⟩

#print axioms groups

theorem even (h : TwoContacts n q i j) (hr : Runs D s n) (r) (hm : r ∈ n.groups) :
    parityOver r [q,i,j].contains = false := by
  rw [parityOver_filter145,← count_over_subset h.nd]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,decide_eq_false_iff_not]
  rcases h.groups hr _ hm with hh | hh <;> omega

/-- Add the repeated input to all three primaries. This preserves the
    value at every other wire even before taking a restriction. -/
def shift (n : Net) (q i j : Nat) : Net :=
  { n with v := fun x t => xor (n.v x t) (if n.v x q then [q,i,j].contains t else false) }

theorem shift_other {t : Nat} (h : t ∉ [q,i,j]) :
    wire (shift n q i j).v t = n.port t := by
  funext x
  have he : [q,i,j].contains t = false := Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp h)
  simp only [wire,shift,Net.port,he,ite_self,Bool.xor_false]

theorem shift_runs (h : TwoContacts n q i j) (hr : Runs D s n) :
    Runs D s (shift n q i j) := by
  have he (r) (hm : r ∈ n.groups) (x) : parityOver r ((shift n q i j).v x) = parityOver r (n.v x) := by
    unfold shift
    simp only [parityOver_xor]
    cases e : n.v x q
    · simp [parityOver_zero]
    simp only [if_true,h.even hr _ hm,Bool.xor_false]
  refine ⟨hr.lin,?_,hr.wide,hr.chain,?_,?_⟩
  · intro r hm
    have hh : par (shift n q i j).v r = par n.v r :=
      funext (he r (List.mem_append_left _ (List.mem_append_left _ hm)))
    rw [hh]
    exact hr.holds r hm
  · intro g hg
    have hm : [g.a,g.b] ∈ n.groups := List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨_,hg,rfl⟩))
    have no : g.dst ∉ [q,i,j] := fun e => hr.chain.sep
      (List.mem_append_left _ (h.mem e)) (mem_ids.mpr ⟨_,hg,rfl⟩)
    have hd : wire (shift n q i j).v g.dst = n.port g.dst := shift_other no
    have old := hr.sound _ hg
    unfold Box.ok at old ⊢
    rw [hd]
    cases hc : g.conj with
    | false =>
      rw [hc] at old
      refine Same.trans old (Same.of_eq (fun x _ => ?_))
      simpa [parityOver,wire] using (he _ hm x).symm
    | true =>
      have hn : q ∉ [g.a,g.b] := fun e => by
        have := h.linear g hg (by simpa [Box.reads] using e)
        exact Bool.false_ne_true (this.symm.trans hc)
      have hh := h.groups hr _ hm
      rw [List.count_eq_zero.mpr hn] at hh
      obtain ⟨_,hi,hj⟩ := hh.resolve_right (by simp)
      have hi' := List.count_eq_zero.mp hi
      have hj' := List.count_eq_zero.mp hj
      simp at hn hi' hj'
      have a : g.a ∉ [q,i,j] := by simp; grind
      have b : g.b ∉ [q,i,j] := by simp; grind
      rw [hc] at old
      rw [shift_other a,shift_other b]
      exact old
  have hv : wire (shift n q i j).v n.o = n.port n.o := by
    funext x
    simpa [parityOver,wire,Net.port] using he [n.o] (by simp [Net.groups]) x
  change Same D s (wire (shift n q i j).v n.o)
  rw [hv]
  exact hr.result

theorem shift_fixed (ha : Same D (n.port i) (n.port q))
    (hb : Same D (n.port j) (n.port q)) (t) (ht : t ∈ [q,i,j]) :
    Fixed D ((shift n q i j).port t) := by
  have hs : Same D (n.port t) (n.port q) := by
    simp at ht
    rcases ht with rfl | rfl | rfl
    · exact Same.refl _ _
    · exact ha
    exact hb
  have he : [q,i,j].contains t = true := List.contains_iff_mem.mpr ht
  change Fixed D (fun x => xor (n.v x t) (if n.v x q then [q,i,j].contains t else false))
  rw [he]
  simp
  exact hs

#print axioms shift_runs

end TwoContacts

end KnuthNet
