import KnuthConjecture.Network.TwoBottom

set_option autoImplicit false

/-! # The only two gates without primary inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {X : List Nat} {G J : Program} {o : Nat} {g k u v m w : Box}
  {σ : State145} {n : Net} {a : Nat → Nat}

theorem Chain.last (hc : Chain X (G ++ [w]) o) (hl : Live (G ++ [w]) o) :
    w.dst = o ∧ ∀ g ∈ G ++ [w], ¬g.reads w.dst := by
  induction G generalizing X with
  | nil =>
    have he := hl.first hc
    exact ⟨List.mem_singleton.mp he,fun _ hg => (List.mem_singleton.mp hg).symm ▸ hc.no_loop (g := w) List.mem_cons_self⟩
  | cons g G ih =>
    obtain ⟨he,hr⟩ := ih hc.2.2.2 (hl.tail hc)
    refine ⟨he,fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · have hnot : w.dst ∉ X := fun e => hc.sep e
        (mem_ids.mpr ⟨w,by simp,rfl⟩)
      exact fun he => hnot (he.elim (fun e => e.symm ▸ hc.1) (fun e => e.symm ▸ hc.2.1))
    exact hr k hk

theorem Chain.no_cycle (h : Chain X G o) (hg : g ∈ G) (hk : k ∈ G) (hr : k.reads g.dst) :
    ¬g.reads k.dst := by
  induction G generalizing X with
  | nil => contradiction
  | cons b G ih =>
    have forbid (g) (hg : g ∈ b :: G) : ¬b.reads g.dst := by
      have hn : g.dst ∉ X := fun e => h.sep e (mem_ids.mpr ⟨_,hg,rfl⟩)
      exact fun e => hn (e.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2.1))
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact forbid _ hk
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact (forbid _ hg hr).elim
    exact ih h.2.2.2 hg' hk'

theorem Box.reads.ref (hr : g.reads o) (hg : g ∈ G) (r : Nat) : o ∈ refs G r :=
  hr.elim (fun e => e.symm ▸ (box_refs hg r).1) (fun e => e.symm ▸ (box_refs hg r).2)

theorem FourBad.last (h : FourBad σ n a) (he : n.G = G ++ [w]) :
    w.dst = n.o ∧ touches n.X w = false ∧ ∀ g ∈ n.G, ¬g.reads w.dst := by
  have hc : Chain n.X (G ++ [w]) n.o := he ▸ h.chain
  obtain ⟨ho,hu⟩ := hc.last (he ▸ h.basic.live)
  have last : ∀ g ∈ n.G, ¬g.reads w.dst := he.symm ▸ hu
  have hw : w ∈ n.G := by simp [he]
  have and : w.conj = true := by
    cases e : w.conj
    · obtain ⟨g,hg,hr,_⟩ := h.xor_reader hw e
      exact (last g hg hr).elim
    rfl
  refine ⟨ho,Bool.eq_false_iff.mpr (fun ht => ?_),last⟩
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ n.X, w.reads q := (touches_iff.mp ht).elim
    (fun e => ⟨_,e,.inl rfl⟩) (fun e => ⟨_,e,.inr rfl⟩)
  obtain ⟨f,r,_,hr,_,_,hf,_⟩ := h.block hw and hq hq'
  rw [ho,hr] at hf
  contradiction

structure TwoInterior (σ : State145) (n : Net) (a : Nat → Nat)
    (u v m w : Box) (J : Program) : Prop extends FourBad σ n a where
  shape : n.G = u :: v :: m :: (J ++ [w])
  firstPair : bottom n.X u = true
  nextPair : bottom n.X v = true
  soleU : (refs n.G n.o).count u.dst = 1
  soleV : (refs n.G n.o).count v.dst = 1
  combine : (m.a = u.dst ∧ m.b = v.dst) ∨ (m.a = v.dst ∧ m.b = u.dst)
  inner : touches n.X m = false
  outer : touches n.X w = false
  finish : w.dst = n.o
  lastUse : ∀ g ∈ n.G, ¬g.reads w.dst
  middle : ∀ g ∈ J, touches n.X g = true ∧ bottom n.X g = false

theorem FourBad.shape (h : FourBad σ n a) : ∃ u v m w J, TwoInterior σ n a u v m w J := by
  obtain ⟨u,G,he,_,ha,hb,_⟩ := h.first
  have hl := h.dimensions.2.1
  have hf := h.six
  rw [he,List.length_cons] at hl
  obtain ⟨v,K,rfl⟩ := List.exists_cons_of_ne_nil (show G ≠ [] from fun e => by simp [e] at hl)
  rw [List.length_cons] at hl
  obtain ⟨m,L,rfl⟩ := List.exists_cons_of_ne_nil (show K ≠ [] from fun e => by rw [e,List.length_nil] at hl; omega)
  rw [List.length_cons] at hl
  obtain ⟨w,T,ht⟩ := List.exists_cons_of_ne_nil (show L.reverse ≠ [] from by
    intro e; have he := congrArg List.length e; rw [List.length_reverse,List.length_nil] at he;omega)
  have el : L = T.reverse ++ [w] := by rw [← List.reverse_cons,← ht,List.reverse_reverse]
  subst L
  let J := T.reverse
  have ch : Chain n.X (u :: v :: m :: (J ++ [w])) n.o := he ▸ h.chain
  obtain ⟨ho,hw,hend⟩ := h.last (G := u :: v :: m :: J) he
  have hu := bottom_iff.mpr (And.intro ha hb)
  obtain ⟨hv,du,dv⟩ := h.second he
  have noBottom (g) (hg : g ∈ m :: (J ++ [w])) : bottom n.X g = false := by
    have hh := h.counts.1
    rw [he,List.filter_cons,List.filter_cons,ite_eq_left hu,ite_eq_left hv,
      List.length_cons,List.length_cons] at hh
    apply Bool.eq_false_iff.mpr
    intro hf
    have := List.length_pos_of_mem (List.mem_filter.mpr ⟨hg,hf⟩)
    change (List.filter (bottom n.X) (m :: (J ++ [w]))).length + 1 + 1 = 2 at hh
    omega
  have m1 : u ∈ n.G := by rw [he]; simp
  have m2 : v ∈ n.G := by rw [he]; simp
  have m3 : m ∈ n.G := by rw [he]; simp
  have cm := ch.2.2.2.2.2.2
  have split (i) (hi : i ∈ v.dst :: u.dst :: n.X) (hr : m.reads i) :
      i ∈ n.X ∨ ((i = v.dst ∨ i = u.dst) ∧ touches n.X m = false) := by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr ⟨.inl rfl,h.private_next m2 hv dv m3 hr⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr ⟨.inr rfl,h.private_next m1 hu du m3 hr⟩
    exact .inl hi
  have e1 := split _ cm.1 (.inl rfl)
  have e2 := split _ cm.2.1 (.inr rfl)
  have hmid : touches n.X m = false := by
    rcases e1 with ha | e
    · rcases e2 with hb | e
      · exact (Bool.false_ne_true ((noBottom m List.mem_cons_self).symm.trans
          (bottom_iff.mpr ⟨ha,hb⟩))).elim
      exact e.2
    exact e.2
  have hnot := not_or.mp (mt touches_iff.mpr (Bool.eq_false_iff.mp hmid))
  have hne := h.opt.different h.varies m m3
  have hpair := (e1.resolve_left hnot.1).1
  have hpair' := (e2.resolve_left hnot.2).1
  refine ⟨u,v,m,w,J,⟨h,he,hu,hv,du,dv,?_,hmid,hw,ho,hend,?_⟩⟩
  · rcases hpair with e | e
    · exact .inr ⟨e,hpair'.resolve_left (fun f => hne (e.trans f.symm))⟩
    exact .inl ⟨e,hpair'.resolve_right (fun f => hne (e.trans f.symm))⟩
  intro g hg
  refine ⟨?_,noBottom g (List.mem_cons_of_mem _ (List.mem_append_left _ hg))⟩
  have hn := h.counts.2.2.2.1
  have ht := touches_iff.mpr (Or.inl ha : u.a ∈ n.X ∨ u.b ∈ n.X)
  have ht' := touches_iff.mpr (Or.inl (bottom_iff.mp hv).1 : v.a ∈ n.X ∨ v.b ∈ n.X)
  rw [he] at hn
  simp only [List.filter_cons,ht,ht',hmid,hw,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false,List.filter_append,List.filter_nil,List.length_cons,List.length_append,
    List.length_nil] at hn
  cases hgg : touches n.X g
  · have := List.length_pos_of_mem (show g ∈ J.filter (fun g => !touches n.X g) from
      List.mem_filter.mpr ⟨hg,by simp [hgg]⟩)
    unfold J at this
    omega
  rfl

#print axioms FourBad.shape

end KnuthNet
