import KnuthConjecture.Network.SplitRank

set_option autoImplicit false

/-! # Two independent invisible shifts -/

namespace KnuthNet

open KnuthChart KnuthMatrix

variable {σ : State145} {n : Net} {a : Nat → Nat} {z u w : Bits} {i j r t : Nat}

theorem Invisible.nonzero (h : Invisible σ n a z) (hi : Inst37 σ)
    (hn : z ≠ fun _ => false) : ∃ i ∈ σ.Re, z i = true := by
  obtain ⟨i, hm, he⟩ := h.shift.nonzero (inst11_of_inst37 hi) hn
  exact ⟨i, real_of_mem hi (hi.normal.pivotsSub _ hm), he⟩

theorem Equality.four (h : Equality σ n a) (hz : Invisible σ n a z)
    (hn : z ≠ fun _ => false) (hu : Shift σ u)
    (hr : ∀ x, σ.Dom x → target σ x = target σ (xorDir x u))
    (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (hui : i ∉ n.X.map a) (huj : j ∉ n.X.map a)
    (hne : u i ≠ u j) (he : z i = z j) :
    z i = true ∧ ∃ r t, FourSupport σ z i j r t := by
  obtain ⟨_, _, _, e⟩ := h.reads.neutral h.inst h.fit hu hr hi hj hui huj hne
  exact e.four h hi hj hz he hn

/-- A name changed by the first of two shifts and fixed by the second. -/
structure Side (σ : State145) (z u : Bits) (i : Nat) : Prop where
  mem : i ∈ σ.Re
  moves : z i = true
  fixed : u i = false

structure Twins (σ : State145) (z u : Bits) (i r : Nat) : Prop where
  first : Side σ z u i
  second : Side σ z u r
  ne : r ≠ i
  cover : ∀ q, Side σ z u q → q = i ∨ q = r

theorem Side.ne (hi : Side σ z u i) (hj : Side σ u z j) : i ≠ j :=
  fun eq => Bool.false_ne_true (hj.fixed.symm.trans (eq ▸ hi.moves))

theorem Side.add (hi : Side σ z u i) : Side σ (xorDir z u) u i :=
  ⟨hi.mem, by simp [xorDir, hi.moves, hi.fixed], hi.fixed⟩

theorem Side.of_add (hi : Side σ (xorDir z u) u i) : Side σ z u i :=
  ⟨hi.mem, by simpa [xorDir, hi.fixed] using hi.moves, hi.fixed⟩

theorem Side.both (hi : Side σ u (xorDir z u) i) : z i = true :=
  (bxor_false145 hi.fixed).trans hi.moves

/-- The selected coordinates evaluate to (1,0) and (0,1). -/
structure Plane (σ : State145) (n : Net) (a : Nat → Nat) (z u : Bits) (i j : Nat) : Prop where
  eq : Equality σ n a
  left : Invisible σ n a z
  right : Invisible σ n a u
  fst : Side σ z u i
  snd : Side σ u z j

namespace Plane

theorem independent (h : Plane σ n a z u i j) (hw : Invisible σ n a w)
    (hi : w i = false) (hj : w j = false) : w = fun _ => false := by
  apply Classical.byContradiction
  intro hn
  have he := (h.eq.four hw hn h.left.shift (h.left.period h.eq.reads h.eq.fit)
    h.fst.mem h.snd.mem (h.left.unread h.fst.moves) (h.right.unread h.snd.moves)
    (by rw [h.fst.moves, h.snd.fixed]; decide) (hi.trans hj.symm)).1
  exact Bool.false_ne_true (hi.symm.trans he)

/-- A real coordinate fixed by both shifts must be a read. -/
theorem read (h : Plane σ n a z u i j) (ht : t ∈ σ.Re)
    (hz : z t = false) (hu : u t = false) : t ∈ n.X.map a := by
  apply Classical.byContradiction
  intro hn
  have hn' : u ≠ fun _ => false :=
    fun e => Bool.false_ne_true ((congrFun e j).symm.trans h.snd.moves)
  have he := (h.eq.four h.right hn' h.left.shift (h.left.period h.eq.reads h.eq.fit)
    ht h.fst.mem hn (h.left.unread h.fst.moves) (by rw [hz, h.fst.moves]; decide)
    (hu.trans h.fst.fixed.symm)).1
  exact Bool.false_ne_true (hu.symm.trans he)

theorem twins (h : Plane σ n a z u i j) :
    ∃ r t, Twins σ z u i r ∧ Twins σ u z j t ∧ SameSum σ i j r t := by
  have hi : xorDir z u i = true := by simp [xorDir, h.fst.moves, h.fst.fixed]
  have hj : xorDir z u j = true := by simp [xorDir, h.snd.moves, h.snd.fixed]
  have hn : xorDir z u ≠ fun _ => false := fun e => Bool.false_ne_true ((congrFun e i).symm.trans hi)
  obtain ⟨_, r, t, hs⟩ := h.eq.four (h.left.add h.right) hn h.left.shift
    (h.left.period h.eq.reads h.eq.fit) h.fst.mem h.snd.mem (h.left.unread h.fst.moves)
    (h.right.unread h.snd.moves) (by rw [h.fst.moves, h.snd.fixed]; decide) (hi.trans hj.symm)
  obtain ⟨r, t, hs, hr, ht⟩ : ∃ r t, FourSupport σ (xorDir z u) i j r t ∧
      z r = true ∧ z t = false := by
    have hh := hs.sum _ h.left.shift
    rw [h.fst.moves, h.snd.fixed] at hh
    cases er : z r <;> cases et : z t <;> simp [er, et] at hh
    · exact ⟨t, r, hs.swap, et, er⟩
    · exact ⟨r, t, hs, er, et⟩
  have hr' : Side σ z u r := ⟨hs.left, hr, by simpa [xorDir, hr] using hs.moved.1⟩
  have ht' : Side σ u z t := ⟨hs.right, by simpa [xorDir, ht] using hs.moved.2, ht⟩
  refine ⟨r, t, ⟨h.fst, hr', hs.fresh.1, ?_⟩, ⟨h.snd, ht', hs.fresh.2.2.2, ?_⟩, hs.sum⟩
  · intro q hq
    simpa [hq.ne h.snd, hq.ne ht'] using hs.cover q hq.mem hq.add.moves
  intro q hq
  have hh : xorDir z u q = true := by simp [xorDir, hq.moves, hq.fixed]
  simpa [hq.ne h.fst, hq.ne hr'] using hs.cover q hq.mem hh

theorem other (h : Plane σ n a z u i j) (hr : Twins σ z u i r)
    (hc : Side σ u (xorDir z u) t) :
    ∃ s, Twins σ u (xorDir z u) t s ∧ SameSum σ i t r s := by
  have h' : Plane σ n a (xorDir z u) u i t :=
    ⟨h.eq, h.left.add h.right, h.right, h.fst.add, hc⟩
  obtain ⟨r', s, hr', hs, he⟩ := h'.twins
  have er := (hr.cover r' hr'.second.of_add).resolve_left hr'.ne
  exact ⟨s, hs, er ▸ he⟩

#print axioms twins
#print axioms other

end Plane
end KnuthNet
