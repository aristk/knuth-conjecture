import KnuthConjecture.Network.BlockedPlan

set_option autoImplicit false

/-! # Two private linear outputs at a first AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

structure PrivateEnd (n : Net) (i : Nat) (r : Row) : Prop where
  aux : i ∈ n.Y
  row : r ∈ n.R
  mem : i ∈ r
  single : n.R.flatten.count i = 1
  port : n.P.count i = 1

structure Duo (n : Net) (g : Box) (i j : Nat) (r s : Row) (K : Rows) : Prop where
  left : PrivateEnd n i r
  right : PrivateEnd n j s
  gate : FirstAnd n g
  one : g.reads i
  two : g.reads j
  ne : i ≠ j
  perm : n.R.Perm (r::s::K)

theorem PrivateEnd.degree (h : PrivateEnd n i r) : n.d i = 2 := by
  rw [Net.d,Net.L,List.count_append,h.single,h.port]

theorem PrivateEnd.only (h : PrivateEnd n i r) (hs : s ∈ n.R) (hm : i ∈ s) : s = r := by
  apply Classical.byContradiction
  intro hn
  have hh := h.single
  rw [(List.perm_cons_erase h.row).flatten.count_eq,List.flatten_cons,List.count_append] at hh
  have := List.count_pos_iff.mpr h.mem
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr
    ⟨_,(List.mem_erase_of_ne hn).mpr hs,hm⟩)
  omega

theorem PrivateEnd.separate (h : PrivateEnd n i r) (hr : Runs D u n) (hy : j ∈ n.Y)
    (hj : n.R.flatten.count j = 1) (hne : i ≠ j) : j ∉ r :=
  separate_columns hr.lin hy h.aux hne.symm hj h.single h.row h.mem

theorem PaidFront.private_end (h : PaidFront σ n a q l) (hg : FirstAnd n g)
    (hi : g.reads i) : ∃ r, PrivateEnd n i r := by
  obtain ⟨hy,h1,h2⟩ := h.private_output hg hi
  obtain ⟨r,hr,hm⟩ := List.mem_flatten.mp (h.opt.run.lin.square.det.mem hy)
  exact ⟨r,hy,hr,hm,h1,h2⟩

theorem PaidFront.duo (h : PaidFront σ n a q l) (hg : FirstAnd n g) :
    ∃ r s K, Duo n g g.a g.b r s K := by
  obtain ⟨r,hr⟩ := h.private_end hg (.inl rfl)
  obtain ⟨s,hs⟩ := h.private_end hg (.inr rfl)
  have ne := h.opt.different h.varies g hg.gate
  have nr : s ≠ r := fun e => hr.separate h.opt.run hs.aux hs.single ne (e ▸ hs.mem)
  exact ⟨r,s,_,hr,hs,hg,.inl rfl,.inr rfl,ne,(List.perm_cons_erase hr.row).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne nr).mpr hs.row)).cons r)⟩

namespace Duo

variable (h : Duo n g i j r s K)
include h

theorem swap : Duo n g j i s r K :=
  ⟨h.right,h.left,h.gate,h.two,h.one,h.ne.symm,h.perm.trans (List.Perm.swap _ _ _)⟩

theorem tail : i ∉ K.flatten ∧ j ∉ K.flatten := by
  have hi := h.left.single
  have hj := h.right.single
  rw [h.perm.flatten.count_eq,List.flatten_cons,List.flatten_cons,List.count_append,
    List.count_append] at hi hj
  have := List.count_pos_iff.mpr h.left.mem
  have := List.count_pos_iff.mpr h.right.mem
  exact ⟨List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩

theorem tailsub : K ⊆ n.R :=
  fun _ e => h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))

theorem ports : n.P.Perm (j :: i :: without i (n.P.erase j)) := by
  have ne := h.ne
  have hj := List.perm_cons_erase (h.gate.port h.two)
  have hi := (List.mem_erase_of_ne ne).mpr (h.gate.port h.one)
  have he := h.left.port
  rw [hj.count_eq,List.count_cons,ite_eq_right (by simp [ne.symm])] at he
  rw [← erase_single he]
  exact hj.trans ((List.perm_cons_erase hi).cons j)

abbrev external (n : Net) (i j : Nat) := without i (n.P.erase j)
abbrev names (n : Net) (i j : Nat) := (n.Y.erase i).erase j
abbrev rest (n : Net) (i j : Nat) (K : Rows) := K.flatten ++ external n i j

theorem positions : n.L.Perm (r ++ s ++ [j,i] ++ rest n i j K) := by
  unfold rest
  apply List.Perm.trans (h.perm.flatten.append h.ports)
  simp only [List.flatten_cons,List.append_assoc,List.cons_append,List.nil_append]
  exact (List.perm_middle.trans ((List.perm_middle).cons _)).append_left _ |>.append_left _

theorem count (run : Runs D u n) (hx : x ∈ n.X) : r.count x + s.count x + (rest n i j K).count x = n.d x := by
  have e := h.positions.count_eq x
  simp only [List.count_append,List.count_cons,List.count_nil] at e
  change _ = n.L.count x
  rw [rest,List.count_append]
  simp only [ite_eq_right (by simp [(run.lin.sep hx h.right.aux).symm] : ¬(j == x) = true),
    ite_eq_right (by simp [(run.lin.sep hx h.left.aux).symm] : ¬(i == x) = true)] at e
  omega

theorem lin (run : Runs D u n) : Lin n.X (names n i j) K (external n i j) := by
  obtain ⟨hi,hj⟩ := h.tail
  have e : j ∉ external n i j := by
    intro he
    have hu := (List.mem_filter.mp he).1
    have := h.right.port
    rw [(List.perm_cons_erase (h.gate.port h.two)).count_eq,List.count_cons] at this
    have := List.count_pos_iff.mpr hu
    simp_all only [beq_self_eq_true,ite_true]
    omega
  have sub : (external n i j).Sublist n.P := List.filter_sublist.trans List.erase_sublist
  have hl := ((Simplifies.refl run.lin run.holds).perm h.perm).lin.fewer_ports sub
  have no := h.right.separate run h.left.aux h.left.single h.ne.symm
  have hk := (hl.1.drop_private h.left.aux
    (by simpa using And.intro no hi) (by simp [external,without])).1
  exact (hk.drop_private ((List.mem_erase_of_ne h.ne.symm).mpr h.right.aux) hj e).1

#print axioms lin

end Duo
end KnuthNet
