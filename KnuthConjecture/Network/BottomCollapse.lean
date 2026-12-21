import KnuthConjecture.Network.PrivateEnds

set_option autoImplicit false

/-! # The price of blocking two private trees -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

namespace Duo

variable (h : Duo n g i j r s K)
include h

theorem in_rows (run : Runs D u n) (hb : Basic n) (ho : NoPair n.R)
    (a) (ha : a ∈ K) {M : List Nat} (hm : ∀ t ∈ M, t ∈ a → t ∈ r) :
    2 ≤ (omitNames M a).length := by
  have he : a ∈ n.R.erase r := by
    have := h.perm.erase r
    rw [List.erase_cons_head] at this
    exact this.mem_iff.mpr (List.mem_cons_of_mem _ ha)
  have cut : PivotRow n i r := by
    have pr := List.perm_cons_erase h.left.row
    refine ⟨h.left.aux,h.left.row,(run.lin.square.perm pr).drop_private h.left.aux ?_⟩
    have eq := h.left.single
    rw [pr.flatten.count_eq,List.flatten_cons,List.count_append] at eq
    have := List.count_pos_iff.mpr h.left.mem
    exact List.count_eq_zero.mp (by omega)
  let L := M.filter (fun t => a.contains t)
  have eq : omitNames M a = omitNames L a := by
    apply List.filter_congr; intro t ht; simp [L,ht]
  rw [eq]
  exact cut.width hb ho run L (fun _ e => hm _ (List.mem_filter.mp e).1
    (List.contains_iff_mem.mp (List.mem_filter.mp e).2)) a he

theorem clear_aux {L : Rows} {k : Nat}
    (ht : Lin n.X (names n i j) L (external n i j)) (heq : Holds D n.v L)
    (len : L.length + 2 = n.R.length) (size : L.flatten.length + k = n.R.flatten.length)
    (run : Runs D u n) (hb : Basic n) (hu : ¬Fixed D u)
    (fi : Fixed D (n.port i)) (fg : Fixed D (n.port g.dst))
    (hm : M ⊆ n.X) (nd : M.Nodup)
    (hf : ∀ t ∈ M, t ∈ rest n i j L → Fixed D (n.port t))
    (hw : ∀ a ∈ L, 2 ≤ (omitNames M a).length) :
    ∃ m, Runs D u m ∧ m.X = omitNames M n.X ∧ m.v = n.v ∧
      m.price + k + M.length + (M.map (rest n i j L).count).sum ≤ n.price + 2 := by
  let T := omitNames M n.X
  let Y := names n i j
  let R := L.map (omitNames M)
  let P := external n i j
  let Q := omitNames M P
  have ha := ht.omit hm
  have hl : Lin T Y R Q := by
    refine ⟨ha.names,ha.rows,?_,ha.square⟩
    intro t he
    obtain ⟨hy,ne⟩ := mem_omit.mp he
    rcases List.mem_append.mp (ht.ports _ hy) with hx | hy
    · exact List.mem_append_left _ (mem_omit.mpr ⟨hx,ne⟩)
    exact List.mem_append_right _ hy
  have hv : Holds D n.v R := by
    apply heq.trim
    intro t he hne
    exact hf t (by simpa using hne) (List.mem_append_left _ he)
  obtain ⟨Z,S,lin,holds,sub,fee⟩ := prune_width_two hl hv (by
    intro a e
    obtain ⟨b,he,rfl⟩ := List.mem_map.mp e
    exact hw _ he)
  have mv : Move D n.v n.X n.Y n.R (n.P.erase j) T Z S Q := by
    refine ⟨lin,holds,fun _ e => (mem_omit.mp e).1,
      fun _ e => List.mem_of_mem_erase (List.mem_of_mem_erase (sub _ e)),?_⟩
    apply (Routes.fix fi (n.P.erase j)).trans
    apply Routes.filter
    intro t he hne
    exact hf t (by simpa using hne) (List.mem_append_right _ he)
  obtain ⟨m,run',hx,he,le⟩ := h.gate.block_move run hb hu h.one h.two h.ne fi fg mv
  refine ⟨m,run',hx,he,?_⟩
  have h1 := length_omit_sub hm nd ht.inputs
  have h2 := length_omit M (rest n i j L) nd
  have eq : R.flatten ++ Q = omitNames M (rest n i j L) := by
    unfold R Q P rest omitNames
    rw [flat_filter_names,List.filter_append]
  rw [← eq,List.length_append,rest,List.length_append] at h2
  have h5 : n.P.length = (i::j::P).length := h.ports.length_eq
  have h6 : n.linearCost + 2 * n.R.length = n.X.length + n.R.flatten.length + n.P.length :=
    run.lin.formula hb.normal.paid
  have h7 : R.length = L.length := List.length_map _
  change T.length + M.length = n.X.length at h1
  simp only [P,List.length_cons] at h5
  unfold rest
  omega

/-- A fixed primary saves all its occurrences outside the two rows.
A primary with no such occurrence can also be dropped. -/
theorem clear (run : Runs D u n) (hb : Basic n) (hu : ¬Fixed D u)
    (fi : Fixed D (n.port i)) (fg : Fixed D (n.port g.dst))
    (hm : M ⊆ n.X) (nd : M.Nodup)
    (hf : ∀ t ∈ M, t ∈ rest n i j K → Fixed D (n.port t))
    (hw : ∀ a ∈ K, 2 ≤ (omitNames M a).length) :
    ∃ m, Runs D u m ∧ m.X = omitNames M n.X ∧ m.v = n.v ∧
      m.price + r.length + s.length + M.length + (M.map (rest n i j K).count).sum ≤ n.price + 2 := by
  have len := h.perm.length_eq
  have size := h.perm.flatten.length_eq
  simp only [List.flatten_cons,List.length_append,List.length_cons] at len size
  simpa only [Nat.add_assoc] using h.clear_aux (k := r.length + s.length)
    (h.lin run) (run.holds.subset (fun _ e => h.tailsub e))
    (by omega) (by omega) run hb hu fi fg hm nd hf hw

#print axioms clear

end Duo
end KnuthNet
