import KnuthConjecture.Network.TriDegree

set_option autoImplicit false

/-! # All but one gate are accounted for when a pair is held fixed -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {a b c : Group} {k : Int} {g : Box}

open Agreement

def rest (a : Group) (p : Box → Bool) (g : Box) :=
  !avoids a g && !p g

theorem count_rest {p : Box → Bool} (only : ∀ g, p g = true → g.conj = false) :
    (G.filter (avoids a)).length + (G.filter p).length +
      (G.filter (rest a p)).length = G.length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    have ne (h : p g = true) : avoids a g = false := by simp [avoids,only _ h]
    cases t : p g
    · cases e : avoids a g <;> simp [rest,t,e] <;> omega
    simp [rest,t,ne t]
    omega

theorem rest_of (h : g.reads i) (hi : i ∈ a.names) {p : Box → Bool} (off : p g = false) :
    rest a p g = true := by
  rcases h with rfl|rfl <;> simp [rest,avoids,off,hi]

theorem one {L : Program} {t : Box} (len : L.length ≤ 1) (mg : g ∈ L) (mt : t ∈ L) : g = t := by
  match L with
  | [] => contradiction
  | [x] => exact (List.mem_singleton.mp mg).trans (List.mem_singleton.mp mt).symm
  | x :: y :: R => simp at len

namespace Pattern

variable (h : Pattern D s v U G o a b c k)
include h

theorem count (hb : b.paired = true) {p : Box → Bool}
    (only : ∀ g, p g = true → g.conj = false) (le : 2 ≤ (G.filter p).length) :
    (G.filter (rest a p)).length + 1 ≤ a.names.length := by
  have n := h.perm.length_eq
  simp only [List.length_append] at n
  have := h.size
  have := h.away hb
  have := count_rest (a := a) (G := G) only
  omega

theorem only (g : Box) : h.comparisons g = true → g.conj = false := by
  cases t : g.conj <;> simp [comparisons,crossing,t]

theorem not_used (hi : i ∈ marked a b c) (r : g.reads i) : h.comparisons g = false := by
  have := h.still hi
  rcases r with rfl|rfl <;> simp [comparisons,crossing,this]

theorem reader (hi : i ∈ marked a b c) : ∃ g ∈ G, g.reads i := by
  have hu := h.split.symm.subset (List.mem_append_right _ hi)
  rcases of_ref (h.used _ hu) with rfl|q
  · obtain ⟨p,hp⟩ := h.edge_const hi
    obtain ⟨e,he⟩ := h.result
    have eq (t) : xor (agree3 (X t) (Y t) (Z t)) p = e := by
      have z := he _ (h.valid (face a b c t))
      change xor (s _) (v _ i) = _ at z
      rw [h.edge_value,answer.eq h.tight.1,hp] at z
      exact z
    have no := Bool.xor_left_inj.mp ((eq (corner false)).trans (eq (true,false,false)).symm)
    exact (Bool.false_ne_true no.symm).elim
  exact q

theorem forced (ha : a.paired = true) (hb : b.paired = true)
    {p : Box → Bool} (only : ∀ g, p g = true → g.conj = false)
    (le : 2 ≤ (G.filter p).length)
    (hg : g ∈ G) (off : rest a p g = true)
    (skip : ∀ t, t ∈ G → t.reads a.right → p t = false) :
    g.reads a.right := by
  have len := h.count hb only le
  simp [Group.names,Group.rest,ha] at len
  obtain ⟨t,mt,rt⟩ := h.reader (i := a.right)
    (by simp [marked,Group.rest,ha])
  have m : a.right ∈ a.names := by simp [Group.names,Group.rest,ha]
  have e := one (L := G.filter (rest a p)) (by omega)
    (List.mem_filter.mpr ⟨hg,off⟩) (List.mem_filter.mpr ⟨mt,rest_of rt m (skip t mt rt)⟩)
  exact e.symm ▸ rt

end Pattern

end KnuthNet.Restriction.Three
