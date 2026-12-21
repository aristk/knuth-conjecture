import KnuthConjecture.Network.FullFace

set_option autoImplicit false

/-! # A triangle cannot be the only one on two aligned parallel faces -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {x y z : Bits}
    {q i j p u v w : Nat} {l t : Sig} {b : Bool} {W : List Nat}

theorem Aligned.one_triangle (h : Aligned τ) (hi : Inst37 τ)
    (hd : Direct τ u i j) (hw : τ.Re.Perm (u::i::j::W))
    (hl : ∀ t ∈ W, Isolated τ t) : (bias τ + signZ (triple τ u i j)) % 3 = 0 := by
  obtain ⟨c,hc,he⟩ := h.balance
  have eq (s) (e : s ∈ [u,i,j]) : c s = signZ (triple τ u i j) :=
    (hc _ (hd.rel.real _ e)).unique (hd.adjust hi e) hi (hd.rel.real _ e)
  have no (s) (e : s ∈ W) : c s = 0 :=
    (hc _ (hw.mem_iff.mpr (by simp [e]))).1 (hl s e)
  have hz : (W.map c).sum = 0 := by
    rw [List.map_congr_left no]
    exact (show ∀ L : List Nat, (L.map (fun _ => (0 : Int))).sum = 0 by
      intro L; induction L <;> simp_all) W
  rw [sum_map_perm_int145 _ hw] at he
  simp only [List.map_cons,List.sum_cons,eq u (by simp),eq i (by simp),eq j (by simp),hz] at he
  omega

namespace FullFace
variable (h : FullFace σ τ t b)
include h

theorem transfer_flip {d : Bool} (k : FullFace σ ρ t d) (hp : FlipPair τ i j) :
    FlipPair ρ i j := by
  obtain ⟨z,hz,hi,hj,he⟩ := hp
  exact ⟨_,k.on_plane (Shift.lift hz h.sub.dom) (h.zero hz),hi,hj,fun _ e =>
    he _ (h.perm.mem_iff.mp (k.old _ e))⟩

theorem transfer_direct {d : Bool} (k : FullFace σ ρ t d) (hd : Direct τ u i j) :
    Direct ρ u i j :=
  ⟨h.parallel k hd.rel,h.transfer_flip k hd.left,h.transfer_flip k hd.right⟩

theorem second (k : FullFace σ ρ t (!b)) (ha : Aligned τ) (ha' : Aligned ρ)
    (hd : Direct τ u i j) : ∃ w ∈ τ.Re, ¬Isolated τ w ∧ w ∉ [u,i,j] := by
  obtain ⟨W,hw⟩ := hd.rel.remainder
  have hon : ρ.Re.Perm (u::i::j::W) := (k.perm.symm.trans h.perm).trans hw
  have out (s) (e : s ∈ W) : s ∉ [u,i,j] := by
    have nd := hw.nodup_iff.mp h.clean.normal.Renodup
    simp at nd
    rintro hh
    simp at hh
    rcases hh with rfl | rfl | rfl <;> simp_all
  apply Classical.byContradiction
  intro hn
  have lone (s) (e : s ∈ W) : Isolated τ s :=
    Classical.byContradiction fun he => hn ⟨_,hw.mem_iff.mpr (by simp [e]),he,out _ e⟩
  have lone' (s) (e : s ∈ W) : Isolated ρ s := by
    apply Classical.byContradiction
    intro he
    obtain ⟨_,_,hr⟩ := triangle_of_linked k.clean (hon.mem_iff.mpr (by simp [e])) he
    exact (k.parallel h hr).not_isolated (lone _ e)
  have he := ha.one_triangle h.clean hd hw lone
  have he' := ha'.one_triangle k.clean (h.transfer_direct k hd) hon lone'
  rw [h.opposite k hd.rel] at he'
  have := h.constant.trans k.constant.symm
  cases e : triple τ u i j <;> simp [e,signZ] at he he' <;> omega

end FullFace

#print axioms FullFace.second
end KnuthChart
