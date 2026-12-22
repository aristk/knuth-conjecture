import KnuthConjecture.Network.QuartetTwo

set_option autoImplicit false

/-! # Four independent XOR contributions at each end of the circuit -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

open TableSearch Restriction.Block

variable {σ : State145} {n : Net} {a : Nat → Nat} {i j : Nat} {g : Box} {G : Program}
    {p : Bool} (h : Ordinary σ n a)
include h

def xors (G : Program) := G.filter (fun g => !g.conj)

theorem Ordinary.incoming_rank (only : ∀ j ∈ n.X, AndInput n j → j = i)
    (rigid : ¬Symmetry σ n a) : 4 ≤ ((xors n.G).filter (touches n.X)).length := by
  let L := coord (a i) :: ((xors n.G).filter (touches n.X)).map (contribution n.X a)
  have lin (k) : BoolLinearForm (primaryPart n.X a k) := by
    unfold primaryPart
    split
    · exact coordinateEvaluation_boolLinear _
    exact ⟨rfl,fun _ _ => rfl⟩
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨z,hz,ne,zero⟩ := short_kernel h.inst (L := L) (by
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact coordinateEvaluation_boolLinear _
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    exact linear_xor (lin _) (lin _)) (by simp [L,h.dim];omega)
  let w k := primaryPart n.X a k z
  apply rigid
  refine ⟨z,hz,ne,w,⟨by simp [h.rows],?_⟩,fun k mk => by simp [w,primaryPart,mk,coord]⟩
  have off (k) (mk : k ∉ n.X) : w k = false := by simp [w,primaryPart,mk]
  intro t ht
  have dst : w t.dst = false := off _ (fun m => h.run.chain.sep m (mem_ids.mpr ⟨_,ht,rfl⟩))
  by_cases hand : t.conj = true
  · have fixed (k) (read : t.reads k) : w k = false := by
      by_cases mk : k ∈ n.X
      · have val : coord (a i) z = false := zero _ List.mem_cons_self
        unfold w primaryPart
        rw [ite_eq_left mk,only k mk ⟨t,ht,hand,read⟩,val]
      exact off _ mk
    have l := fixed _ (.inl rfl)
    have r := fixed _ (.inr rfl)
    exact ⟨by rw [dst,l,r];rfl,fun _ => ⟨l,r⟩⟩
  refine ⟨dst.trans (Eq.symm ?_),fun e => (hand e).elim⟩
  by_cases touch : touches n.X t = true
  · have mt : t ∈ xors n.G := List.mem_filter.mpr ⟨ht,by simp [hand]⟩
    exact zero _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨mt,touch⟩,rfl⟩))
  rw [touches_iff,not_or] at touch
  rw [off _ touch.1,off _ touch.2];rfl

theorem Ordinary.outgoing_rank (only : ∀ j ∈ n.X, AndInput n j → j = i)
    (rigid : ¬Symmetry σ n a) (f : Box → Bool)
    (use : ∀ g ∈ xors n.G, AndInput n g.dst → f g = true) :
    4 ≤ ((xors n.G).filter f).length := by
  obtain ⟨b,m⟩ := h.opt.run.masks h.empty a
  let L := b i :: ((xors n.G).filter f).map (fun t => b t.dst)
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨z,hz,ne,zero⟩ := short_kernel h.inst (L := L) (by
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact m.linear _
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    exact m.linear _) (by simp [L,h.dim];omega)
  apply rigid
  apply m.symmetry hz ne
  intro t ht hand
  have fixed (k) (read : t.reads k) : b k z = false := by
    have ad : AndInput n k := ⟨_,ht,hand,read⟩
    rcases List.mem_append.mp (h.run.chain.cover _ (read.ref ht n.o)) with mk|mk
    · rw [only k mk ad];exact zero _ List.mem_cons_self
    obtain ⟨u,hu,rfl⟩ := mem_ids.mp mk
    by_cases and : u.conj = true
    · rw [m.rule _ hu,ite_eq_left and]
    have mu : u ∈ xors n.G := List.mem_filter.mpr ⟨hu,by simp [and]⟩
    exact zero _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨u,List.mem_filter.mpr ⟨mu,use u mu ad⟩,rfl⟩))
  exact ⟨fixed _ (.inl rfl),fixed _ (.inr rfl)⟩

theorem Ordinary.layout (only : ∀ j ∈ n.X, AndInput n j → j = i)
    (rigid : ¬Symmetry σ n a) (len : n.G.length ≤ 7) :
    (n.G.filter Box.conj).length = 3 ∧ ∀ g ∈ n.G, g.conj = false →
      (g.a ∈ n.X ∨ g.b ∈ n.X) ∧ AndInput n g.dst := by
  classical
  let feeds (g : Box) := decide (AndInput n g.dst)
  have incoming := h.incoming_rank only rigid
  have outgoing := h.outgoing_rank only rigid feeds (by simp [feeds])
  have high := List.length_filter_le (touches n.X) (xors n.G)
  have high' := List.length_filter_le feeds (xors n.G)
  have items := (List.filter_append_perm Box.conj n.G).length_eq
  rw [List.length_append] at items
  obtain ⟨_,m⟩ := h.opt.run.masks h.empty a
  have cnt := m.and_bound h.inst rigid h.opt.run
  rw [h.dim] at cnt
  have sum : (n.G.filter Box.conj).length + (xors n.G).length = n.G.length := items
  refine ⟨by omega,?_⟩
  intro t ht ex
  have mem : t ∈ xors n.G := List.mem_filter.mpr ⟨ht,by simp [ex]⟩
  exact ⟨touches_iff.mp (List.length_filter_eq_length_iff.mp
    (show ((xors n.G).filter (touches n.X)).length = (xors n.G).length by omega) _ mem),
    of_decide_eq_true (List.length_filter_eq_length_iff.mp
    (show ((xors n.G).filter feeds).length = (xors n.G).length by omega) _ mem)⟩

#print axioms Ordinary.layout

end KnuthNet.Six
