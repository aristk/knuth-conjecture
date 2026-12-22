import KnuthConjecture.Network.Variation
import KnuthConjecture.Network.PrimarySaving

set_option autoImplicit false

/-! # Operand restrictions in a complementary-row calculation -/

namespace KnuthNet.TableSearch.Variation

open KnuthMatrix

variable {M f : Nat → Nat} {n : Net} {G : Program} {o t : Nat}
  {F L U : List Nat} {front : Bool} {D : Domain} {s : Sig} {e : Samples D s t} {v : Values}

theorem unrestricted : Schedule false front F (fun _ => 0) f G o := by
  induction G generalizing front F f with
  | nil => trivial
  | cons g G ih =>
    rw [Schedule]
    refine ⟨⟨by simp,by simp,by simp,by simp,by simp,by simp⟩,rfl,fun _ _ => ?_⟩
    rw [show next (fun _ => 0) g.a g.b = fun _ => 0 by funext; simp [next]]
    exact ih

theorem plain {d : Nat} (h : Active D s U G v o) (he : Displays e v U f)
    (len : G.length ≤ d) (perm : L.Perm (U.map f)) (bad : Failed e v G) :
    scan false t d true [] false (L.map (pack 0)) = true := by
  apply scan_ok h he len _ (M := fun _ => 0) (fun _ => by decide) unrestricted (.inl bad)
  rw [show painted (fun _ => 0) f = pack 0 ∘ f from rfl,← List.map_map]
  exact perm.map _

private theorem legal (out : ∀ g ∈ G, M g.dst = 0)
    (cost : ∀ g ∈ G, g.conj = true → M g.a + M g.b ≤ 1)
    (once : ∀ g ∈ G, g.conj = true → ∀ i, g.reads i → M i ≠ 0 → (refs G o).count i = 1) :
    Schedule false front F M f G o := by
  induction G generalizing front F M f with
  | nil => trivial
  | cons g G ih =>
    have low (i) (hi : g.reads i) (hm : i ∈ refs G o) :
        2 ≤ (refs (g :: G) o).count i := by
      have := List.count_pos_iff.mpr hm
      rcases hi with rfl | rfl <;> simp only [refs,List.count_cons,beq_self_eq_true,ite_true] <;> omega
    rw [Schedule]
    refine ⟨⟨cost g List.mem_cons_self,?_,by simp,by simp,by simp,by simp⟩,
      out _ List.mem_cons_self,fun _ _ => ?_⟩
    · intro hc i hi hm
      apply Classical.byContradiction
      intro hn
      have := once _ List.mem_cons_self hc i hi hn
      have := low _ hi hm
      omega
    have unchanged (r) (hr : r ∈ G) (hc : r.conj = true) (i) (hi : r.reads i) :
        next M g.a g.b i = M i ∧ (M i ≠ 0 → (refs G o).count i = 1) := by
      by_cases hn : M i = 0
      · simp [next,hn]
      have h := once r (List.mem_cons_of_mem _ hr) hc i hi hn
      have mem : i ∈ refs G o := hi.elim (fun h => h ▸ (box_refs hr o).1)
        (fun h => h ▸ (box_refs hr o).2)
      have ne : ¬g.reads i := fun hi => by have := low _ hi mem; omega
      obtain ⟨ha,hb⟩ := not_or.mp ne
      simp [refs,Ne.symm ha,Ne.symm hb] at h
      exact ⟨by simp [next,ha,hb],fun _ => h⟩
    apply ih
    · intro r hr
      simp [next,out r (List.mem_cons_of_mem _ hr)]
    · intro r hr hc
      rw [(unchanged r hr hc _ (.inl rfl)).1,(unchanged r hr hc _ (.inr rfl)).1]
      exact cost _ (List.mem_cons_of_mem _ hr) hc
    intro r hr hc i hi
    rw [(unchanged r hr hc i hi).1]
    exact (unchanged r hr hc i hi).2

theorem marked {d : Nat} (h : Active D s n.X n.G n.v n.o) (he : Displays e n.v n.X f)
    (len : n.G.length ≤ d) (perm : L.Perm (n.X.map f)) (bad : Failed e n.v n.G)
    (ha : AndPorts n) (empty : n.R = []) :
    scan false t d true [] false (L.map (pack 1)) = true := by
  let M i := (n.X.contains i).toNat
  have one (i) (hi : i ∈ n.X) : M i = 1 := by simp [M,hi]
  apply scan_ok h he len _ (M := M) (by intro i; unfold M; cases n.X.contains i <;> decide)
    _ (.inl bad)
  · have eq (i) (hi : i ∈ n.X) : painted M f i = pack 1 (f i) := by rw [painted,one _ hi]
    rw [List.map_congr_left eq]
    simpa [List.map_map,Function.comp_def] using perm.map (pack 1)
  apply legal
  · intro g hg
    have hn : g.dst ∉ n.X := fun e => h.chain.sep e (mem_ids.mpr ⟨_,hg,rfl⟩)
    simp [M,hn]
  · intro g hg hc
    by_cases h1 : g.a ∈ n.X
    · have h2 : g.b ∉ n.X := fun e =>
        h.different _ hg ((ha _ hg hc _ h1 (.inl rfl)).2 _ e (.inr rfl)).symm
      simp [M,h1,h2]
    by_cases h2 : g.b ∈ n.X <;> simp [M,h1,h2]
  intro g hg hc i hi hn
  have hx : i ∈ n.X := Classical.byContradiction (fun e => hn (by simp [M,e]))
  have := (ha _ hg hc _ hx hi).1
  rwa [n.degree (List.mem_append_left _ hx),empty,List.flatten_nil,List.count_nil,Nat.zero_add] at this

#print axioms plain
#print axioms marked

end KnuthNet.TableSearch.Variation
