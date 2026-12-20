import KnuthConjecture.Network.PrimaryMasks

set_option autoImplicit false

/-! # Counting masks using only gates with more than one reader -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {X B : List Nat} {G : Program} {o : Nat}

private theorem repeated_count (P U : List Nat) :
    let S := U.filter (fun i => decide (2 ≤ P.count i))
    S.length + (S.map (fun i => P.count i)).sum ≤ 3 * excess P U 1 := by
  induction U with
  | nil => simp [excess]
  | cons i U ih =>
    simp only [List.filter_cons, excess, List.map_cons, List.sum_cons] at ih ⊢
    split
    · rename_i h
      have := of_decide_eq_true h
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    omega

private def primaryAnd (X : List Nat) (g : Box) := g.conj && touches X g

private theorem primary_count (h : ∀ g ∈ G, primaryAnd X g = true → g.a ∈ B ∨ g.b ∈ B) :
    (G.filter (primaryAnd X)).length ≤ ((refs G o).filter B.contains).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have hh := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))
    have hg := h g List.mem_cons_self
    simp only [refs, List.filter_cons]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> try omega
    rename_i ha hb hc
    exact ((not_or.mpr ⟨mt List.contains_iff_mem.mpr hb, mt List.contains_iff_mem.mpr hc⟩)
      (hg ha)).elim

def interior (X : List Nat) (G : Program) := (G.filter (fun g => !touches X g)).filter Box.conj

theorem interior_le (X : List Nat) (G : Program) :
    (interior X G).length + (G.filter (touches X)).length ≤ G.length := by
  have := (List.filter_append_perm (touches X) G).length_eq
  rw [List.length_append] at this
  have := List.length_filter_le Box.conj (G.filter (fun g => !touches X g))
  unfold interior
  omega

/-- Count a pair of forms for every gate with no primary operands.
    For the other AND gates, count each branching name only once. -/
theorem Partner.cover (hp : Partner X G o) (hn : (ids G).Nodup) :
    ∃ W, CoversAnd G W ∧
      (W.length ≤ 2 * (interior X G).length ∨
      (∃ i ∈ X, i ∈ W) ∧ W.length ≤ 2 * (interior X G).length + 3 * excess (refs G o) (ids G) 1) := by
  let H := interior X G
  let A := G.filter (primaryAnd X)
  let B := branches G o
  let U := H.map Box.a ++ H.map Box.b
  let pick (g : Box) := if g.a ∈ X then g.a else g.b
  have hu : U.length = 2 * (interior X G).length := by simp [U, H, Nat.two_mul]
  have sub (g) (hg : g ∈ G) (hc : g.conj = true) :
      g.a ∈ U ∧ g.b ∈ U ∨ g ∈ A := by
    by_cases hm : touches X g = true
    · exact .inr (List.mem_filter.mpr ⟨hg, Bool.and_eq_true_iff.mpr ⟨hc, hm⟩⟩)
    have h : g ∈ H := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hg, by simp [hm]⟩, hc⟩
    exact .inl ⟨List.mem_append_left _ (List.mem_map.mpr ⟨g, h, rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨g, h, rfl⟩)⟩
  by_cases ha : A = []
  · exact ⟨U, fun g hg hc => (sub g hg hc).resolve_right (by simp [ha]), .inl (by omega)⟩
  have edge (g) (hg : g ∈ A) : pick g ∈ X ∧
      ((pick g = g.a ∧ g.b ∈ B) ∨ (pick g = g.b ∧ g.a ∈ B)) := by
    obtain ⟨h, he⟩ := List.mem_filter.mp hg
    obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp he
    unfold pick
    split
    · rename_i hx
      exact ⟨hx, .inl ⟨rfl, (hp _ h hc).1 hx⟩⟩
    rename_i hx
    have hx' := (touches_iff.mp ht).resolve_left hx
    exact ⟨hx', .inr ⟨rfl, (hp _ h hc).2 hx'⟩⟩
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil A ha
  refine ⟨U ++ (A.map pick ++ B), ?_, .inr ⟨⟨_, (edge _ hg).1,
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hg, rfl⟩))⟩, ?_⟩⟩
  · intro j hj hc
    rcases sub j hj hc with ⟨h, h'⟩ | he
    · exact ⟨List.mem_append_left _ h, List.mem_append_left _ h'⟩
    have hm : pick j ∈ A.map pick := List.mem_map.mpr ⟨j, he, rfl⟩
    rcases (edge j he).2 with ⟨eq, h⟩ | ⟨eq, h⟩
    · rw [eq] at hm
      exact ⟨List.mem_append_right _ (List.mem_append_left _ hm),
        List.mem_append_right _ (List.mem_append_right _ h)⟩
    rw [eq] at hm
    exact ⟨List.mem_append_right _ (List.mem_append_right _ h),
      List.mem_append_right _ (List.mem_append_left _ hm)⟩
  have hc : A.length ≤ ((refs G o).filter B.contains).length := by
    apply primary_count
    exact fun j hj ht => ((edge _ (List.mem_filter.mpr ⟨hj, ht⟩)).2.symm.imp And.right And.right)
  rw [← count_over_subset (show B.Nodup from hn.filter _)] at hc
  have hr : B.length + (B.map ((refs G o).count ·)).sum ≤ 3 * excess (refs G o) (ids G) 1 :=
    repeated_count _ _
  simp only [List.length_append, List.length_map]
  omega

#print axioms Partner.cover

variable {σ : State145} {n : Net} {a : Nat → Nat}

theorem Runs.occurrences {D : Domain} {s : Sig} (hr : Runs D s n) (hb : Basic n) (hy : n.Y = [])
    (he : n.R = []) :
    ((refs n.G n.o).filter n.X.contains).length = n.X.length + excess n.L n.X 1 := by
  have hn : n.X.Nodup := by simpa [Net.U, hy] using hr.lin.names
  rw [← count_over_subset hn]
  have hc (i) (hi : i ∈ n.X) : (refs n.G n.o).count i = n.L.count i := by
    simpa [Net.d, he] using (n.degree (List.mem_append_left _ hi)).symm
  rw [List.map_congr_left hc, excess_count _ _ 1 (fun i hi => List.count_pos_iff.mpr (hb.used i hi)),
    Nat.one_mul]

/-- At small surplus, the rank is bounded in terms of repeated
    internal uses. In the last unit of the bound the answer must
    admit a translation interchanging acceptance and rejection. -/
theorem Reads.branch_rank (ha : Reads σ n a) (hr : Runs σ.Dom (target σ) n)
    (hi : Inst37 σ) (hq : 4 < phi11 σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (hy : n.Y = []) (hp : Partner n.X n.G n.o)
    (hd : ((refs n.G n.o).filter n.X.contains).length + 2 < 2 * σ.Fp.length) :
    let d := excess (refs n.G n.o) (ids n.G) 1
    3 * σ.Fp.length ≤ 2 * n.G.length + 2 ∨
    3 * σ.Fp.length ≤ 2 * n.G.length + 3 * d ∨
    (3 * σ.Fp.length = 2 * n.G.length + 3 * d + 1 ∧ Anti σ) := by
  have ht := ha.touch_rank hr hi hq hk hy hp hd
  have hint := interior_le n.X n.G
  obtain ⟨W, hw, he⟩ := hp.cover hr.chain.nd
  obtain ⟨b, hb, hc, hc'⟩ := ha.and_masks hr hy hw
  dsimp only
  rcases he with he | ⟨⟨i, hi', hm⟩, he⟩
  · obtain ⟨i, hi'⟩ := List.exists_mem_of_length_pos (by omega : 0 < σ.Fp.length)
    have h := hc.rank_succ hi hk (real_of_mem hi (hi.normal.pivotsSub i hi'))
    rw [List.length_cons, List.length_map] at h
    exact .inl (by omega)
  have he' : coord (a i) ∈ W.map b := List.mem_map.mpr ⟨i, hm, hb _ hi'⟩
  have hm' := real_of_mem hi (ha _ hi').1
  have h := hc.rank hi hk (.inr ⟨_, hm', List.mem_cons_of_mem _ he'⟩)
  rw [List.length_cons, List.length_map] at h
  by_cases hn : Anti σ
  · exact .inr (Classical.or_iff_not_imp_left.mpr fun _ => ⟨by omega, hn⟩)
  have hh := (hc' hn).rank hi hk (.inr ⟨_, hm', he'⟩)
  rw [List.length_map] at hh
  exact .inr (.inl (by omega))

#print axioms Reads.branch_rank


end KnuthNet
