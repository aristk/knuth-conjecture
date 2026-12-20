import KnuthConjecture.Network.PairedReads

set_option autoImplicit false

/-! # The rank bound at index three -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {B : List Nat} {i j k t u v : Nat}

theorem Equality.unread (h : Equality σ n a) :
    ∃ U : List Nat, σ.Re.Perm (U ++ n.X.map a) := by
  let B := n.X.map a
  let p i := decide (i ∈ B)
  have he : B.Perm (σ.Re.filter p) := by
    refine perm_of_nodup_subset145 _ _ (h.reads.nd h.opt (nonconstant h.inst
      (by have := h.large; omega))) (fun _ hi =>
        List.mem_filter.mpr ⟨h.read_real hi, decide_eq_true hi⟩) ?_
    exact nodup_length_le145 _ _ (h.inst.normal.Renodup.filter _)
      (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  exact ⟨_, ((List.filter_append_perm p σ.Re).symm.trans List.perm_append_comm).trans
    (he.symm.append_left _)⟩

namespace Equality

theorem three_matching (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (hq : 18 ≤ phi11 σ) :
    let B := n.X.map a
    ∃ (U : List Nat) (f g : Nat → Nat), σ.Re.Perm (U ++ B) ∧
      (∀ u ∈ U, f u ∈ B ∧ g u ∈ B ∧ PairAt σ (input11 u) (f u) (g u)) ∧
      (U.map f ++ U.map g).Nodup := by
  intro B
  obtain ⟨U, hp⟩ := h.unread
  obtain ⟨hu, _, hdis⟩ := List.nodup_append.mp (hp.nodup_iff.mp h.inst.normal.Renodup)
  have mem (u) (hm : u ∈ U) : u ∈ σ.Re := hp.mem_iff.mpr (List.mem_append_left _ hm)
  have ne (u) (hm : u ∈ U) : u ∉ B := fun he => hdis _ hm _ he rfl
  have hd := (h.three_size hk).1
  have ex (u) : ∃ t : Nat × Nat, u ∈ U →
      t.1 ∈ B ∧ t.2 ∈ B ∧ PairAt σ (input11 u) t.1 t.2 := by
    by_cases hm : u ∈ U
    · obtain ⟨v, hv, w, hw, he⟩ := h.three_paired hk _ (mem _ hm) (ne _ hm)
      exact ⟨(v,w), fun _ => ⟨hv, hw, he⟩⟩
    exact ⟨(0,0), fun he => (hm he).elim⟩
  let f u := (Classical.choose (ex u)).1
  let g u := (Classical.choose (ex u)).2
  have he (u) (hm : u ∈ U) : f u ∈ B ∧ g u ∈ B ∧ PairAt σ (input11 u) (f u) (g u) :=
    Classical.choose_spec (ex u) hm
  have unique {u v x y z} (hm : u ∈ U) (hn : v ∈ U) (hx : x ∈ B)
      (hy : y ∈ B) (h1 : PairAt σ (input11 u) x y) (h2 : PairAt σ (input11 v) x z) : u = v := by
    obtain ⟨_, tr⟩ := h.separate hq (.inr hd) hx hy
      ((h1.turn (mem u hm)).swap)
    have hh := tr.first _ _ (h2.turn (mem v hn))
    exact (hh.resolve_left (fun e => ne v hn (e.symm ▸ hy))).symm
  refine ⟨U, f, g, hp, he, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
  · apply nodup_map_on_gen145 _ _ hu
    intro i hi j hj eq
    exact unique hi hj (he _ hi).1 (he _ hi).2.1 (he _ hi).2.2 (by rw [eq]; exact (he _ hj).2.2)
  · apply nodup_map_on_gen145 _ _ hu
    intro i hi j hj eq
    exact unique hi hj (he _ hi).2.1 (he _ hi).1 (he _ hi).2.2.swap
      (z := f j) (by rw [eq]; exact (he _ hj).2.2.swap)
  intro x hx y hy eq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have h' := unique hi hj (he _ hi).1 (he _ hi).2.1 (he _ hi).2.2
    (z := f j) (by rw [eq]; exact (he _ hj).2.2.swap)
  subst j
  obtain ⟨p, hp, ho⟩ := h.inst.normal.nonzero i (h.inst.normal.realSub _ (mem _ hi))
  exact (he _ hi).2.2.ne hp ho eq

/-- At index three a minimum network has rank at most six. For
    rank six the unmatched single sign of rank five disappears. -/
theorem three_groups (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length) :
    let B := n.X.map a
    (σ.Fp.length = 5 ∧ SevenShape σ B) ∨ (σ.Fp.length = 6 ∧
      ∃ u v w i j r s d t, σ.Re.Perm (u :: v :: w :: B) ∧ B.Perm [i,j,r,s,d,t] ∧
        PairAt σ (input11 u) i j ∧ PairAt σ (input11 v) r s ∧ PairAt σ (input11 w) d t) := by
  intro B
  obtain ⟨hd, hf, _, he⟩ := h.three_size hk
  by_cases h5 : σ.Fp.length = 5
  · have := h.price
    exact .inl ⟨h5, (Seven.classify h.inst (by omega) h.opt h.basic h.reads h.span
      (by omega) h5 (by omega)).1⟩
  obtain ⟨U, f, g, hp, hfg, hn⟩ := h.three_matching hk (by omega)
  have sub (j) (hj : j ∈ U.map f ++ U.map g) : j ∈ B := by
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact (hfg i hi).1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact (hfg i hi).2.1
  have hl := hp.length_eq
  have hb : B.length = σ.Fp.length := by simp [B, hd]
  rw [List.length_append, List.length_map, hd] at hl
  have hy := nodup_length_le145 _ _ hn sub
  simp only [List.length_append, List.length_map] at hy
  have h6 : σ.Fp.length = 6 := by omega
  have hperm := (perm_of_nodup_subset145 _ _ hn sub (by
    simp only [List.length_append, List.length_map]; omega)).symm
  have h3 : U.length = 3 := by omega
  obtain ⟨u, v, w, rfl⟩ : ∃ u v w, U = [u,v,w] := by
    match U with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at h3
  right
  refine ⟨h6, u, v, w, f u, g u, f v, g v, f w, g w, hp, ?_,
    (hfg u (by simp)).2.2, (hfg v (by simp)).2.2, (hfg w (by simp)).2.2⟩
  apply hperm.trans
  exact List.Perm.cons _ (((List.Perm.swap _ _ _).cons _).trans
    ((List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).cons _)))

theorem three_rank (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length) :
    σ.Fp.length ≤ 6 := by
  rcases h.three_groups hk with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

#print axioms three_rank

end Equality
end KnuthNet
