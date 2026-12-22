import KnuthConjecture.Network.TriFace

set_option autoImplicit false

/-! # The cost of keeping one argument per group -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {a b c : Group} {k : Int} {g : Box}

namespace Pattern

variable (h : Pattern D s v U G o a b c k)
include h

open Block

theorem charge :
    fee (unbalanced k) + ((marked a b c).map (fun i => (refs G o).count i)).sum ≤ G.length := by
  let row := h.row ∘ face a b c ∘ orient k
  let E : Domain := fun x => ∃ t, x = row t
  have incl (x) (hx : E x) : D x := by obtain ⟨y,rfl⟩ := hx; exact h.valid _
  obtain ⟨f,ef,rf⟩ := h.edge_read
  have lab : Model E s v (kept a b c) (apply3 (test (unbalanced k))) trio := by
    refine ⟨row,fun t => ⟨t,rfl⟩,f,ef.symm ▸ List.Perm.refl _,?_,false,?_⟩
    · intro i hi
      obtain ⟨p,hp⟩ := rf _ hi
      have m : f i ∈ trio := ef ▸ List.mem_map_of_mem hi
      refine ⟨xor p (turn k),fun t => ?_⟩
      change v (h.row (face a b c (orient k t))) i = _
      rw [hp,Bool.xor_assoc]
      simp [trio] at m
      rcases m with e|e|e <;> rw [e] <;> rfl
    intro t
    change s (h.row (face a b c (orient k t))) = _
    rw [h.edge_value,Bool.false_xor]
    exact normalized _ _ _ _
  have low := base_price (unbalanced k)
  have hr := h.result.restrict incl
  have can := fun h => lab.varies low.changes (hr.fixed h)
  obtain ⟨n,m,d⟩ := List.nodup_append.mp (h.split.nodup_iff.mp h.nd)
  have sub : marked a b c ⊆ U := fun _ hi => h.split.symm.subset (List.mem_append_right _ hi)
  have mem (i) : i ∈ kept a b c ↔ i ∈ U ∧ i ∉ marked a b c := by
    rw [h.split.mem_iff,List.mem_append]
    exact ⟨fun l => ⟨.inl l,fun r => d _ l _ r rfl⟩,fun p => p.1.resolve_right p.2⟩
  have fixed (i) (hi : i ∈ marked a b c) : Fixed E (wire v i) := by
    obtain ⟨p,hp⟩ := h.edge_const hi
    refine ⟨p,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hp _
  obtain ⟨H,r,ch,hs,eq,le,_⟩ := h.chain.mark_many (L := []) h.live
    (h.sound.restrict incl) can sub m mem (by simp) (by simp)
    (fun i h _ => fixed i h) (by simp)
  have := low.cost ch hs (hr.trans eq) n lab
  omega

theorem paid {T : List Nat} (sub : T ⊆ U) :
    T.length ≤ (T.map (fun i => (refs G o).count i)).sum := by
  induction T with
  | nil => exact Nat.zero_le _
  | cons i T ih =>
    have := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
    have := List.count_pos_iff.mpr (h.used i (sub List.mem_cons_self))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem tight :
    k % 3 = 0 ∧ ((marked a b c).map (fun i => (refs G o).count i)).sum ≤
      (marked a b c).length := by
  have n := h.split.length_eq
  rw [List.length_append,show (kept a b c).length = 3 from rfl] at n
  have w := h.charge
  have := h.size
  have := h.paid (T := marked a b c) (fun _ hi => h.split.symm.subset (List.mem_append_right _ hi))
  by_cases e : k % 3 = 0 <;> simp [e,fee,unbalanced] at w <;> omega

theorem right_once (ha : a.paired = true) : (refs G o).count a.right = 1 := by
  have pm : U.Perm (kept a b c ++ a.right :: (b.rest ++ c.rest)) := by
    simpa [marked,Group.rest,ha] using h.split
  have := h.paid (T := b.rest ++ c.rest) (fun _ m =>
    pm.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ m)))
  have := List.count_pos_iff.mpr (h.used a.right (pm.symm.subset
    (List.mem_append_right _ List.mem_cons_self)))
  have l := h.tight.2
  rw [show marked a b c = a.right :: (b.rest ++ c.rest) by simp [marked,Group.rest,ha],
    List.map_cons,List.sum_cons,List.length_cons] at l
  omega

theorem left_once (ha : a.paired = true) : (refs G o).count a.left = 1 :=
  (h.flip ha).right_once ha

end Pattern

end KnuthNet.Restriction.Three
