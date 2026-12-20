import KnuthConjecture.Network.CubeOrder

set_option autoImplicit false

/-! # Numbering primary columns by first occurrence -/

namespace KnuthNet.TableSearch.Variation

open KnuthMatrix

variable {X U : List Nat} {n : Net} {G : Program} {o i a b : Nat} {g : Box}
  {f M : Nat → Nat} {front : Bool} {D : Domain} {s : Sig} {v : Values}

def firsts (M : Nat → Nat) (a b : Nat) (R : List Nat) : List Nat :=
  keep a b (Nat.beq (M a) 1) (Nat.beq (M b) 1) R

def order (o : Nat) : (Nat → Nat) → Program → List Nat
  | M, [] => if M o = 1 then [o] else []
  | M, g :: G => firsts M g.a g.b (order o (next M g.a g.b) G)

theorem still : next M a b i = 1 ↔ M i = 1 ∧ i ≠ a ∧ i ≠ b := by
  by_cases h : M i = 0
  · simp [next,h]
  have eq := Bool.eq_false_iff.mpr (mt (Nat.beq_eq.mp) h)
  simp [next,eq]
  grind

theorem mem_order : i ∈ order o M G ↔ M i = 1 ∧ i ∈ refs G o := by
  induction G generalizing M with
  | nil => by_cases h : M o = 1 <;> simp [order,h,refs] <;> grind
  | cons g G ih =>
    rw [order,firsts,keep]
    by_cases ha : M g.a = 1 <;> by_cases hb : M g.b = 1 <;>
      simp only [Nat.beq_eq,ha,hb,if_true,if_false,List.mem_cons,ih,still,refs] <;> grind

private theorem unique_order (hd : ∀ g ∈ G, g.a ≠ g.b) : (order o M G).Nodup := by
  induction G generalizing M with
  | nil => unfold order; split <;> simp
  | cons g G ih =>
    have ne := hd _ List.mem_cons_self
    have nd := ih (M := next M g.a g.b) fun _ h => hd _ (List.mem_cons_of_mem _ h)
    rw [order,firsts,keep]
    cases Nat.beq (M g.a) 1 <;> cases Nat.beq (M g.b) 1 <;>
      simp [List.nodup_cons,nd,mem_order,still,ne]

def initialMarks (X : List Nat) (i : Nat) := (X.contains i).toNat

theorem perm_order (h : Active D s X G v o) : X.Perm (order o (initialMarks X) G) := by
  apply perm_of_nodup_subset145 _ _ h.nd
  · exact fun i hi => mem_order.mpr ⟨by simp [initialMarks,hi],h.used _ hi⟩
  apply nodup_length_le145 _ _ (unique_order h.different)
  intro i hi
  by_cases h : i ∈ X
  · exact h
  have := (mem_order.mp hi).1
  simp [initialMarks,h] at this

private theorem first_columns (f : Nat → Nat) (R : List Nat)
    (hx : ∀ i, M i < 4) (a b : Nat) :
    fresh (painted M f a) (painted M f b) ((firsts M a b R).map f) = true ∧
    after (painted M f a) (painted M f b) ((firsts M a b R).map f) = R.map f := by
  have hm (i) : mark (painted M f i) = M i := mark_pack _ (hx _)
  have hc (i) : col (painted M f i) = f i := col_pack _ (hx _)
  unfold firsts keep
  cases h : Nat.beq (M a) 1 <;> cases k : Nat.beq (M b) 1 <;>
    cases R <;> simp [fresh,after,hm,hc,h,k]

private theorem schedule (ho : Ordered X o front G)
    (hx : ∀ i, M i < 4) (hm : ∀ i, M i ≠ 0 ↔ i ∈ X)
    (hd : ∀ i ∈ X, (refs G o).count i + M i ≤ 3)
    (hg : ∀ g ∈ G, g.dst ∉ X)
    (ha : ∀ g ∈ G, g.conj = true → g.a ∉ X ∧ g.b ∉ X) :
    Schedule true front ((order o M G).map f) M f G o := by
  induction G generalizing front M f with
  | nil => trivial
  | cons g G ih =>
    have hc (i) : M i = 0 ↔ i ∉ X := by simp [← hm]
    have no := fun h => ha _ List.mem_cons_self h
    obtain ⟨h1,h2⟩ := Ordered.eq_2 .. ▸ ho
    have mem (i) (hi : i = g.a ∨ i = g.b) (hk : i ∈ X) :
        (refs G o).count i + M i + 1 ≤ 3 := by
      have := hd _ hk
      rcases hi with rfl | rfl <;> simp only [refs,List.count_cons,beq_self_eq_true,if_true] at this <;> omega
    obtain ⟨pf,af⟩ := first_columns f (order o (next M g.a g.b) G) hx g.a g.b
    rw [Schedule,order]
    refine ⟨⟨?_,?_,?_,fun _ => pf,?_,?_⟩,(hc _).mpr (hg _ List.mem_cons_self),?_⟩
    · intro he
      simp [(hc _).mpr (no he).1,(hc _).mpr (no he).2]
    · intro he i hi _
      rcases hi with rfl | rfl
      · exact (hc _).mpr (no he).1
      exact (hc _).mpr (no he).2
    · intro _
      by_cases a : M g.a = 0
      · exact .inr (.inl a)
      by_cases b : M g.b = 0
      · exact .inr (.inr b)
      exact .inl (h1 (bottom_iff.mpr ⟨(hm _).mp a,(hm _).mp b⟩)).1
    · intro _ a b
      exact (h1 (bottom_iff.mpr ⟨(hm _).mp a,(hm _).mp b⟩)).2
    · intro _ i hi hk he
      have := mem i hi ((hm _).mp (by omega))
      have := List.count_pos_iff.mpr hk
      omega
    intro d he
    have eq (i) (hi : i ∈ order o (next M g.a g.b) G) : f i = d i :=
      (he i (by rw [(still.mp (mem_order.mp hi).1).1]; decide)).symm
    have ht : two (painted M f g.a) (painted M f g.b) = bottom X g := by
      rw [Bool.eq_iff_iff]
      simp only [painted,two,mark_pack _ (hx _),bottom,Bool.and_eq_true,
        Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Nat.beq_eq,List.contains_iff_mem,hm]
    rw [ht,af,List.map_congr_left eq]
    refine ih h2 (next_bound hx _ _) ?_ ?_ (fun _ h => hg _ (List.mem_cons_of_mem _ h))
      (fun _ h => ha _ (List.mem_cons_of_mem _ h))
    · intro i
      rw [← hm,next]
      split
      · rename_i h
        have := (Bool.and_eq_true_iff.mp h).2
        simp [Bool.eq_false_iff,Nat.beq_eq] at this
        simp [this]
      exact Iff.rfl
    intro i hi
    have := hd _ hi
    by_cases hr : i = g.a ∨ i = g.b
    · have := mem _ hr hi
      have := (hm _).mpr hi
      unfold next
      split <;> omega
    have he := not_or.mp hr
    simp [next,he.1,he.2]
    simp only [refs,List.count_cons] at this
    omega

theorem cube_schedule (h : Active D s X G v o) (ho : Ordered X o true G)
    (hd : ∀ i ∈ X, (refs G o).count i ≤ 2)
    (ha : ∀ g ∈ G, g.conj = true → g.a ∉ X ∧ g.b ∉ X) :
    Schedule true true ((order o (initialMarks X) G).map f) (initialMarks X) f G o := by
  apply schedule ho _ _ _ _ ha
  · intro i; unfold initialMarks; cases X.contains i <;> decide
  · intro i; by_cases h : i ∈ X <;> simp [initialMarks,h]
  · intro i hi; simp [initialMarks,hi]; have := hd i hi; omega
  intro g hg hi
  exact h.chain.sep hi (mem_ids.mpr ⟨_,hg,rfl⟩)

#print axioms cube_schedule

end KnuthNet.TableSearch.Variation
