import KnuthConjecture.Network.AgreementGate

set_option autoImplicit false

/-! # Counting constraints along a computation -/

namespace KnuthNet.Agreement

open KnuthMatrix

variable {D : Domain} {x y : Bits} {v : Values} {G : Program} {U : List Nat} {o : Nat}

def stays (x y : Bits) (v : Values) (i : Nat) : Bool := !moves x y v i

private theorem next {α : Type} (p : α → Bool) (a : α) (L : List α) :
    ((a :: L).filter p).length = (p a).toNat + (L.filter p).length := by
  cases h : p a <;> simp [h,Nat.add_comm]

def Realizes (D : Domain) (x y : Bits) (v : Values) (U : List Nat) (G : Program)
    (C : List Rule) : Prop :=
  ∀ z, Holds C z → ∀ u, D u → (∀ i ∈ U, Follow x y v z u i) →
    ∀ i ∈ U ++ ids G, Follow x y v z u i

theorem build (ch : Chain U G o) (snd : Sound D v G) (hx : D x) (hy : D y) :
    ∃ C, Realizes D x y v U G C ∧
      (C.flatMap names).length + ((refs G o).filter (stays x y v)).length ≤
        2 * G.length + ((ids G).filter (moves x y v)).length + 1 ∧
      (C.filter linked).length ≤ (G.filter (crossing x y v)).length +
        ((ids G).filter (moves x y v)).length ∧
      (C.filter triple).length ≤ ((ids G).filter (moves x y v)).length ∧
      C.flatMap names ⊆ (U ++ ids G).filter (moves x y v) := by
  induction G generalizing U with
  | nil =>
    refine ⟨[],?_,by simpa [refs,ids] using List.length_filter_le (stays x y v) [o],by simp,by simp,by simp⟩
    intro z _ u _ input
    simpa [ids] using input
  | cons g G ih =>
    obtain ⟨C,c,d,t,s,gate⟩ := step snd.head hx hy
    obtain ⟨T,ev,p,q,w,m⟩ := ih ch.2.2.2 snd.tail
    refine ⟨C ++ T,?_,?_,?_,?_,?_⟩
    · intro z hz u hu input
      have hd := gate _ (fun _ m => hz _ (List.mem_append_left _ m)) u hu
        (input _ ch.1) (input _ ch.2.1)
      have val := ev z (fun _ m => hz _ (List.mem_append_right _ m)) u hu
        (fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hd) (input i))
      intro i m
      apply val
      simp only [ids,List.map_cons,List.mem_append,List.mem_cons] at m ⊢
      exact m.elim (fun h => .inl (.inr h))
        (fun h => h.elim (fun h => .inl (.inl h)) .inr)
    · rw [List.flatMap_append,List.length_append,refs,next,next,
        List.length_cons,ids,List.map_cons,next]
      unfold stays ids at *
      omega
    · rw [List.filter_append,List.length_append,next (crossing x y v),
        ids,List.map_cons,next (moves x y v)]
      unfold ids at *
      omega
    · rw [List.filter_append,List.length_append,ids,List.map_cons,next (moves x y v)]
      exact Nat.add_le_add t w
    rw [List.flatMap_append]
    intro i hi
    rcases List.mem_append.mp hi with a|a
    · obtain ⟨b,e⟩ := List.mem_filter.mp (s a)
      refine List.mem_filter.mpr ⟨?_,e⟩
      rcases (by simpa using b : i = g.a ∨ i = g.b ∨ i = g.dst) with rfl|rfl|rfl
      · exact List.mem_append_left _ ch.1
      · exact List.mem_append_left _ ch.2.1
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨b,e⟩ := List.mem_filter.mp (m a)
    refine List.mem_filter.mpr ⟨?_,e⟩
    simp only [ids,List.map_cons,List.mem_append,List.mem_cons] at b ⊢
    exact b.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) (fun h => .inr (.inr h))

theorem sub_count {α : Type} {L : List α} {p q : α → Bool} (h : ∀ a, p a = true → q a = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  have eq : (L.filter q).filter p = L.filter p := by
    rw [List.filter_filter]
    congr 1
    funext a
    cases e : p a
    · simp
    simp [h _ e]
  rw [← eq]
  exact List.length_filter_le _ _

theorem cross_le : (G.filter (crossing x y v)).length ≤ (G.filter (fun g => !g.conj)).length := by
  exact sub_count (fun _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1)

theorem system (ch : Chain U G o) (nd : U.Nodup) (live : Live G o)
    (snd : Sound D v G) (hx : D x) (hy : D y) :
    ∃ C, Realizes D x y v U G C ∧
      (C.flatMap names).length ≤ G.length + 2 * ((ids G).filter (moves x y v)).length + 1 ∧
      (C.filter one).length ≤ (G.filter (fun g => !g.conj)).length +
        ((ids G).filter (moves x y v)).length ∧
      (C.filter triple).length ≤ ((ids G).filter (moves x y v)).length ∧
      C.flatMap names ⊆ (U ++ ids G).filter (moves x y v) := by
  obtain ⟨C,ev,l,u,t,s⟩ := build ch snd hx hy
  have sub : (C.filter one).length ≤ (C.filter linked).length := by
    exact sub_count (by intro r; cases r <;> simp [one,linked])
  refine ⟨_,ev,?_,Nat.le_trans sub (Nat.le_trans u (Nat.add_le_add_right cross_le _)),t,s⟩
  let f := stays x y v
  have nc : (ids G).Nodup := (List.nodup_append.mp (ch.names nd)).2.1
  have le : ((ids G).filter f).length ≤ ((refs G o).filter f).length := by
    apply nodup_length_le145 _ _ (nc.filter _)
    intro i hi
    obtain ⟨h,a⟩ := List.mem_filter.mp hi
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp h
    exact List.mem_filter.mpr ⟨live g hg,a⟩
  have p := (List.filter_append_perm (moves x y v) (ids G)).length_eq
  rw [List.length_append,show (ids G).length = G.length from List.length_map _] at p
  unfold f stays at *
  omega

end KnuthNet.Agreement
