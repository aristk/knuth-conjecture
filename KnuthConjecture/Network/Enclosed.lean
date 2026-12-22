import KnuthConjecture.Network.SplitFeed

set_option autoImplicit false

/-! # Observing the outputs of a set of wires -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}


variable {D : Domain} {l : Sig} {G : Program} {U : List Nat} {o : Nat}

/-- Varying just the inputs in a union of components of the equations
    does not change any other wire of the linear system. -/
theorem Runs.enclosed (h : Runs D l n) (P : Nat → Prop)
    (rows : ∀ L ∈ n.R, ∀ i ∈ L, P i → ∀ j ∈ L, P j)
    (hv : D v) (hz : D z)
    (agree : ∀ i ∈ n.X, ¬P i → n.v v i = n.v z i) :
    ∀ i ∈ n.U, ¬P i → n.v v i = n.v z i := by
  classical
  let w i := if P i then n.v v i else n.v z i
  have he : ∀ i ∈ n.U, n.v v i = w i := by
    refine h.lin.unique (fun i hi => ?_) ?_
    · unfold w; split
      · rfl
      exact agree _ hi (by assumption)
    intro L hl
    by_cases mem : ∃ t ∈ L, P t
    · obtain ⟨t,ht,pt⟩ := mem
      exact par_congr (fun i hi => (ite_eq_left (rows L hl t ht pt i hi)).symm)
    exact ((h.holds L hl).eq hv hz).trans (par_congr (fun i hi =>
      (ite_eq_right (show ¬P i from fun p => mem ⟨i,hi,p⟩)).symm))
  exact fun i hi np => (he i hi).trans (ite_eq_right np)

theorem Chain.observe (h : Chain U G o) (P : Nat → Prop)
    (inlet : ∀ i ∈ U, ¬P i → v i = z i)
    (step : ∀ A ∈ G, ¬P A.dst → (∀ i, A.reads i → ¬P i → v i = z i) → v A.dst = z A.dst)
    (out : ¬P o) : v o = z o := by
  induction G generalizing U with
  | nil => exact inlet o h out
  | cons A G ih =>
    refine ih h.2.2.2 ?_ (fun _ hm => step _ (List.mem_cons_of_mem _ hm))
    intro i hi np
    rcases List.mem_cons.mp hi with rfl | hi
    · exact step _ List.mem_cons_self np (fun _ r => inlet _ (r.mem h.1 h.2.1))
    exact inlet _ hi np

theorem Runs.observe (h : Runs D l n) (P : Nat → Prop)
    (rows : ∀ L ∈ n.R, ∀ i ∈ L, P i → ∀ j ∈ L, P j)
    (hv : D v) (hz : D z)
    (agree : ∀ i ∈ n.X, ¬P i → n.v v i = n.v z i)
    (step : ∀ A ∈ n.G, ¬P A.dst → ∀ i, A.reads i → P i → n.v v A.dst = n.v z A.dst)
    (out : ¬P n.o) : l v = l z := by
  refine h.result.agree hv hz (h.chain.observe P (h.enclosed P rows hv hz agree) ?_ out)
  intro A ha pa ht
  by_cases e : P A.a
  · exact step _ ha pa _ (.inl rfl) e
  by_cases d : P A.b
  · exact step _ ha pa _ (.inr rfl) d
  obtain ⟨_,hh⟩ := Box.table (h.sound _ ha)
  exact hh.agree hv hz (by rw [ht _ (.inl rfl) e,ht _ (.inr rfl) d])

end KnuthNet
