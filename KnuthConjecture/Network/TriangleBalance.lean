import KnuthConjecture.Network.ExteriorCost

set_option autoImplicit false

/-! # The balance condition with triangular summands

Charge a triangle phase to each of its three signs. Working modulo
nine avoids choosing an ordering of the triangles or a preferred
representative in any one of them.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {W : List Nat} {u i j t : Nat} {b : Bool}

def Adjustment (σ : State145) (i : Nat) (c : Int) : Prop :=
  (Isolated σ i → c = 0) ∧ ∀ j k, Relates σ [i,j,k] → c = signZ (triple σ i j k)

structure Aligned (σ : State145) : Prop where
  even : ∃ z, Shift σ z ∧ ∀ i ∈ σ.Re, Isolated σ i → z i = true
  balance : ∃ c, (∀ i ∈ σ.Re, Adjustment σ i (c i)) ∧ (3 * bias σ + (σ.Re.map c).sum) % 9 = 0

def Closed (σ : State145) (W : List Nat) : Prop :=
  ∀ i ∈ W, ∀ j k, Relates σ [i,j,k] → j ∈ W ∧ k ∈ W

theorem Relates.not_isolated (h : Relates σ [u,i,j]) : ¬Isolated σ u := by
  intro hi
  obtain ⟨p,hp,hn⟩ := hi _ h.pair.left _ h.pair.right
  exact hn (h.pair.sum _ hp)

theorem triangle_of_linked (hi : Inst37 σ) (hm : i ∈ σ.Re) (hn : ¬Isolated σ i) :
    ∃ j k, Relates σ [i,j,k] := by
  apply Classical.byContradiction
  intro he
  apply hn
  intro j hj k hk
  apply Classical.byContradiction
  intro hf
  have hp : PairAt σ (input11 i) j k :=
    ⟨hj,hk,fun p ht => Classical.byContradiction fun e => hf ⟨p,ht,e⟩⟩
  exact he ⟨_,_,hp.relates hi hm⟩

theorem Adjustment.lone (h : Isolated σ i) : Adjustment σ i 0 :=
  ⟨fun _ => rfl,fun _ _ hr => (hr.not_isolated h).elim⟩

theorem Adjustment.unique {c d : Int} (h : Adjustment σ i c) (k : Adjustment σ i d)
    (hi : Inst37 σ) (hm : i ∈ σ.Re) : c = d := by
  by_cases hh : Isolated σ i
  · exact (h.1 hh).trans (k.1 hh).symm
  obtain ⟨_,_,r⟩ := triangle_of_linked hi hm hh
  exact (h.2 _ _ r).trans (k.2 _ _ r).symm

private theorem map_zero (W : List Nat) : (W.map (fun _ => (0 : Int))).sum = 0 := by
  induction W <;> simp_all

theorem aligned_of_balanced (hi : Inst37 σ) (h : Balanced σ) : Aligned σ := by
  have hσ := inst11_of_inst37 hi
  obtain ⟨z,hz,hf⟩ := balanced_flip hσ h
  refine ⟨⟨z,hz,fun i hi _ => hf _ hi⟩,fun _ => 0,fun _ hm =>
    Adjustment.lone (isolated_of_free (balanced_free hσ h) hm),?_⟩
  have : bias σ % 3 = 0 := h.1
  rw [map_zero]
  omega

theorem Aligned.balanced (h : Aligned σ) (hi : Inst37 σ) (ht : TriangleFree σ) :
    Balanced σ := by
  obtain ⟨z,hz,hf⟩ := h.even
  apply balanced_of_shift (inst11_of_inst37 hi) _ hz (fun _ hm => hf _ hm (isolated_of_free ht hm))
  obtain ⟨c,hc,he⟩ := h.balance
  have eq (i) (hm : i ∈ σ.Re) := (hc i hm).1 (isolated_of_free ht hm)
  rw [List.map_congr_left eq] at he
  rw [map_zero] at he
  omega

theorem View.isolated (h : View σ τ W) (hi : Inst37 σ) (hc : Closed σ W)
    (ht : t ∈ W) (hs : Isolated τ t) : Isolated σ t := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨j,k,hr⟩ := triangle_of_linked hi (h.old ht) hn
  obtain ⟨hj,hk⟩ := hc t ht _ _ hr
  exact ((h.relation (by simp [ht,hj,hk])).mpr hr).not_isolated hs

theorem View.adjustment (h : View σ τ W) (hi : Inst37 σ) (hj : Inst37 τ)
    (hc : Closed σ W) (hd : Closed τ W) (ht : t ∈ W) {c : Int} :
    Adjustment σ t c ↔ Adjustment τ t c := by
  have lift (is : Isolated σ t) : Isolated τ t := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,j,hr⟩ := triangle_of_linked hj (h.new ht) hn
    obtain ⟨ha,hb⟩ := hd _ ht _ _ hr
    exact ((h.relation (by simp [ht,ha,hb])).mp hr).not_isolated is
  constructor
  · intro h'
    refine ⟨fun hm => h'.1 (h.isolated hi hc ht hm),?_⟩
    intro i j hr
    obtain ⟨ha,hb⟩ := hd _ ht _ _ hr
    have sub : [t,i,j] ⊆ W := by simp [ht,ha,hb]
    have rel := (h.relation sub).mp hr
    rw [h.phase sub rel]
    exact h'.2 _ _ rel
  intro h'
  refine ⟨fun hm => h'.1 (lift hm),?_⟩
  intro i j hr
  obtain ⟨ha,hb⟩ := hc _ ht _ _ hr
  have sub : [t,i,j] ⊆ W := by simp [ht,ha,hb]
  rw [← h.phase sub hr]
  exact h'.2 _ _ ((h.relation sub).mpr hr)

theorem closed_all (h : σ.Re = W) : Closed σ W := by
  subst W
  exact fun _ _ _ _ hr => ⟨hr.pair.left,hr.pair.right⟩

theorem Slice.closed (h : Slice σ τ W u i j b) : Closed τ W := by
  obtain ⟨_,hz⟩ := h.solo
  have hs := hz.isolated h.clean
  intro t _ k l hr
  have rest (i) (hi : i ∈ τ.Re) (hn : ¬Isolated τ i) : i ∈ W :=
    (List.mem_cons.mp (h.real ▸ hi)).resolve_left fun e => hn (e.symm ▸ hs)
  exact ⟨rest k hr.pair.left (hr.perm (.swap _ _ _)).not_isolated,
    rest l hr.pair.right (hr.perm (((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _))).not_isolated⟩

#print axioms View.adjustment
#print axioms Aligned.balanced

end KnuthChart
