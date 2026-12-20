import KnuthConjecture.LowerBound.Flow
import KnuthConjecture.LowerBound.SupplyOps

namespace X11
set_option autoImplicit false
variable {σ τ : State145} {A B E F L D : List S} {x y z t : S} {n j : Nat}

theorem phaseId (σ : State145) (u : S) : Same σ u u := ⟨false, by simp⟩

theorem phaseSub (h : Sub σ τ) (e : Same σ x y) : Same τ x y := by
  obtain ⟨b, hb⟩ := e
  exact ⟨b, fun v hv => hb v (h.dom v hv)⟩

theorem Supply.incl (h : Supply σ A n) (e : ∀ u ∈ B, u ∈ A) : Supply σ B n :=
  h.copy (fun u hu => .inr ⟨u, e u hu, phaseId _ _⟩)

theorem Supply.le (h : Supply σ A n) (e : n ≤ j) : Supply σ A j := by
  obtain ⟨m, hm, hn⟩ := h
  exact ⟨m, Nat.le_trans hm e, hn⟩

def Insert (τ : State145) (R : List S) (u : S) (D : List S) (j : Nat) : Prop :=
  ∀ {G : List S} {m : Nat}, Supply τ G m → (∀ w ∈ R, w ∈ G) →
    Supply τ (u :: (D ++ G)) (m+j)

def Hole (σ : State145) (A E : List S) (n : Nat) : Prop :=
  2 ≤ n ∧ ∃ u R, A.Perm (u :: R) ∧
    ∀ {τ : State145} {D : List S} {j : Nat}, Sub σ τ → Insert τ R u D j →
      Supply τ (D ++ A ++ E) (n-2+j)

theorem Hole.perm (h : Hole σ A E n) (ha : B.Perm A) (he : F.Perm E) :
    Hole σ B F n := by
  obtain ⟨hn, u, R, hp, hs⟩ := h
  refine ⟨hn, u, R, ha.trans hp, fun ht hi => (hs ht hi).incl ?_⟩
  simp only [List.mem_append, ha.mem_iff, he.mem_iff]
  exact fun _ e => e

theorem Supply.fan (h : Supply τ A n) (ht : Sub σ τ) (hl : ∀ u ∈ L, Same σ u z)
    (hz : z ∈ A) (he : ∀ u ∈ B, u ∈ A ∨ u ∈ L) : Supply τ B n := by
  apply h.copy
  intro u hu
  rcases he u hu with e | e
  · exact .inr ⟨u, e, phaseId _ _⟩
  · exact .inr ⟨z, hz, phaseSub ht (hl _ e)⟩

theorem Hole.pass (h : Hole σ A (x :: y :: E) n) (hs : Sum σ x y z)
    (hl : ∀ u ∈ L, Same σ u z) : Hole σ A (L ++ E) (n+1) := by
  obtain ⟨hn, u, R, hp, ho⟩ := h
  refine ⟨by omega, u, R, hp, ?_⟩
  intro τ D j ht hi
  have c := (ho ht hi).add (by simp : x ∈ _) (by simp : y ∈ _)
    (show Sum τ x y z from phaseSub ht hs)
  apply (c.le (by omega : _ ≤ n+1-2+j)).fan ht hl (.head _)
  simp only [List.mem_cons, List.mem_append]
  grind

theorem sumSwap (hs : Sum σ x y z) : Sum σ y x z := by
  simpa only [Sum, Bool.xor_comm (y _) (x _)] using hs

theorem sumBack (hs : Sum σ x y z) : Sum σ z y x := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨a, fun v hv => ?_⟩
  simp only [ha v hv, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]

theorem startHole (hn : 1 ≤ n) (h : Supply σ (A ++ E) (n-1))
    (hl : ∀ u ∈ L, Same σ u z) : Hole σ (z :: A) (L ++ E) (n+1) := by
  refine ⟨by omega, z, A, .refl _, ?_⟩
  intro τ D j ht hi
  have c := hi (h.sub ht) (fun w hw => List.mem_append_left _ hw)
  apply (c.le (by omega : _ ≤ n+1-2+j)).fan ht hl (.head _)
  simp only [List.mem_cons, List.mem_append]
  grind

private theorem insertBack (hi : Insert τ A z D j) (hs : Sum τ x y z) :
    Insert τ (y :: A) x (z :: D) (j+1) := by
  intro G m h hg
  have c := hi h (fun w hw => hg w (.tail _ hw))
  have r := c.add (.head _) (List.mem_cons.mpr (.inr (List.mem_append_right _ (hg y (.head _)))))
    (sumBack hs)
  rw [← Nat.add_assoc]
  exact r

theorem Hole.up (h : Hole σ (x :: y :: A) E n) (hs : Sum σ x y z)
    (hl : ∀ u ∈ L, Same σ u z) : Hole σ (z :: A) (L ++ E) (n+1) := by
  obtain ⟨hn, u, R, hp, ho⟩ := h
  have hu := hp.mem_iff.mpr (List.mem_cons_self (a := u) (l := R))
  rcases List.mem_cons.mp hu with e | hu
  · subst u
    have hr := List.Perm.cons_inv hp
    refine ⟨by omega, z, A, .refl _, ?_⟩
    intro τ D j ht hi
    have i : Insert τ (y :: A) x (z :: D) (j+1) :=
      insertBack hi (show Sum τ x y z from phaseSub ht hs)
    have c := ho (D := z :: D) (j := j+1) ht
      (fun h hg => i h (fun w hw => hg w (hr.mem_iff.mp hw)))
    apply (c.le (by omega : _ ≤ n+1-2+j)).fan ht hl (by simp)
    simp only [List.mem_cons, List.mem_append]
    grind
  rcases List.mem_cons.mp hu with e | hu
  · subst u
    have hr := List.Perm.cons_inv ((List.Perm.swap x y A).trans hp)
    refine ⟨by omega, z, A, .refl _, ?_⟩
    intro τ D j ht hi
    have i : Insert τ (x :: A) y (z :: D) (j+1) :=
      insertBack hi (sumSwap (show Sum τ x y z from phaseSub ht hs))
    have c := ho (D := z :: D) (j := j+1) ht
      (fun h hg => i h (fun w hw => hg w (hr.mem_iff.mp hw)))
    apply (c.le (by omega : _ ≤ n+1-2+j)).fan ht hl (by simp)
    simp only [List.mem_cons, List.mem_append]
    grind
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hu
  have pe : (a ++ u :: b).Perm (u :: (a ++ b)) := List.perm_middle
  have hr : (x :: y :: (a ++ b)).Perm R := by
    apply List.Perm.cons_inv (a := u)
    exact (List.Perm.swap x u _).trans ((List.Perm.cons x (List.Perm.swap y u _)).trans
      ((pe.symm.cons y |>.cons x).trans hp))
  refine ⟨by omega, u, z :: (a ++ b), (pe.cons z).trans (.swap _ _ _), ?_⟩
  intro τ D j ht hi
  have i : Insert τ R u (z :: D) (j+1) := by
    intro G m hg hw
    have hxy : ∀ w ∈ x :: y :: (a ++ b), w ∈ G := fun w e => hw w (hr.mem_iff.mp e)
    have c := hg.add (hxy x (.head _)) (hxy y (.tail _ (.head _)))
      (show Sum τ x y z from phaseSub ht hs)
    have r := hi c (fun w e => by
      rcases List.mem_cons.mp e with rfl | e
      · exact .head _
      · exact .tail _ (hxy w (.tail _ (.tail _ e))))
    apply (r.le (by omega : _ ≤ m+(j+1))).incl
    simp only [List.mem_cons, List.mem_append]
    grind
  have c := ho ht i
  apply (c.le (by omega : _ ≤ n+1-2+j)).fan ht hl (by simp)
  simp only [List.mem_cons, List.mem_append]
  grind

end X11
