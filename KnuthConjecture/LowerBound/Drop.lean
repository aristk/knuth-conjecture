import KnuthConjecture.LowerBound.Flow
import KnuthConjecture.LowerBound.SupplyOps

set_option autoImplicit false
namespace X11

private theorem splitDrop {σ : State145} {b : Bool} {z : S} {A E L D : List Pin}
    (hg : Group σ L z b) (hp : (A ++ E).Perm (L ++ D))
    (ha : ∀ t ∈ A, t.single = true) :
    (∃ B, A.length = B.length + 1 ∧ (∀ t ∈ B, t.single = true) ∧ (B ++ E).Perm D) ∨
    (∃ R, E.Perm (L ++ R) ∧ (A ++ R).Perm D) := by
  induction A generalizing D with
  | nil => exact .inr ⟨D, hp, .rfl⟩
  | cons t A ih =>
    have ht := ha t (.head _)
    have hA : ∀ u ∈ A, u.single = true := fun u hu => ha u (.tail _ hu)
    change (t :: (A ++ E)).Perm (L ++ D) at hp
    rcases List.mem_append.mp (hp.mem_iff.mp (.head _)) with hl | hd
    · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp ((hg t hl).2.1.mp ht)
      obtain rfl := List.mem_singleton.mp hl
      exact .inl ⟨A, rfl, hA, hp.cons_inv⟩
    obtain ⟨P, Q, rfl⟩ := List.mem_iff_append.mp hd
    have hd : (P ++ t :: Q).Perm (t :: (P ++ Q)) := List.perm_middle
    have hp' := (hp.trans ((hd.append_left L).trans List.perm_middle)).cons_inv
    rcases ih hp' hA with ⟨B, hn, hb, he⟩ | ⟨R, he, hr⟩
    · refine .inl ⟨t :: B, congrArg Nat.succ hn, ?_, (he.cons t).trans hd.symm⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ht
      · exact hb u hu
    · exact .inr ⟨R, he, (hr.cons t).trans hd.symm⟩

private theorem Net.permDrop {σ : State145} {T U : List S} {n : Nat}
    (h : Net σ T n) (hp : U.Perm T) : Net σ U n := by
  cases h with
  | nil => rw [hp.eq_nil]; exact .nil
  | atom h ha hl he => exact .atom h ha hl (hp.trans he)
  | gate h hs hl he => exact .gate h hs hl (hp.trans he)

private def CanDrop (σ : State145) (T : List Pin) (n : Nat) : Prop :=
  ∀ A E : List Pin, (A ++ E).Perm T → (∀ t ∈ A, t.single = true) →
    A.length ≤ n ∧ ∃ U, Net σ (vals E ++ U) (n - A.length)

private theorem CanDrop.step {σ : State145} {b : Bool} {z : S} {I D L T : List Pin} {n : Nat}
    (ih : CanDrop σ (I ++ D) n) (hg : Group σ L z b) (hp : T.Perm (L ++ D))
    (step : ∀ {V : List S} {m : Nat}, Net σ (vals I ++ V) m → Net σ (vals L ++ V) (m+1)) :
    CanDrop σ T (n+1) := by
  intro A E he ha
  rcases splitDrop hg (he.trans hp) ha with ⟨B, hl, hb, hd⟩ | ⟨R, hr, hd⟩
  · obtain ⟨hle, U, hu⟩ := ih B (I ++ E)
      ((List.perm_append_comm_assoc B I E).trans (hd.append_left I)) hb
    refine ⟨by omega, vals I ++ U, ?_⟩
    rw [hl, Nat.succ_sub_succ_eq_sub]
    apply hu.permDrop
    simpa only [vals, List.map_append, List.append_assoc] using
      List.perm_append_comm_assoc (vals E) (vals I) U
  · obtain ⟨hle, U, hu⟩ := ih A (I ++ R)
      ((List.perm_append_comm_assoc A I R).trans (hd.append_left I)) ha
    refine ⟨by omega, U, ?_⟩
    rw [Nat.succ_sub hle]
    have hi : Net σ (vals I ++ (vals R ++ U)) (n - A.length) := by
      simpa only [vals, List.map_append, List.append_assoc] using hu
    apply (step hi).permDrop
    simpa only [vals, List.map_append, List.append_assoc] using (hr.map Pin.val).append_right U

private theorem Peel.canDrop {σ : State145} {b : Bool} {T : List Pin} {n : Nat}
    (h : Peel σ b T n) : CanDrop σ T n := by
  induction h with
  | base h =>
    induction h with
    | nil =>
      intro A E hp _
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hp.eq_nil
      exact ⟨Nat.le_refl _, [], .nil⟩
    | atom _ ha hg hp ih =>
      apply CanDrop.step (I := []) ih hg hp
      intro V m hv
      refine .atom (E := V) hv ha ?_ .rfl
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      exact (hg t ht).1
  | @gate D L T n x y z _ hs hg _ _ _ hp _ ih =>
    apply CanDrop.step (I := [x, y]) ih hg hp
    intro V m hv
    refine .gate (E := V) hv hs ?_ .rfl
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact (hg t ht).1

theorem Peel.drop {σ : State145} {b : Bool} {A E : List Pin} {n : Nat}
    (h : Peel σ b (A ++ E) n) (ha : ∀ t ∈ A, t.single = true) :
    A.length ≤ n ∧ Supply σ (vals E) (n - A.length) := by
  obtain ⟨hle, U, hu⟩ := h.canDrop A E .rfl ha
  exact ⟨hle, _, Nat.le_refl _, _, hu, fun _ hx => .inr (List.mem_append_left U hx)⟩

private theorem Net.affDrop {σ : State145} {T : List S} {n : Nat} (h : Net σ T n)
    {x : S} (hx : x ∈ T) : ∃ l, BoolLinearForm l ∧ Same σ x l := by
  induction h generalizing x with
  | nil => exact (List.not_mem_nil hx).elim
  | atom _ ha hg hp ih =>
    rcases List.mem_append.mp (hp.mem_iff.mp hx) with hl | he
    · obtain ⟨a, ha'⟩ := hg x hl
      rcases ha with ⟨b, hb⟩ | ⟨i, _, b, hb⟩
      · exact ⟨fun _ => false, ⟨rfl, fun _ _ => rfl⟩, xor b a, fun v hv => by
          rw [ha' v hv, hb v hv, Bool.false_xor]⟩
      · exact ⟨input11 i, coordinateEvaluation_boolLinear i, xor b a, fun v hv => by
          rw [ha' v hv, hb v hv, Bool.xor_assoc]⟩
    · exact ih he
  | gate _ hs hg hp ih =>
    rcases List.mem_append.mp (hp.mem_iff.mp hx) with hl | he
    · obtain ⟨l, hl', a, ha⟩ := ih (.head _)
      obtain ⟨r, hr, b, hb⟩ := ih (.tail _ (.head _))
      obtain ⟨c, hc⟩ := hs
      obtain ⟨d, hd⟩ := hg x hl
      refine ⟨fun v => xor (l v) (r v), ⟨?_, ?_⟩, xor (xor (xor a b) c) d, ?_⟩
      · rw [hl'.zero, hr.zero, Bool.xor_self]
      · intro u v
        simp only [hl'.map_xor, hr.map_xor, Bool.xor_assoc, Bool.xor_left_comm]
      · intro v hv
        simp only [hd v hv, hc v hv, ha v hv, hb v hv, Bool.xor_assoc, Bool.xor_left_comm]
    · exact ih (.tail _ (.tail _ he))

theorem Peel.aff {σ : State145} {b : Bool} {T : List Pin} {n : Nat}
    (h : Peel σ b T n) {x : Pin} (hx : x ∈ T) : ∃ l, BoolLinearForm l ∧ Same σ x.val l := by
  obtain ⟨_, U, hu⟩ := h.canDrop [] T .rfl (by simp)
  exact hu.affDrop (List.mem_append_left U (List.mem_map.mpr ⟨x, hx, rfl⟩))

end X11
