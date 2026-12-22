import KnuthConjecture.LowerBound.Annotate
import KnuthConjecture.LowerBound.NetCut
import KnuthConjecture.LowerBound.Reverse

namespace X11
set_option autoImplicit false
variable {σ τ : State145} {b : Bool} {A E T K L R B F : List Pin} {n N : Nat}
  {x y t : Pin} {z : S} {d : Int}

theorem splitFront (h : (A ++ E).Perm (L ++ T)) :
    ∃ K B F R, A.Perm (K ++ B) ∧ E.Perm (F ++ R) ∧ L.Perm (K ++ F) ∧ T.Perm (B ++ R) := by
  induction A generalizing L T with
  | nil => exact ⟨[], [], L, T, .rfl, h, .rfl, .rfl⟩
  | cons a A ih =>
    have ha := h.mem_iff.mp (by simp : a ∈ _)
    rcases List.mem_append.mp ha with hl | ht
    · obtain ⟨l, r, rfl⟩ := List.append_of_mem hl
      have p : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
      obtain ⟨K, B, F, R, pa, pe, pl, pt⟩ :=
        ih (List.Perm.cons_inv (h.trans (p.append_right T)))
      exact ⟨a :: K, B, F, R, pa.cons _, pe, p.trans (pl.cons _), pt⟩
    · obtain ⟨l, r, rfl⟩ := List.append_of_mem ht
      have p : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
      obtain ⟨K, B, F, R, pa, pe, pl, pt⟩ :=
        ih (List.Perm.cons_inv (h.trans ((p.append_left L).trans List.perm_middle)))
      exact ⟨K, a :: B, F, R, (pa.cons _).trans List.perm_middle.symm,
        pe, pl, p.trans (pt.cons _)⟩

theorem Roots.reorder (h : Roots σ T n) (hp : A.Perm T) : Roots σ A n := by
  cases h with
  | nil => rw [hp.eq_nil]; exact .nil
  | atom g hx hl he => exact .atom g hx hl (hp.trans he)

theorem Peel.reorder (h : Peel σ b T n) (hp : A.Perm T) : Peel σ b A n := by
  cases h with
  | base hr => exact .base (hr.reorder hp)
  | gate g hs hg hx hy hb he hl => exact .gate g hs hg hx hy hb (hp.trans he) hl

theorem Group.reorder (h : Group σ T z b) (hp : T.Perm L) : Group σ L z b := by
  intro u hu
  rw [← hp.length_eq]
  exact h u (hp.mem_iff.mpr hu)

theorem groupPhase (h : Group σ T z b) (p : L ⊆ T) : ∀ w ∈ vals L, Same σ w z := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  exact (h u (p hu)).1

theorem Roots.input (h : Roots σ T n) : ∀ t ∈ T, t.gate = false := by
  induction h with
  | nil => simp
  | atom _ _ hg hp ih =>
    intro t ht
    exact (List.mem_append.mp (hp.mem_iff.mp ht)).elim (fun e => (hg _ e).2.2) (ih t)

theorem Peel.net (h : Peel σ b T n) : Net σ (vals T) n := by
  induction h with
  | base hr =>
    induction hr with
    | nil => exact .nil
    | atom _ hx hg hp ih =>
      exact .atom ih hx (groupPhase hg (List.Subset.refl _))
        (by simpa only [vals, List.map_append] using hp.map Pin.val)
  | gate _ hs hg _ _ _ hp _ ih =>
    exact .gate ih hs (groupPhase hg (List.Subset.refl _))
      (by simpa only [vals, List.map_append] using hp.map Pin.val)

theorem debtPerm (h : A.Perm B) : debt A = debt B := by
  unfold debt
  rw [h.length_eq, (h.filter Pin.single).length_eq]

theorem Bill.change {U V W X : List S} {e : Int} (h : Bill σ τ U V n d)
    (ha : W.Perm U) (he : X.Perm V) (hle : d ≤ e) : Bill σ τ W X n e := by
  obtain ⟨ht, hf, m, hm, hc, hd⟩ := h
  refine ⟨ht, fun u hu => hf _ (ha.mem_iff.mp hu), m, hm,
    hc.incl (fun _ h => he.mem_iff.mp h), ?_⟩
  have hmass : mass τ X = mass τ V := (he.map (wt τ)).sum_nat
  rw [he.length_eq, hmass]
  omega

theorem payChange {U V W X : List S} {e : Int} (h : Pay σ U V n d)
    (ha : W.Perm U) (he : X.Perm V) (hle : d ≤ e) : Pay σ W X n e := by
  obtain ⟨τ, hb⟩ := h
  exact ⟨τ, Bill.change hb ha he hle⟩

theorem payPins {e : Int} (h : Pay σ (vals A) (vals E) n d)
    (ha : B.Perm A) (he : F.Perm E) (hle : d ≤ e) : Pay σ (vals B) (vals F) n e :=
  payChange h (ha.map _) (he.map _) hle

theorem Bill.sum (h : Bill σ τ (vals (x :: y :: A)) (vals E) n d) (hs : Sum σ x.val y.val z) :
    Bill σ τ (z :: vals A) (vals E) n d := by
  obtain ⟨ht, hf, hm⟩ := h
  refine ⟨ht, ?_, hm⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · obtain ⟨a, ha⟩ := hf _ (.head _)
    obtain ⟨c, hc⟩ := hf _ (.tail _ (.head _))
    obtain ⟨s, he⟩ := hs
    refine ⟨xor (xor a c) s, fun v hv => ?_⟩
    simp only [he v (ht.dom v hv), ha v hv, hc v hv]
  · exact hf u (.tail _ (.tail _ hu))

theorem paySum (h : Pay σ (vals (x :: y :: A)) (vals E) n d) (hs : Sum σ x.val y.val z) :
    Pay σ (z :: vals A) (vals E) n d := by
  obtain ⟨τ, hb⟩ := h
  exact ⟨τ, Bill.sum hb hs⟩

theorem massZero {U : List S} (h : ∀ u ∈ U, Fixed τ u) : mass τ U = 0 := by
  induction U with
  | nil => rfl
  | cons u U ih =>
    change wt τ u + mass τ U = 0
    rw [ih (fun w hw => h w (.tail _ hw)), show wt τ u = 0 from ite_eq_left (h _ (.head _))]

theorem Bill.expand {s : Int} (h : Bill σ τ (z :: vals A) (vals E) n (debt (x :: y :: A) - s))
    (hx : x.single = false) (hy : y.single = false) (hg : Group σ (t :: L) z true) :
    Bill σ τ (vals (t :: A)) (vals (L ++ E)) (n+1) (debt (t :: A) - s) := by
  obtain ⟨ht, hf, m, hm, hc, hd⟩ := h
  have fix (u : Pin) (hu : u ∈ t :: L) : Fixed τ u.val := by
    obtain ⟨a, ha⟩ := (hg u hu).1
    obtain ⟨c, hcz⟩ := hf z (.head _)
    exact ⟨xor c a, fun v hv => by rw [ha v (ht.dom v hv), hcz v hv]⟩
  have fl : ∀ u ∈ vals L, Fixed τ u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact fix _ (.tail _ hw)
  refine ⟨ht, ?_, m, by omega, ?_, ?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | e
    · exact fix _ (.head _)
    · exact hf _ (.tail _ e)
  · apply hc.copy
    rw [vals, List.map_append]
    intro u hu
    exact (List.mem_append.mp hu).imp (fl u) (fun hu => ⟨u, hu, phaseId _ _⟩)
  · have e : mass τ (vals (L ++ E)) = mass τ (vals L) + mass τ (vals E) := by
      simp only [mass, vals, List.map_append, List.sum_append]
    rw [e, massZero fl]
    have ht' := (hg t (.head _)).2.1
    simp only [vals, List.length_map, List.length_append, debt, List.length_cons,
      List.filter_cons, hx, hy, Bool.false_eq_true, ite_false] at hd ⊢
    simp only [List.length_cons] at ht'
    split
    · simp only [List.length_cons]; omega
    · rename_i ht0
      have : 1 ≤ L.length := Nat.pos_of_ne_zero fun h0 => ht0 (ht'.mpr (by omega))
      omega

theorem payExpand (h : Pay σ (z :: vals A) (vals E) n (debt (x :: y :: A) - 1))
    (hx : x.single = false) (hy : y.single = false) (hg : Group σ (t :: L) z true) :
    Pay σ (vals (t :: A)) (vals (L ++ E)) (n+1) (debt (t :: A) - 1) := by
  obtain ⟨τ, hb⟩ := h
  exact ⟨τ, Bill.expand hb hx hy hg⟩

end X11
