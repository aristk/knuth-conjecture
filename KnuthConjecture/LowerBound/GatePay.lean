import KnuthConjecture.LowerBound.Flow
import KnuthConjecture.LowerBound.NetCut
import KnuthConjecture.LowerBound.SupplyOps

set_option autoImplicit false
namespace X11

private theorem gatePhase {σ τ : State145} (ht : Sub σ τ) {x z : S}
    (hx : Same σ x z) : Same τ x z := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, fun v hv => ha v (ht.dom v hv)⟩

private theorem gateFixed {τ : State145} {x z : S} (hx : Same τ x z)
    (hz : Fixed τ z) : Fixed τ x := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hz
  exact ⟨xor b a, fun v hv => by rw [ha v hv, hb v hv]⟩

open Classical in

private theorem gateMass {τ : State145} {T : List S} {z : S}
    (ht : ∀ u ∈ T, Same τ u z) :
    mass τ T ≤ if Fixed τ z then 0 else T.length := by
  induction T with
  | nil => simp [mass]
  | cons u T ih =>
    have hm := ih fun v hv => ht v (.tail _ hv)
    have he : mass τ (u :: T) = wt τ u + mass τ T := by simp [mass]
    rw [he, List.length_cons]
    by_cases hz : Fixed τ z
    · simp only [ite_eq_left hz, wt, ite_eq_left (gateFixed (ht u (.head _)) hz), Nat.zero_add] at hm ⊢
      exact hm
    · simp only [ite_eq_right hz] at hm ⊢
      unfold wt
      split <;> omega

/-- A single output consumes at most the mass of the two operands, including
    the gate itself when both operands are active. -/
theorem Bill.gateOut {σ τ : State145} {A E : List S} {x y z : S} {n : Nat} {d : Int}
    (h : Bill σ τ A (x :: y :: E) n d) (hs : Sum σ x y z) :
    Bill σ τ A (z :: E) (n+1) d := by
  obtain ⟨ht, ha, m, hm, hp, hc⟩ := h
  have hs' : Sum τ x y z := gatePhase ht hs
  have refl (u : S) : Same τ u u := ⟨false, fun _ _ => (Bool.xor_false _).symm⟩
  refine ⟨ht, ha, ?_⟩
  simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at hc ⊢
  have unit (u : S) : wt τ u ≤ 1 := by unfold wt; split <;> omega
  have alias {u : S} (hu : u ∈ x :: y :: E) (he : Same τ z u)
      (hw : wt τ u ≤ wt τ x + wt τ y) : Supply τ (z :: E) m ∧
        wt τ z ≤ wt τ x + wt τ y := by
    refine ⟨hp.copy ?_, Nat.le_trans ?_ hw⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .inr ⟨u, hu, he⟩
      · exact .inr ⟨v, .tail _ (.tail _ hv), refl v⟩
    · by_cases hf : Fixed τ u
      · simp [wt, hf, gateFixed he hf]
      · rw [show wt τ u = 1 from ite_eq_right hf]
        exact unit z
  by_cases hx : Fixed τ x
  · obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hs'
    obtain ⟨hp', hw⟩ := alias (u := y) (.tail _ (.head _)) ⟨xor a b, fun v hv => by
      simp only [hb v hv, ha v hv]
      rw [Bool.xor_comm a, Bool.xor_assoc]⟩ (by omega)
    exact ⟨m, by omega, hp', by omega⟩
  by_cases hy : Fixed τ y
  · obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hs'
    obtain ⟨hp', hw⟩ := alias (u := x) (.head _) ⟨xor a b, fun v hv => by
      simp only [hb v hv, ha v hv, Bool.xor_assoc]⟩ (by omega)
    exact ⟨m, by omega, hp', by omega⟩
  have hg := hp.add (.head _) (.tail _ (.head _)) hs'
  refine ⟨m+1, by omega, hg.copy ?_, ?_⟩
  · intro u hu
    refine .inr ⟨u, ?_, refl u⟩
    exact List.mem_cons.mpr ((List.mem_cons.mp hu).imp_right fun h => .tail _ (.tail _ h))
  · have := unit z
    rw [show wt τ x = 1 from ite_eq_right hx, show wt τ y = 1 from ite_eq_right hy] at hc
    omega

theorem Bill.pass {σ τ : State145} {A : List S} {E L : List Pin} {x y : Pin} {z : S}
    {n : Nat} {d : Int} (h : Bill σ τ A (x.val :: y.val :: vals E) n d)
    (hs : Sum σ x.val y.val z) (hg : Group σ L z true) (hl : L ≠ []) :
    Bill σ τ A (vals (L ++ E)) (n+1) d := by
  classical
  obtain ⟨ht, ha, m, hm, hp, hc⟩ := h.gateOut hs
  have he : ∀ u ∈ vals L, Same τ u z := by
    intro u hu
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hu
    exact gatePhase ht (hg t hmem).1
  rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
  refine ⟨ht, ha, m, hm, hp.copy ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact .inr ⟨z, .head _, he u hu⟩
    · exact .inr ⟨u, .tail _ hu, false, fun _ _ => (Bool.xor_false _).symm⟩
  · have hb := gateMass he
    have hpos : 0 < (vals L).length := by simpa [vals] using List.length_pos_iff.mpr hl
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons, List.map_append,
      List.sum_append, List.length_append, wt] at hb hc ⊢
    by_cases hf : Fixed τ z <;> simp only [hf, ite_true, ite_false] at hb hc ⊢ <;> omega

theorem Pay.pass {σ : State145} {A : List S} {E L : List Pin} {x y : Pin} {z : S}
    {n : Nat} {d : Int} (h : Pay σ A (x.val :: y.val :: vals E) n d)
    (hs : Sum σ x.val y.val z) (hg : Group σ L z true) (hl : L ≠ []) :
    Pay σ A (vals (L ++ E)) (n+1) d := by
  obtain ⟨τ, hb⟩ := h
  exact ⟨τ, Bill.pass hb hs hg hl⟩

private theorem Pay.fixGate {σ : State145} {A E : List S} {z : S} {n N : Nat} {d : Int}
    (h : Pay σ A (z :: E) n d) (oh : One N) (hle : n ≤ N) :
    Pay σ (z :: A) E n (d+3) := by
  obtain ⟨τ, ht, ha, m, hm, hp, hc⟩ := h
  simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at hc
  by_cases hz : Fixed τ z
  · refine ⟨τ, ht, ?_, m, hm, hp.copy ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hz
      · exact ha u hu
    · exact fun u hu => .inr ⟨u, .tail _ hu, false, fun _ _ => (Bool.xor_false _).symm⟩
    · unfold mass
      omega
  obtain ⟨ρ, hr, hf, k, hk, hq, hb⟩ := oh.apply ht.inst (Nat.le_trans hm hle) hp
  refine ⟨ρ, ⟨hr.inst, fun v hv => ht.dom v (hr.dom v hv),
    fun v hv => (hr.target v hv).trans (ht.target v (hr.dom v hv)),
    fun u hu => hr.atoms u (ht.atoms u hu), ?_⟩, ?_, k, Nat.le_trans hk hm, hq, ?_⟩
  · rcases hr.dim with rfl | hr'
    · exact ht.dim
    rcases ht.dim with rfl | ht'
    · exact .inr hr'
    · exact .inr (Nat.lt_trans hr' ht')
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hf
    obtain ⟨b, hfix⟩ := ha u hu
    exact ⟨b, fun v hv => hfix v (hr.dom v hv)⟩
  · rw [show wt τ z = 1 from ite_eq_right hz] at hc
    unfold mass at hb ⊢
    omega

theorem Pay.repeatGate {σ : State145} {A E K L : List Pin} {x y : Pin} {z : S} {n N : Nat}
    (oh : One N) (hle : n+1 ≤ N) (h : Pay σ (vals A) (x.val :: y.val :: vals E) n (debt A))
    (hs : Sum σ x.val y.val z) (hg : Group σ (K ++ L) z true) (hk : K ≠ []) :
    Pay σ (vals (K ++ A)) (vals (L ++ E)) (n+1)
      (debt (K ++ A) - (if 2 ≤ K.length then 1 else 0)) := by
  have price : debt A + 3 ≤ (L.length : Int) + (debt (K ++ A) -
      (if 2 ≤ K.length then 1 else 0)) := by
    simp only [debt, List.length_append, List.filter_append]
    have hpos := List.length_pos_iff.mpr hk
    split
    · omega
    by_cases hl : L = []
    · subst L
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil K hk
      have ht' := (hg t (List.mem_append_left _ ht)).2.1.mpr (by simp; omega)
      have hn : (K.filter Pin.single).length > 0 :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, ht'⟩)
      omega
    · have := List.length_pos_iff.mpr hl
      omega
  obtain ⟨τ, ht, ha, m, hm, hp, hc⟩ := (show Pay σ (vals A) (z :: vals E) (n+1) (debt A) from
      h.imp fun _ hb => hb.gateOut hs).fixGate oh hle
  have hz := ha z (.head _)
  have he : ∀ u ∈ vals L, Same τ u z := by
    intro u hu
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hu
    exact gatePhase ht (hg t (List.mem_append_right _ hmem)).1
  rw [show vals (L ++ E) = vals L ++ vals E from List.map_append,
      show vals (K ++ A) = vals K ++ vals A from List.map_append]
  refine ⟨τ, ht, ?_, m, hm, hp.copy ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hu
      exact gateFixed (gatePhase ht (hg t (List.mem_append_left _ hmem)).1) hz
    · exact ha u (.tail _ hu)
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact .inl (gateFixed (he u hu) hz)
    · exact .inr ⟨u, hu, false, fun _ _ => (Bool.xor_false _).symm⟩
  · have hb := gateMass he
    rw [ite_eq_left hz] at hb
    simp only [mass, List.map_append, List.sum_append, List.length_append,
      show (vals L).length = L.length from List.length_map _] at hb hc ⊢
    omega

end X11
