import KnuthConjecture.Network.ColorRestore

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {A X Y P U T Z Q B L W : List Nat} {R S I J : Rows}
variable {σ τ ρ : State145} {v w : Values} {a b : Int} {n d p i q : Nat}

theorem Lin.measured_primary (hi : Inst11 σ) (ha : Atoms σ w X) (hl : Lin X Z R Q)
    (hv : Holds σ.Dom w R) (hd : Discount X I d) :
    ∃ τ T S L, Measured σ τ w X Z R Q T Z S L
      ((fees (places X I) (R.flatten ++ Q) : Int) - d) d ∧
      Assigned τ.Dom w (places X I) I := by
  have hx (i) (hi : i ∈ places X I) := (places.mem.mp hi).2
  by_cases hs : d ≤ (if (places X I).Nodup then 0 else 1)
  · obtain ⟨τ, T, S, L, ht, hf⟩ := hl.measured_singles hv hi ha hx
    exact ⟨_, _, _, _, ht.mono (by by_cases hn : (places X I).Nodup <;> simp [hn] at hs ⊢ <;> omega) (by simp), .inl hf⟩
  rcases hd with hd | ⟨rfl, hd⟩
  · omega
  have nd : (places X I).Nodup := by split at hs <;> first | assumption | omega
  obtain ⟨a, hi', p, hp, hp', q, hq, hq', hne⟩ := hd.resolve_left (fun h => h nd)
  have ep : p ∈ places X I := places.mem.mpr ⟨List.mem_flatten.mpr ⟨a, hi', hp⟩, hp'⟩
  have eq : q ∈ places X I := places.mem.mpr ⟨List.mem_flatten.mpr ⟨a, hi', hq⟩, hq'⟩
  obtain ⟨τ, T, S, L, ht, he, hf⟩ := hl.measured_paired hv hi ha hx nd ep eq hne
  exact ⟨_,_,_,_,ht.mono (by omega) (by simp),.inr ⟨nd,p,ep,q,eq,hne,⟨a,hi',hp,hq⟩,he,hf⟩⟩

theorem Lin.measured_joint (h : Lin X Y (I ++ J) P) (hv : Holds σ.Dom v (I ++ J))
    (hi : Inst11 σ) (ha : Atoms σ v X) (hn : Normal Y (I ++ J) P)
    (hs : Isolates Y I q) (hm : Minor Y I J U Z) (hu : q ∈ U)
    (ih : MeasuredPort J.length) (hd : Discount X I d) :
    ∃ τ T W S B, Measured σ τ v X Y (I ++ J) P T W S B (allowance X I J P Z q d) (d + (boundary Z I).length) ∧
      ∀ i ∈ U, Fixed τ.Dom (wire v i) := by
  obtain ⟨w, hg, _, hw, _, he⟩ := h.prepare hv hm
  obtain ⟨hl, hc, hp, _⟩ := temp_split h hm
  have hw' := ha.guess he
  obtain ⟨τ, T, S, L, ht, hold⟩ := Lin.measured_primary hi hw' hl hw hd
  obtain ⟨ρ, A, W, K, C, hk, hr, hf⟩ := ht.many ih hw' hl (by simp [rest])
    (fun i hi => boundary_mult h.square.cols hs hm hu hi _)
  have ass := (hold.restrict hr).transfer (v := v) (fun _ hx => he _ (places.mem.mp hx).2)
  obtain ⟨hfix,B,hb,le,_,back⟩ := h.traced_restore hv hm hg hs hu ass hf hk
  have block := block_price hs hu hm h.square hn
  have temp_cost := (h.temporary hm).2
  have price := hk.toll.price
  refine ⟨_,_,_,_,_,⟨⟨hb,hk.toll.mono ?_⟩,?_⟩,hfix⟩
  · unfold allowance fees places
    rw [hp]
    omega
  intro eq hz
  unfold allowance places at eq
  rw [hp] at eq
  apply back _ _ hz <;> unfold fees places at * <;> omega

theorem measured_discount (h : Lin X Y (I ++ J) P) (hn : Normal Y (I ++ J) P)
    (hs : Isolates Y I q) (hq : q ∈ Y) (hp : 2 ≤ P.count q)
    (low : ∀ a ∈ I, directPrice X (I ++ J) P q a ≤ 4)
    (hm : Minor Y I J U Z) (hu : q ∈ U) :
    ∃ d, Discount X I d ∧ allowance X I J P Z q d ≤ 1 ∧
      (allowance X I J P Z q d = 1 → d + (boundary Z I).length ≤ 1) := by
  have hc : (places X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count h hs hm hu
  by_cases hd : 4 ≤ ((I ++ J).flatten ++ P).count q
  · obtain ⟨a, rfl, ha, hp', _, _⟩ := inverse_singleton h hn hs hq hp low hd
    refine ⟨0, .inl rfl, ?_⟩
    unfold allowance
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
      List.length_nil] at hc ⊢
    constructor <;> intros <;> omega
  have hd' : ((I ++ J).flatten ++ P).count q = 3 := by
    have := List.count_pos_iff.mpr (h.square.det.mem hq)
    rw [List.count_append] at hd ⊢
    omega
  obtain ⟨_, hw, hl⟩ := inverse_width h hn hs hq hp low hd'
  by_cases ht : I.length < (places X I).length
  · exact ⟨1, Discount.one (fun a ha => hn.distinct a (List.mem_append_left _ ha)) ht,
      by unfold allowance; constructor <;> intros <;> omega⟩
  exact ⟨0, .inl rfl, by unfold allowance; constructor <;> intros <;> omega⟩

/-- Two outgoing positions suffice for a fixed value at an extra price of one,
    including the codimension allowance. Recursive calls use fewer equations. -/
theorem measured_port (n : Nat) : MeasuredPort n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply measured_of_low
    intro σ v X Y P I J q hi ha h hv hlen hn hs hq hp low
    obtain ⟨U, Z, hm, hu⟩ := hs.minor h.square hq
    have hj : J.length < n := by
      have := List.length_pos_of_mem hu
      rw [hm.2.1] at this
      rw [List.length_append] at hlen
      omega
    obtain ⟨d, hd, he,hcap⟩ := measured_discount h hn hs hq hp low hm hu
    obtain ⟨τ, T, W, S, B, ht, hf⟩ := h.measured_joint hv hi ha hn hs hm hu (ih J.length hj) hd
    exact ⟨_, _, _, _, _, ht.mono he hcap, hf q hu⟩

end KnuthNet
