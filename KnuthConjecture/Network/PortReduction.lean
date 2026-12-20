import KnuthConjecture.Network.Request

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P U Z T W L Q : List Nat} {I J S : Rows} {v w : Values}
    {σ τ : State145} {a : Int} {q : Nat}

/-- Once the block equations hold on the final domain, only the images of
    the surviving original ports are needed. The prefix L can be arbitrary. -/
theorem Lin.restore_tail (h : Lin X Y (I ++ J) P) (hv : Holds σ.Dom v (I ++ J))
    (hm : Minor Y I J U Z) (hg : Guess Y U J v w) (hi : Holds τ.Dom w I)
    (ht : Step σ τ w X Z (rest J U) (L ++ P.filter (fun i => !U.contains i)) T W S Q a) :
    (∀ i ∈ U, Fixed τ.Dom (wire v i)) ∧ ∃ B, Move τ.Dom v X Y (I ++ J) P T W S B ∧
      cost T W S B ≤ cost T W S Q := by
  obtain ⟨hs, hc⟩ := hg.correct h.square (hv.restrict ht.sub.dom) hi
  obtain ⟨B, hb, hq⟩ := ht.move.route.tail
  have hp : Routes τ.Dom v v P (P.filter (fun i => !U.contains i)) := by
    apply Routes.filter
    intro i _ he
    exact hc i (by simpa using he)
  have he := (hp.trans (Routes.phase hs _)).trans hq
  obtain ⟨hl, hle⟩ := ht.move.lin.fewer_ports hb
  exact ⟨hc, B, ⟨hl, ht.move.holds.congr (fun i _ => hs i), ht.move.inputs,
    fun i hi => hm.1.mem_iff.mpr (List.mem_append_right _ (ht.move.names i hi)),
    he.trans (Routes.phase (fun i => (hs i).symm) B)⟩, hle⟩

#print axioms Lin.restore_tail

/-- A saving e in the temporary prefix is retained after restoration. -/
theorem Lin.restore_price (h : Lin X Y (I ++ J) P) (hv : Holds σ.Dom v (I ++ J))
    (hm : Minor Y I J U Z) (hg : Guess Y U J v w) (hi : Holds τ.Dom w I)
    (ht : Step σ τ w X Z (rest J U) (L ++ P.filter (fun i => !U.contains i)) T W S Q a)
    (hn : Normal Y (I ++ J) P) (hs : Isolates Y I q) (hu : q ∈ U) (e : Nat)
    (he : cost X Z (rest J U) (L ++ P.filter (fun i => !U.contains i)) + e =
      cost X Z (rest J U) (temp I P U)) :
    (∀ i ∈ U, Fixed τ.Dom (wire v i)) ∧ ∃ B, Step σ τ v X Y (I ++ J) P T W S B
      (a + 3 - e - I.length - ((I ++ J).flatten ++ P).count q) := by
  obtain ⟨hf, B, hb, hc⟩ := h.restore_tail hv hm hg hi ht
  have block := block_price hs hu hm h.square hn
  have temp_cost : cost X Z (rest J U) (temp I P U) + excess ((I ++ J).flatten ++ P) U 2 =
      cost X Y (I ++ J) P := (h.temporary hm).2
  exact ⟨hf, B, hb, ht.toll.mono (by omega)⟩

#print axioms Lin.restore_price

end KnuthNet

namespace KnuthNet

open KnuthMatrix

/-- Pull a request through a simplification, using the original port's
phase relation on the final restricted domain. -/
private theorem Simplifies.lift_request {σ : State145} {v : Values}
    {X Y Z P Q : List Nat} {R S : Rows} {q i : Nat}
    (h : Simplifies σ.Dom v X Y R P Z S Q) (he : Same σ.Dom (wire v q) (wire v i))
    (hs : ∃ τ T W J L, Step σ τ v X Z S Q T W J L 1 ∧ Fixed τ.Dom (wire v i)) :
    ∃ τ T W J L, Step σ τ v X Y R P T W J L 1 ∧ Fixed τ.Dom (wire v q) := by
  obtain ⟨τ, T, W, J, L, ht, hf⟩ := hs
  have hc := h.cost_le
  exact ⟨τ, T, W, J, L,
    ⟨(h.move.restrict ht.sub.dom).trans ht.move, ht.toll.mono (by omega)⟩,
    (he.restrict ht.sub.dom).fixed hf⟩

#print axioms Simplifies.lift_request

variable {n : Nat}

/-- It suffices to handle a normalized auxiliary port for which every
row of an isolating sum saves at most four units. -/
theorem twoPort_of_low (h : ∀ {σ : State145} {v : Values} {X Y P : List Nat}
    {I J : Rows} {q : Nat},
    Inst11 σ → Atoms σ v X → Lin X Y (I ++ J) P → Holds σ.Dom v (I ++ J) →
    (I ++ J).length ≤ n → Normal Y (I ++ J) P → Isolates Y I q → q ∈ Y → 2 ≤ P.count q →
    (∀ a ∈ I, directPrice X (I ++ J) P q a ≤ 4) →
    ∃ τ T Z S Q, Step σ τ v X Y (I ++ J) P T Z S Q 1 ∧ Fixed τ.Dom (wire v q)) :
    TwoPort n := by
  intro σ v X Y P R q hi ha hl hv hlen hp
  by_cases hf : Fixed σ.Dom (wire v q)
  · exact ⟨_, _, _, _, _, (Step.refl hl hv hi).mono (by omega), hf⟩
  obtain ⟨Z, S, Q, hs, hn⟩ := hl.normalize hv
  obtain ⟨i, him, he, hc⟩ := hs.route.keep (List.count_pos_iff.mp
    (by omega : 0 < P.count q)) hf
  have hcount := Nat.le_trans hp hc
  rcases List.mem_append.mp (hs.lin.ports i him) with hx | hz
  · apply hs.lift_request he
    obtain ⟨τ, ht, hfix⟩ := atomToll hi (ha i hx)
    obtain ⟨J, L, hm, hcost⟩ := hs.lin.fix (hs.holds.restrict ht.sub.dom) hx hfix
    rw [List.count_append] at hcost
    exact ⟨τ, _, _, J, L, ⟨hm, ht.mono (by omega)⟩, hfix⟩
  obtain ⟨I, J, hperm, his⟩ := hs.lin.square.inverse_rows hz
  have hs' := hs.perm hperm
  have hn' := hn.perm hperm
  apply hs'.lift_request he
  by_cases high : ∃ a ∈ I, 5 ≤ directPrice X (I ++ J) Q i a
  · obtain ⟨a, hmem, hprice⟩ := high
    obtain ⟨τ, ht, hfix⟩ := parityToll hi
      (ha.affine hs'.lin hs'.holds i (List.mem_append_right _ hz))
    obtain ⟨T, B, L, hm, hcost⟩ := hs'.lin.pivot_move hn' (hs'.holds.restrict ht.sub.dom)
      hz hfix (.refl _) his hmem
    exact ⟨τ, T, _, B, L, ⟨hm, ht.mono (by omega)⟩, hfix⟩
  apply h hi ha hs'.lin hs'.holds (Nat.le_trans (hs'.length hl) hlen) hn' his hz hcount
  intro a hm
  exact Nat.le_of_not_gt (fun hgt => high ⟨a, hm, hgt⟩)

#print axioms twoPort_of_low

end KnuthNet
