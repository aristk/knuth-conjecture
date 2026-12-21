import KnuthConjecture.Network.MeasuredPivot

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P U T Z Q B L W : List Nat} {R S I J : Rows}
variable {σ τ ρ : State145} {v w : Values} {a b : Int} {n i q d : Nat}

def MeasuredPort (n : Nat) : Prop :=
  ∀ {σ : State145} {v : Values} {X Y P : List Nat} {R : Rows} {q : Nat},
    Inst11 σ → Atoms σ v X → Lin X Y R P → Holds σ.Dom v R → R.length ≤ n → 2 ≤ P.count q →
    ∃ τ T Z S Q, Measured σ τ v X Y R P T Z S Q 1 1 ∧ Fixed τ.Dom (wire v q)

/-- One more request on the original ports. In case the wire is already
    constant the operation costs nothing. -/
theorem Measured.request (h : Measured σ τ v X Y R P T Z S Q a d) (ih : MeasuredPort n) (ha : Atoms σ v X)
    (hl : Lin X Y R P) (hn : R.length ≤ n) (hp : 2 ≤ P.count q) :
    ∃ ρ U W J L, Measured τ ρ v T Z S Q U W J L 1 1 ∧ Fixed ρ.Dom (wire v q) := by
  by_cases hf : Fixed τ.Dom (wire v q)
  · exact ⟨_, _, _, _, _, (Measured.refl (d := 0) h.move.lin h.move.holds h.sub.inst).mono (by omega) (by simp), hf⟩
  obtain ⟨i, _, he, hc⟩ := h.move.route.keep (List.count_pos_iff.mp (by omega : 0 < P.count q)) hf
  obtain ⟨ρ, U, W, J, L, hs, hi⟩ := ih h.sub.inst (h.toStep.atoms ha) h.move.lin h.move.holds
    (Nat.le_trans (h.move.length hl) hn) (Nat.le_trans hp hc)
  exact ⟨_, _, _, _, _, hs, (he.restrict hs.sub.dom).fixed hi⟩

theorem Measured.many (h : Measured σ τ v X Y R P T Z S Q a d) (ih : MeasuredPort n) (ha : Atoms σ v X)
    (hl : Lin X Y R P) (hn : R.length ≤ n) (hp : ∀ i ∈ B, 2 ≤ P.count i) :
    ∃ ρ U W J L, Measured σ ρ v X Y R P U W J L (a+B.length) (d+B.length) ∧ Sub τ ρ ∧ ∀ i ∈ B, Fixed ρ.Dom (wire v i) := by
  induction B generalizing τ T Z S Q a d with
  | nil => exact ⟨_, _, _, _, _, h.mono (by simp) (by simp), sub_refl h.sub.inst, by simp⟩
  | cons i B hi =>
    obtain ⟨μ, A, E, F, C, hs, hf⟩ := h.request ih ha hl hn (hp i List.mem_cons_self)
    obtain ⟨ρ, U, W, J, L, ht, hm, hg⟩ := hi (h.trans hs (.inr (.inr (by decide)))) (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    refine ⟨_, _, _, _, _, ht.mono (by rw [List.length_cons]; omega) (by simp;omega), sub_trans hs.sub hm, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hf.restrict hm.dom
    exact hg j hj

private theorem Simplifies.lift_measured {σ : State145} {v : Values}
    {X Y Z P Q : List Nat} {R S : Rows} {q i : Nat}
    (h : Simplifies σ.Dom v X Y R P Z S Q) (paid : Solvent Z S Q)
    (test : cost X Y R P = cost X Z S Q → Solvent Y R P → RowTest σ.Dom v X R S)
    (he : Same σ.Dom (wire v q) (wire v i))
    (hs : ∃ τ T W J L, Measured σ τ v X Z S Q T W J L 1 1 ∧ Fixed τ.Dom (wire v i)) :
    ∃ τ T W J L, Measured σ τ v X Y R P T W J L 1 1 ∧ Fixed τ.Dom (wire v q) := by
  obtain ⟨τ, T, W, J, L, ht, hf⟩ := hs
  have hc := h.cost_le
  exact ⟨τ, T, W, J, L,
    ⟨⟨(h.move.restrict ht.sub.dom).trans ht.move, ht.toll.mono (by omega)⟩,
      fun e hz => (ht.bound (by have := ht.toll.price; omega) hz).pre h.names (fun _ => paid)
        (fun solvent x y z hx hy hz ha => (test (by have := ht.toll.price; omega) solvent).colors
          (ht.sub.dom _ hx) (ht.sub.dom _ hy) (ht.sub.dom _ hz) ha)⟩,
    (he.restrict ht.sub.dom).fixed hf⟩

variable {n : Nat}

/-- It suffices to handle a normalized auxiliary port for which every
row of an isolating sum saves at most four units. -/
theorem measured_of_low (h : ∀ {σ : State145} {v : Values} {X Y P : List Nat}
    {I J : Rows} {q : Nat},
    Inst11 σ → Atoms σ v X → Lin X Y (I ++ J) P → Holds σ.Dom v (I ++ J) →
    (I ++ J).length ≤ n → Normal Y (I ++ J) P → Isolates Y I q → q ∈ Y → 2 ≤ P.count q →
    (∀ a ∈ I, directPrice X (I ++ J) P q a ≤ 4) →
    ∃ τ T Z S Q, Measured σ τ v X Y (I ++ J) P T Z S Q 1 1 ∧ Fixed τ.Dom (wire v q)) :
    MeasuredPort n := by
  intro σ v X Y P R q hi ha hl hv hlen hp
  by_cases hf : Fixed σ.Dom (wire v q)
  · exact ⟨_, _, _, _, _, (Measured.refl (d := 0) hl hv hi).mono (by omega) (by simp), hf⟩
  obtain ⟨Z,S,Q,hs,hn,test⟩ := hl.color_normal hv
  obtain ⟨i, him, he, hc⟩ := hs.route.keep (List.count_pos_iff.mp
    (by omega : 0 < P.count q)) hf
  have hcount := Nat.le_trans hp hc
  rcases List.mem_append.mp (hs.lin.ports i him) with hx | hz
  · apply hs.lift_measured hn.paid test he
    obtain ⟨τ, ht, hfix, heq⟩ := single_request hi (ha i hx)
    obtain ⟨J, L, hm, _⟩ := hs.lin.measured_fix hs.holds hi (ha i hx) hx ht (by omega) hfix heq
    exact ⟨τ, _, _, J, L, hm.mono (by rw [List.count_append];omega) (by simp), hfix⟩
  obtain ⟨I, J, hperm, his⟩ := hs.lin.square.inverse_rows hz
  have hs' := hs.perm hperm
  have hn' := hn.perm hperm
  have price : cost X Z S Q = cost X Z (I ++ J) Q := charge_perm (hperm.flatten.append_right Q)
  apply hs'.lift_measured hn'.paid (fun eq paid => (test (eq.trans price.symm) paid).trans
    (.perm hperm)) he
  by_cases high : ∃ a ∈ I, 5 ≤ directPrice X (I ++ J) Q i a
  · obtain ⟨a, hmem, hprice⟩ := high
    exact hs'.lin.measured_pivot hn' hs'.holds hi ha his hz hcount hmem hprice
  apply h hi ha hs'.lin hs'.holds (Nat.le_trans (hs'.length hl) hlen) hn' his hz hcount
  intro a hm
  exact Nat.le_of_not_gt (fun hgt => high ⟨a, hm, hgt⟩)

end KnuthNet
