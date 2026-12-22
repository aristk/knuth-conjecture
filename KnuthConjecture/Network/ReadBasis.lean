import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Network.ReadOnce

set_option autoImplicit false

/-! # A read basis and the first pair in a formula -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {i j : Nat}

theorem Spans.mask (h : Spans σ n a) (hd : n.X.length = σ.Fp.length) (w : Nat → Bool) :
    ∃ v ∈ allMasks σ.Fp.length, ∀ k ∈ n.X, dotB (form σ (a k)) v = w k := by
  let B := n.X.map fun i => form σ (a i)
  have hl : ∀ q ∈ B, q.length = σ.Fp.length := by
    intro q hq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    exact length_form37 _ _ _
  obtain ⟨v, hv, heq⟩ := phi_surj145 _ B hl h (by simp [B, hd]) (y' := n.X.map w)
    (mem_allMasks_iff145.mpr (by simp [hd]))
  simp only [phi145, B, List.map_map, List.map_inj_left, Function.comp_def] at heq
  exact ⟨v, hv, heq⟩

theorem Spans.realize (h : Spans σ n a) (hd : n.X.length = σ.Fp.length) (w : Nat → Bool) :
    ∃ x, σ.Dom x ∧ ∀ k ∈ n.X, x (a k) = w k := by
  obtain ⟨v, _, he⟩ := h.mask hd (fun k => xor (σ.x0 (a k)) (w k))
  exact ⟨σ.point v, ⟨v, rfl⟩, fun k hk => by
    rw [State145.point, spanShift_chart37, he k hk]; simp⟩

/-- At index at least three, a period cannot flip a nonempty proper
    subset of an independent read basis. -/
theorem Spans.rigid (h : Spans σ n a) (hi : Inst37 σ) (ha : Reads σ n a)
    (hd : n.X.length = σ.Fp.length) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    {w : Nat → Bool} (hw : ReadPeriod σ n a w)
    (hi' : i ∈ n.X) (hj : j ∈ n.X) (hwi : w i = false) (hwj : w j = true) : False := by
  obtain ⟨v, hv, he⟩ := h.mask hd w
  have hp : IsPeriod37 σ.Fp.length (spec σ) v := by
    intro y hy
    rw [← point_spec, ← point_spec]
    have eq : target σ (σ.point y) = target σ (σ.point (xorM145 y v)) := by
      apply hw _ ⟨y, rfl⟩ _ ⟨_, rfl⟩
      intro k hk'
      have hyl := mem_allMasks_iff145.mp hy
      simp only [spanShift_chart37]
      rw [dotB_xorM_right145 _ y v (hyl.trans (mem_allMasks_iff145.mp hv).symm)
        ((length_form37 _ _ _).trans hyl.symm), he k hk']
      rw [← Bool.xor_assoc (σ.x0 (a k)) _ (w k), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    rw [eq]
  have hc := inst11_of_inst37 hi
  have freq (p) (hp : p ∈ n.X) := (mem_freq hc (form σ (a p))).mpr
    (List.mem_map.mpr ⟨_, real_of_mem hi (ha p hp).1, rfl⟩)
  have hbound := period2f37 _ _ v hv hp _ (freq i hi') ((he i hi').trans hwi)
    _ (freq j hj) ((he j hj).trans hwj)
  rw [KnuthSpectrum.full_rank (full hc hi.noAux), nc_eq hc] at hbound
  omega

/-- Fixing read i to b hides j. -/
def Blocks (σ : State145) (n : Net) (a : Nat → Nat) (i j : Nat) (b : Bool) : Prop :=
  ∀ x, σ.Dom x → ∀ y, σ.Dom y → x (a i) = b → y (a i) = b →
    (∀ k ∈ n.X, k ≠ i → k ≠ j → x (a k) = y (a k)) → target σ x = target σ y

private theorem rows (f : Bool → Bool → Bool) :
    (∃ b, ∀ u v, f b u = f b v) ∨ ∃ e, ∀ b u, f b u = f (!b) (xor u e) := by
  by_cases h : ∃ b, ∀ u v, f b u = f b v
  · exact .inl h
  have ne (b : Bool) : f b false ≠ f b true := by
    intro he
    have same (u : Bool) : f b u = f b false := by cases u <;> simp [he]
    exact h ⟨b, fun u v => (same u).trans (same v).symm⟩
  have eq (b : Bool) : f b true = !(f b false) := Bool.eq_not_of_ne (Ne.symm (ne b))
  right
  refine ⟨xor (f false false) (f true false), ?_⟩
  intro b u
  have line (x y : Bool) : f x y = xor (f x false) y := by
    cases y <;> simp [eq]
  have flip : xor (f b false) (f (!b) false) = xor (f false false) (f true false) := by
    cases b <;> simp [Bool.xor_comm]
  rw [← flip, line b u, line (!b)]
  bool_ring

theorem Spans.block_of_pair (h : Spans σ n a) (hi : Inst37 σ) (ha : Reads σ n a)
    (hd : n.X.length = σ.Fp.length) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (hn : n.X.Nodup) (hl : 3 ≤ n.X.length) (hi' : i ∈ n.X) (hj : j ∈ n.X)
    (hne : i ≠ j) (f : Bool → Bool → Bool)
    (hf : ∀ x, σ.Dom x → ∀ y, σ.Dom y →
      (∀ k ∈ n.X, k ≠ i → k ≠ j → n.v x k = n.v y k) →
      f (n.v x i) (n.v x j) = f (n.v y i) (n.v y j) → target σ x = target σ y) :
    ∃ b, Blocks σ n a i j b := by
  rcases rows f with ⟨b, hb⟩ | ⟨e, he⟩
  · obtain ⟨c, hc⟩ := (ha i hi').2.phase
    refine ⟨xor c b, ?_⟩
    intro x hx y hy hx' hy' he
    apply hf x hx y hy
    · exact fun k hk hki hkj => (ha k hk).2.agree hx hy (he k hk hki hkj)
    change f (n.port i x) _ = f (n.port i y) _
    simpa [hc x hx, hc y hy, coord, hx', hy'] using hb (n.v x j) (n.v y j)
  obtain ⟨k, hkm, hki, hkj⟩ := third_name hn hl i j
  let w := fun u => if u = i then true else if u = j then e else false
  exfalso
  apply h.rigid hi ha hd hk (w := w) _ hkm hi' (by simp [w, hki, hkj]) (by simp [w])
  intro x hx y hy hxy
  have eq (q) (hq : q ∈ n.X) : n.v y q = xor (n.v x q) (w q) := by
    have e : xor (n.v x q) (n.v y q) = w q := ((ha q hq).2.diff hx hy).trans (hxy q hq)
    rw [← e]
    simp
  apply hf x hx y hy
  · intro l hl' hli hlj
    simp [eq l hl', w, hli, hlj]
  simpa [eq i hi', eq j hj, w, Ne.symm hne] using he (n.v x i) (n.v x j)

theorem Spans.blocked_pair (h : Spans σ n a) (hi : Inst37 σ) (ha : Reads σ n a)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (hd : n.X.length = σ.Fp.length) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (hp : 4 < phi11 σ) (hl : 3 ≤ n.X.length) (hs : n.surplus = 0) :
    ∃ i ∈ n.X, ∃ j ∈ n.X, i ≠ j ∧ (∃ b, Blocks σ n a i j b) ∧ (∃ b, Blocks σ n a j i b) := by
  have ht := nonconstant hi (by omega)
  obtain ⟨i, hi', j, hj, hne, f, hf⟩ := ho.run.cherry hb (ho.no_pair ht hb.normal) ho
    ht (by omega) hs
  exact ⟨i, hi', j, hj, hne, h.block_of_pair hi ha hd hk ho.run.lin.inputs hl hi' hj hne f hf,
    h.block_of_pair hi ha hd hk ho.run.lin.inputs hl hj hi' hne.symm (fun u v => f v u)
      fun x hx y hy he => hf x hx y hy (fun k hk hki hkj => he k hk hkj hki)⟩

#print axioms Spans.rigid
#print axioms Spans.blocked_pair

end KnuthNet
