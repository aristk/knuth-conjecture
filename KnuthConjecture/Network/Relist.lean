import KnuthConjecture.Network.FaceTriple

set_option autoImplicit false

/-! # Presenting a subspace by a chosen list of signed coordinates

The chart circuit is a witness for the target. Replacing it leaves the
price of the network being measured unchanged.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {W : List Nat} {s : Bits} {c : Int}

/-- The named coordinates span the dual, are nonzero and are pairwise distinct. -/
structure Coordinates (σ : State145) (W : List Nat) : Prop where
  nd : W.Nodup
  span : ∀ z, Shift σ z → (∀ t ∈ W, z t = false) → z = fun _ => false
  nz : ∀ i ∈ W, ∃ z, Shift σ z ∧ z i = true
  sep : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∃ z, Shift σ z ∧ z i ≠ z j

/-- A new presentation, with the same points and a prescribed bias. -/
structure Presents (σ τ : State145) (W : List Nat) (s : Bits) (c : Int) : Prop where
  inst : Inst11 τ
  names : τ.S = W
  real : τ.Re = W
  rank : τ.Fp.length = σ.Fp.length
  signs : τ.sign = s
  constant : bias τ % 3 = c % 3
  points : ∀ x, τ.Dom x ↔ σ.Dom x

theorem basis_in (hi : Inst11 σ)
    (span : ∀ z, Shift σ z → (∀ t ∈ W, z t = false) → z = fun _ => false) :
    ∃ (F : List Nat) (dir : Nat → Bits), DirectionChart F dir ∧
      (∀ x y, CosetPts x (chartDirs F dir) y ↔ CosetPts x (chartDirs σ.Fp σ.dir) y) ∧
      F.length = σ.Fp.length ∧ F ⊆ W := by
  obtain ⟨F, dir, chart, hs, hl, _, hmax, _⟩ :=
    exists_max145 [] W (by simp) _ σ.Fp σ.dir rfl hi.pre.chart
      (fun _ _ _ _ hk => by cases hk)
  have pivots (p) (hp : p ∈ F) : p ∈ W := by
    apply Classical.byContradiction
    intro hn
    have hz : Shift σ (dir p) := by
      apply (hs _ _).mp
      have he : pt145 F dir (fun _ => false) (fun k => decide (k = p)) = dir p := by
        funext i
        rw [pt145,Bool.false_xor,lin145_unit _ _ chart.nodup _ _ hp]
      rw [← he]
      exact pt145_mem _ _ _ _
    have := congrFun (span _ hz (hmax _ hp hn)) p
    rw [chart.coordinate _ hp _ hp, unitDir_self] at this
    contradiction
  exact ⟨F,dir,chart,hs,hl,fun _ hp => pivots _ hp⟩

theorem Coordinates.present (h : Coordinates σ W) (hi : Inst11 σ) (s : Bits) (c : Int) :
    ∃ τ, Presents σ τ W s c := by
  obtain ⟨F,dir,chart,hs,hl,pivots⟩ := basis_in hi h.span
  let r := ((-c - (W.map (wt37 s)).sum) % 3).toNat
  obtain ⟨C, hw, hc, he⟩ := witness s r W
  let τ : State145 :=
    { σ with S := W, Re := W, c := C, Fp := F, dir := dir, sign := s, r := r }
  have pre : τ.Pre := ⟨hw,h.nd,h.nd,fun _ e => e,hc,chart,pivots,
    CorrectOnCoset_of_CorrectOn _ _ _ _ _ _ he⟩
  have ht : Inst11 τ := by
    refine ⟨pre,?_,?_⟩
    · intro i hm
      obtain ⟨z,hz,hz'⟩ := h.nz _ hm
      apply (zeroCol_false145 _ _ _).mp
      change zeroCol145 F dir i = false
      rw [zeroCol_same145 _ _ _ _ hi.pre.chart chart hs]
      exact Bool.eq_false_iff.mpr fun e => Bool.false_ne_true ((hz.zero_col e).symm.trans hz')
    intro i hi' j hj hn
    obtain ⟨z,hz,he⟩ := h.sep _ hi' _ hj hn
    apply Classical.byContradiction
    intro hh
    apply he
    apply hz.col
    rw [← colEq_same145 _ _ _ _ hi.pre.chart chart hs]
    exact (colEq_true145 _ _ _ _).mpr fun p hp => Classical.byContradiction
      fun e => hh ⟨p,hp,e⟩
  refine ⟨τ,ht,rfl,rfl,hl,rfl,?_,hs σ.x0⟩
  rw [bias,c0 ht]
  change (-((W.map (wt37 s)).sum + (r : Int))) % 3 = _
  unfold r
  omega

theorem Presents.phi (h : Presents σ τ W s c) :
    phi11 τ = 6 * (σ.Fp.length : Int) - 2 * W.length := by
  rw [phi11,aux145,h.rank,h.names,h.real]
  simp

theorem Presents.clean (h : Presents σ τ W s c) (hp : 10 < phi11 τ) : Inst37 τ :=
  inst37_of_inst11 h.inst (h.inst.accepts hp) (by simp [aux145,h.names,h.real])

theorem Presents.shift (h : Presents σ τ W s c) {z : Bits} : Shift τ z ↔ Shift σ z :=
  ⟨fun hz => hz.lift (fun _ => (h.points _).mp),fun hz => hz.lift (fun _ => (h.points _).mpr)⟩

theorem Presents.test (h : Presents σ τ W s c) (x : Bits) :
    target τ x = true ↔ (c + (W.map (fun i => signZ (xor (s i) (x i)))).sum) % 3 = 0 := by
  rw [target_iff h.inst,h.real]
  unfold term signBit xorDir
  rw [h.signs]
  have := h.constant
  omega

#print axioms Coordinates.present

end KnuthChart
