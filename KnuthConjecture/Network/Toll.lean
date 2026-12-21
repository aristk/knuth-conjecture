import KnuthConjecture.LowerBound.NetCut
import KnuthConjecture.Network.Transfer

set_option autoImplicit false

/-!
# Restriction prices with a dimension allowance

The two inequalities are additive under composition. Together
they charge a section of codimension l and price c at least
c + max(0, 2*l - c/2). Each primitive step is charged separately.
-/

namespace X11

/-- Record the actual cuts. Under equality in the price bound each cut
costs at least four, even when some requests used the two-atom rule. -/
inductive Trail (tight : Prop) : State145 → State145 → Prop where
  | refl {σ} : Trail tight σ σ
  | cut {σ : State145} {l : Signal11} {p : Nat} {b : Bool} (hi : Inst11 σ)
      (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
      (hc : tight → 4 ≤ cost11 σ l p b) : Trail tight σ (cut11 σ l p b)
  | trans {σ τ ρ} : Trail tight σ τ → Trail tight τ ρ → Trail tight σ ρ

namespace Trail

variable {σ τ ρ : State145} {A B : Prop}

theorem one {l : Signal11} {p : Nat} (hi : Inst11 σ)
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) (b : Bool) :
    Trail False σ (cut11 σ l p b) := .cut hi hl hp ho False.elim

theorem weaken (h : Trail A σ τ) (ha : B → A) : Trail B σ τ := by
  induction h with
  | refl => exact .refl
  | cut hi hl hp ho hc => exact .cut hi hl hp ho (fun e => hc (ha e))
  | trans _ _ ih ik => exact ih.trans ik

theorem order (h : Trail A σ τ) : σ = τ ∨ τ.Fp.length < σ.Fp.length := by
  induction h with
  | refl => exact .inl rfl
  | @cut σ l p b hi hl hp ho hc =>
    have := cut_dim11 l hp b
    exact .inr (by omega)
  | trans _ _ ih ik =>
    rcases ih with rfl | e
    · exact ik
    rcases ik with rfl | f
    · exact .inr e
    exact .inr (Nat.lt_trans f e)

theorem at_most_one (h : Trail A σ τ) (hd : σ.Fp.length ≤ τ.Fp.length + 1)
    (hc : B → 4 ≤ phi11 σ - phi11 τ) : Trail B σ τ := by
  induction h with
  | refl => exact .refl
  | cut hi hl hp ho _ => exact .cut hi hl hp ho hc
  | trans h k ih ik =>
    rcases h.order with rfl | e
    · exact ik hd hc
    rcases k.order with rfl | f
    · exact ih hd hc
    omega

end Trail

/-- Track the dimension of the restriction in atomFix. -/
theorem atomFixRank {σ : State145} (hi : Inst11 σ) {x : S} (hx : Atom σ x) :
    ∃ τ, Sub σ τ ∧ Trail False σ τ ∧ Fixed τ x ∧ phi11 σ - phi11 τ ≤ 4 ∧ σ.Fp.length ≤ τ.Fp.length + 1 := by
  rcases hx with hf | ⟨i, hiS, a, ha⟩
  · exact ⟨σ, ⟨hi, fun _ h => h, fun _ _ => rfl, fun _ h => h, .inl rfl⟩, .refl, hf,
      by omega, by omega⟩
  obtain ⟨p, hp, ho⟩ := hi.nonzero i hiS
  have hc := cost_input11 hi hiS hp ho false
  obtain ⟨e, he⟩ : ∃ e, cost11 σ (input11 i) p e ≤ 4 := by
    by_cases h : cost11 σ (input11 i) p false ≤ 4
    · exact ⟨false, h⟩
    exact ⟨!false, by split at hc <;> omega⟩
  have hl : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear i
  refine ⟨_, netCutSub hi hl hp ho e, .one hi hl hp ho e, ⟨xor e a, fun v hv => ?_⟩, he,
    Nat.le_of_eq (cut_dim11 (input11 i) hp e).symm⟩
  obtain ⟨hd, h⟩ := (cut_dom11 hi hl hp ho e v).mp hv
  rw [ha v hd, h]

#print axioms atomFixRank

/-- A single cut can fix the sum at cost at most four, or at most two cuts
    fix both operands at total cost at most six. -/
theorem pairFixRank {σ : State145} (hi : Inst11 σ) {x y z : S} (hx : Atom σ x) (hy : Atom σ y)
    (hs : Sum σ x y z) :
    ∃ τ, Sub σ τ ∧ Trail False σ τ ∧ Fixed τ z ∧ ((phi11 σ - phi11 τ ≤ 4 ∧ σ.Fp.length ≤ τ.Fp.length + 1) ∨
      (phi11 σ - phi11 τ ≤ 6 ∧ σ.Fp.length ≤ τ.Fp.length + 2 ∧ Fixed τ x ∧ Fixed τ y)) := by
  have refl : Sub σ σ := ⟨hi, fun _ h => h, fun _ _ => rfl, fun _ h => h, .inl rfl⟩
  have comp {ρ τ} (h : Sub σ ρ) (g : Sub ρ τ) : Sub σ τ := by
    refine ⟨g.inst, fun v hv => h.dom v (g.dom v hv),
      fun v hv => (g.target v hv).trans (h.target v (g.dom v hv)),
      fun u hu => g.atoms u (h.atoms u hu), ?_⟩
    rcases g.dim with rfl | hg
    · exact h.dim
    rcases h.dim with rfl | hh
    · exact .inr hg
    exact .inr (Nat.lt_trans hg hh)
  have free {ρ : State145} (h : Inst11 ρ) {k : Nat} (hk : k ∈ ρ.S) (hn : k ∉ ρ.Re) :
      ∃ τ, Sub ρ τ ∧ Trail False ρ τ ∧ Fixed τ (input11 k) ∧ phi11 ρ - phi11 τ ≤ 0 ∧
        ρ.Fp.length ≤ τ.Fp.length + 1 := by
    obtain ⟨p, hp, ho, e, he⟩ := fix_aux11 h hk hn
    have hl : BoolLinearForm (input11 k) := coordinateEvaluation_boolLinear k
    exact ⟨_, netCutSub h hl hp ho e, .one h hl hp ho e, ⟨e, fun v hv => ((cut_dom11 h hl hp ho e v).mp hv).2⟩,
      he, Nat.le_of_eq (cut_dim11 (input11 k) hp e).symm⟩
  obtain ⟨c, hc⟩ := hs
  change ∀ v, σ.Dom v → z v = xor (xor (x v) (y v)) c at hc
  have both {τ} (h : Sub σ τ) (fx : Fixed τ x) (fy : Fixed τ y) : Fixed τ z := by
    obtain ⟨a, ha⟩ := fx
    obtain ⟨b, hb⟩ := fy
    refine ⟨xor (xor a b) c, fun v hv => ?_⟩
    rw [hc v (h.dom v hv), ha v hv, hb v hv]
  apply Classical.byContradiction
  intro cheap
  -- Fixing a free operand and then the other atom can require two cuts.
  have real {u v : S} (hu : Atom σ u) (hv : Atom σ v)
      (order : ∀ {τ}, Fixed τ u → Fixed τ v → Fixed τ x ∧ Fixed τ y) :
      ∃ i ∈ σ.Re, Same σ u (input11 i) := by
    have paid {ρ} (h : Sub σ ρ) (path : Trail False σ ρ) (fu : Fixed ρ u) (he : phi11 σ - phi11 ρ ≤ 0)
        (hd : σ.Fp.length ≤ ρ.Fp.length + 1) : False := by
      obtain ⟨τ, ht, path', fv, hcost, hdim⟩ := atomFixRank h.inst (h.atoms v hv)
      obtain ⟨a, ha⟩ := fu
      obtain ⟨fx, fy⟩ := order (τ := τ) ⟨a, fun w hw => ha w (ht.dom w hw)⟩ fv
      have hs' := comp h ht
      exact cheap ⟨τ, hs', .trans path path', both hs' fx fy, .inr ⟨by omega, by omega, fx, fy⟩⟩
    rcases hu with hf | ⟨i, hiS, a, ha⟩
    · exact (paid refl .refl hf (by omega) (by omega)).elim
    by_cases hiR : i ∈ σ.Re
    · exact ⟨i, hiR, a, ha⟩
    obtain ⟨ρ, h, path, ⟨b, hb⟩, he, hd⟩ := free hi hiS hiR
    exact (paid h path ⟨xor b a, fun w hw => by rw [ha w (h.dom w hw), hb w hw]⟩ he hd).elim
  obtain ⟨i, hiR, a, ha⟩ := real hx hy (fun fx fy => ⟨fx, fy⟩)
  obtain ⟨j, hjR, b, hb⟩ := real hy hx (fun fy fx => ⟨fx, fy⟩)
  have phase (v) (hv : σ.Dom v) : z v = xor (xor11 i j v) (xor (xor a b) c) := by
    rw [hc v hv, ha v hv, hb v hv]
    simp only [input11, xor11, Bool.xor_assoc, Bool.xor_left_comm]
  have hij : i ≠ j := by
    intro heq
    apply cheap
    refine ⟨σ, refl, .refl, ⟨xor (xor a b) c, fun v hv => ?_⟩, .inl ⟨by omega, by omega⟩⟩
    rw [phase v hv, xor11, heq, Bool.xor_self, Bool.false_xor]
  have hiS := hi.pre.realSub i hiR
  have hjS := hi.pre.realSub j hjR
  obtain ⟨p, hp, hne⟩ := hi.distinct i hiS j hjS hij
  have hl : BoolLinearForm (xor11 i j) := by
    refine ⟨rfl, fun u v => ?_⟩
    simp only [xor11, xorDir, Bool.xor_assoc, Bool.xor_left_comm]
  have ho : xor11 i j (σ.dir p) = true := bne_iff_ne.mpr hne
  have high (e) : 4 < cost11 σ (xor11 i j) p e := by
    apply Int.lt_of_not_ge
    intro he
    apply cheap
    refine ⟨_, netCutSub hi hl hp ho e, .one hi hl hp ho e, ⟨xor e (xor (xor a b) c), fun v hv => ?_⟩,
      .inl ⟨he, Nat.le_of_eq (cut_dim11 (xor11 i j) hp e).symm⟩⟩
    obtain ⟨hd, hv'⟩ := (cut_dom11 hi hl hp ho e v).mp hv
    rw [phase v hd, hv']
  -- On the cancelling half the merged representative can be fixed for free.
  obtain ⟨e, he, he', hrj, hr, _⟩ := case5_cost11 hi hiR hjR hij hp hne high
  have hOne : hOne145 (sc11 σ i j p e) = 0 := by
    have h := cost_pair11 hi (xor11 i j) hp e
    dsimp only at h
    unfold sc11
    omega
  obtain ⟨hk, _, hlen⟩ := pair_data11 hi hiR hjR hij hp hne e hOne
  have hzero := (phase_swap_distinct145 hi.pre hi.distinct hp e hk hlen).mpr
    (of_decide_eq_true (List.mem_filter.mp hr).2)
  let P := sc11 σ i j p (!e)
  let ρ := clean145 P
  let k := rep145 P i
  have h : Sub σ ρ := netCutSub hi hl hp ho (!e)
  have hn : k ∉ ρ.Re := fun hm => (of_decide_eq_true (List.mem_filter.mp hm).2) hzero
  obtain ⟨τ, ht, path, ⟨d, hd⟩, hcost, hdim⟩ := free h.inst (show k ∈ ρ.S from hk) hn
  have hP : P.Pre := sect145_pre hi.pre _ hp (!e)
  have same {m : Nat} (hm : m ∈ P.S) (heq : rep145 P m = k) {u : S} {f : Bool}
      (hu : ∀ v, σ.Dom v → u v = xor (input11 m v) f) : Fixed τ u := by
    refine ⟨xor (xor d (kappa145 P m)) f, fun v hv => ?_⟩
    have hv' := ht.dom v hv
    have heq' : v (rep145 P m) = d := by rw [heq]; exact hd v hv
    rw [hu v (h.dom v hv'), input11, dom_colEq145 hP.chart hv' (rep_colEq145 P hm).2, heq']
    rfl
  have fx := same hiS rfl ha
  have fy := same hjS hrj hb
  have hs' := comp h ht
  change phi11 σ - phi11 ρ = 6 at he'
  have hdim' : ρ.Fp.length + 1 = σ.Fp.length := cut_dim11 (xor11 i j) hp (!e)
  exact cheap ⟨τ, hs', .trans (.one hi hl hp ho (!e)) path, both hs' fx fy, .inr ⟨by omega, by omega, fx, fy⟩⟩

#print axioms pairFixRank

end X11

namespace KnuthNet

open KnuthMatrix

abbrev Atom := X11.Atom
abbrev Sub := X11.Sub

def drop (σ τ : State145) : Int := (σ.Fp.length : Int) - τ.Fp.length
def bill (σ τ : State145) : Int := phi11 σ - phi11 τ

structure Toll (σ τ : State145) (b : Int) : Prop where
  sub : Sub σ τ
  price : bill σ τ ≤ b
  rank : bill σ τ + 4 * drop σ τ ≤ 2 * b
  trail : X11.Trail (bill σ τ = b) σ τ

variable {σ τ ρ : State145} {a b k : Int} {s t : Sig}

theorem atom_iff : Atom σ s ↔ Fixed σ.Dom s ∨ ∃ i ∈ σ.S, Same σ.Dom s (coord i) := by
  constructor
  · rintro (hf | ⟨i, hi, c, hc⟩)
    · exact Or.inl hf
    exact Or.inr ⟨i, hi, Same.of_phase (b := c) (fun x hx =>
      (hc x hx).trans (Bool.xor_comm _ _))⟩
  rintro (hf | ⟨i, hi, he⟩)
  · exact Or.inl hf
  obtain ⟨c, hc⟩ := he.phase
  exact Or.inr ⟨i, hi, c, fun x hx => (hc x hx).trans (Bool.xor_comm _ _)⟩

#print axioms atom_iff

theorem affine_atom (h : Atom σ s) : Affine σ.Dom s := by
  rcases atom_iff.mp h with hf | ⟨i, _, he⟩
  · exact ⟨fun _ => false, ⟨rfl, fun _ _ => rfl⟩, hf.same (Fixed.const _ _)⟩
  exact ⟨_, coordinateEvaluation_boolLinear i, he⟩

#print axioms affine_atom

theorem sub_refl (h : Inst11 σ) : Sub σ σ :=
  ⟨h, fun _ hi => hi, fun _ _ => rfl, fun _ hi => hi, Or.inl rfl⟩

#print axioms sub_refl

theorem sub_trans (h : Sub σ τ) (k : Sub τ ρ) : Sub σ ρ := by
  refine ⟨k.inst, fun _ hx => h.dom _ (k.dom _ hx),
    fun _ hx => (k.target _ hx).trans (h.target _ (k.dom _ hx)),
    fun _ hx => k.atoms _ (h.atoms _ hx), ?_⟩
  rcases h.dim with rfl | hh
  · exact k.dim
  rcases k.dim with rfl | hk
  · exact Or.inr hh
  exact Or.inr (Nat.lt_trans hk hh)

#print axioms sub_trans

theorem sub_target (h : Inst11 σ) (k : Sub σ τ) :
    Same τ.Dom (target τ) (target σ) := by
  apply Same.of_eq
  intro x hx
  exact (k.inst.pre.output hx).symm.trans ((k.target x hx).trans (h.pre.output (k.dom x hx)))

#print axioms sub_target

theorem Toll.refl (h : Inst11 σ) : Toll σ σ 0 :=
  ⟨sub_refl h, by simp [bill], by simp [bill, drop], .refl⟩

#print axioms Toll.refl

theorem Toll.trans (h : Toll σ τ a) (k : Toll τ ρ b) : Toll σ ρ (a + b) := by
  obtain ⟨ha, hp, hr, ht⟩ := h
  obtain ⟨hb, hq, hs, hu⟩ := k
  refine ⟨sub_trans ha hb, ?_, ?_, .trans (ht.weaken ?_) (hu.weaken ?_)⟩
  all_goals unfold bill at *; try unfold drop at *
  all_goals omega

#print axioms Toll.trans

theorem Toll.mono (h : Toll σ τ a) (hab : a ≤ b) : Toll σ τ b := by
  obtain ⟨hs, hp, hr, ht⟩ := h
  exact ⟨hs, by omega, by omega, ht.weaken (by omega)⟩

#print axioms Toll.mono

theorem Toll.through (h : Toll σ τ a) (k : Toll τ ρ b) (he : a + b ≤ bill σ ρ) :
    a = bill σ τ ∧ b = bill τ ρ := by
  have := h.price
  have := k.price
  unfold bill at *
  omega

#print axioms Toll.through

theorem Toll.of_one (h : Sub σ τ) (hr : drop σ τ ≤ 1) (hp : bill σ τ ≤ a)
    (ha : 4 ≤ a) (ht : X11.Trail False σ τ) : Toll σ τ a :=
  ⟨h, hp, by omega, ht.at_most_one (by unfold drop at hr; omega) (by unfold bill at *; omega)⟩

#print axioms Toll.of_one

theorem Toll.of_pair (h : Sub σ τ) (hr : drop σ τ ≤ 2) (hp : bill σ τ ≤ 6)
    (ht : X11.Trail False σ τ) : Toll σ τ 7 := ⟨h, by omega, by omega, ht.weaken (by omega)⟩

#print axioms Toll.of_pair

theorem cut_drop {l : Signal11} {p : Nat} (hp : p ∈ σ.Fp) (e : Bool) :
    drop σ (cut11 σ l p e) = 1 := by
  have := cut_dim11 l hp e
  unfold drop
  omega

#print axioms cut_drop

theorem atomToll (h : Inst11 σ) (ha : Atom σ s) :
    ∃ τ, Toll σ τ 4 ∧ Fixed τ.Dom s := by
  obtain ⟨τ, ht, tr, hf, hp, hr⟩ := X11.atomFixRank h ha
  exact ⟨_, Toll.of_one ht (by unfold drop; omega) hp (by omega) tr, hf⟩

#print axioms atomToll

theorem pairToll (h : Inst11 σ) (ha : Atom σ s) (hb : Atom σ t) :
    ∃ τ, (Toll σ τ 4 ∧ Same τ.Dom s t) ∨
      (Toll σ τ 7 ∧ Fixed τ.Dom s ∧ Fixed τ.Dom t) := by
  obtain ⟨τ, ht, tr, hf, hd⟩ := X11.pairFixRank h ha hb
    (z := fun x => xor (s x) (t x)) ⟨false, fun _ _ => (Bool.xor_false _).symm⟩
  rcases hd with ⟨hp, hr⟩ | ⟨hp, hr, hs, hu⟩
  · exact ⟨_, .inl ⟨Toll.of_one ht (by unfold drop; omega) hp (by omega) tr, hf⟩⟩
  exact ⟨_, .inr ⟨Toll.of_pair ht (by unfold drop; omega) hp tr, hs, hu⟩⟩

#print axioms pairToll

theorem parityToll (h : Inst11 σ) (ha : Affine σ.Dom s) :
    ∃ τ, Toll σ τ 6 ∧ Fixed τ.Dom s := by
  obtain ⟨l, hl, he⟩ := ha
  by_cases hp : ∃ p ∈ σ.Fp, l (σ.dir p) = true
  · obtain ⟨p, hp, hu⟩ := hp
    obtain ⟨e, he'⟩ : ∃ e, cost11 σ l p e ≤ 6 := by
      have hc := cost_avg11 h l hp false
      by_cases h : cost11 σ l p false ≤ 6
      · exact ⟨false, h⟩
      exact ⟨!false, by omega⟩
    have ht := X11.netCutSub h hl hp hu e
    refine ⟨_, Toll.of_one ht (by rw [cut_drop hp]; omega) he' (by omega) (.one h hl hp hu e), ?_⟩
    exact (he.restrict ht.dom).fixed ⟨e, fun x hx => ((cut_dom11 h hl hp hu e x).mp hx).2⟩
  have hz : ∀ d ∈ chartDirs σ.Fp σ.dir, l d = false := by
    intro d hd
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hd
    exact Bool.eq_false_iff.mpr fun ho => hp ⟨p, hmem, ho⟩
  refine ⟨σ, (Toll.refl h).mono (by omega), he.fixed ⟨l σ.x0, ?_⟩⟩
  intro x hx
  obtain ⟨mask, rfl⟩ := hx
  change l (xorDir σ.x0 (spanShift (chartDirs σ.Fp σ.dir) mask)) = _
  rw [hl.map_xor, lin_span_zero11 hl _ hz mask, Bool.xor_false]

#print axioms parityToll

def Atoms (σ : State145) (v : Values) (X : List Nat) : Prop :=
  ∀ i ∈ X, Atom σ (wire v i)

variable {v w : Values} {X Y T Z P Q : List Nat} {R S : Rows}

theorem Atoms.affine (h : Atoms σ v X) (hl : Lin X Y R P) (hv : Holds σ.Dom v R) :
    ∀ i ∈ X ++ Y, Affine σ.Dom (wire v i) :=
  hl.affine hv (fun i hi => affine_atom (h i hi))

#print axioms Atoms.affine

theorem Atoms.sub (h : Atoms σ v X) (ht : Sub σ τ) : Atoms τ v X :=
  fun i hi => ht.atoms _ (h i hi)

#print axioms Atoms.sub

theorem Atoms.subset (h : Atoms σ v X) (ht : ∀ i ∈ T, i ∈ X) : Atoms σ v T :=
  fun i hi => h i (ht i hi)

#print axioms Atoms.subset

theorem Atoms.guess (h : Atoms σ v X) (hw : ∀ i ∈ X, ∀ x, w x i = v x i) :
    Atoms σ w X := by
  intro i hi
  rw [show wire w i = wire v i from funext (hw i hi)]
  exact h i hi

#print axioms Atoms.guess

theorem Atoms.move (h : Atoms σ v X) (ht : Sub σ τ)
    (hm : Move τ.Dom v X Y R P T Z S Q) : Atoms τ v T :=
  (h.sub ht).subset hm.inputs

#print axioms Atoms.move

theorem atoms_of_sources {n : Net} (h : Sources σ.Dom (Input σ) n) : Atoms σ n.v n.X := by
  intro i hi
  obtain ⟨_, ⟨j, hj, rfl⟩, he⟩ := h.input i hi
  exact atom_iff.mpr (Or.inr ⟨j, hj, he⟩)

#print axioms atoms_of_sources

end KnuthNet
