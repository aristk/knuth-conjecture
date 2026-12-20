import KnuthConjecture.Network.DeficitRank

set_option autoImplicit false

/-! # The common kernel of the read coordinates -/

namespace KnuthChart

open KnuthMatrix KnuthNet

abbrev Shift (σ : State145) (z : Bits) : Prop :=
  CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z

variable {σ τ : State145} {z u x y : Bits} {i j p : Nat}

theorem base (σ : State145) : σ.Dom σ.x0 :=
  ⟨[], by funext t; simp [spanShift_nil_right37]⟩

theorem Shift.add (h : Shift σ z) (hu : Shift σ u) : Shift σ (xorDir z u) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := hu
  obtain ⟨v, hv⟩ := spanShift_xor (chartDirs σ.Fp σ.dir) s t
  exact ⟨v, by funext k; simp [hv, xorDir, hs, ht]⟩

theorem Shift.of_dom (hx : σ.Dom x) (hy : σ.Dom (xorDir x z)) : Shift σ z := by
  have he : xorDir x (xorDir x z) = z := by funext k; simp [xorDir]
  exact he ▸ difference_direction hx hy

theorem Shift.restrict (h : Shift σ z) {l : Signal11} (hi : Inst11 σ)
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) (b : Bool)
    (he : l z = false) : Shift (cut11 σ l p b) z := by
  let τ := cut11 σ l p b
  have hcut := cut_dom11 hi hl hp ho b
  obtain ⟨hx, hx'⟩ := (hcut _).mp (base τ)
  exact Shift.of_dom (base τ) ((hcut _).mpr ⟨dom_translate hx h, by
    rw [hl.map_xor, hx', he, Bool.xor_false]⟩)

theorem Shift.lift (h : Shift τ z) (hm : ∀ x, τ.Dom x → σ.Dom x) : Shift σ z :=
  Shift.of_dom (hm _ (base τ)) (hm _ (dom_translate (base τ) h))

theorem Shift.col (h : Shift σ z) (he : colEq145 σ.Fp σ.dir i j = true) : z i = z j := by
  obtain ⟨v, _, hf, _⟩ := chart_shift (σ := σ) h
  have hform : form σ i = form σ j :=
    List.map_eq_map_iff.mpr ((colEq_true145 _ _ _ _).mp he)
  rw [← hf i, ← hf j, hform]

theorem Shift.zero_col (h : Shift σ z) (he : zeroCol145 σ.Fp σ.dir i = true) : z i = false := by
  obtain ⟨v, _, hf, _⟩ := chart_shift (σ := σ) h
  have hform : form σ i = zerosM145 σ.Fp.length :=
    List.map_eq_replicate_iff.mpr ((zeroCol_true145 _ _ _).mp he)
  rw [← hf i, hform, dotB_zerosM145]

theorem Shift.nonzero (h : Shift σ z) (hi : Inst11 σ) (hne : z ≠ fun _ => false) :
    ∃ p ∈ σ.Fp, z p = true := by
  apply Classical.byContradiction
  intro hn
  apply hne
  have h0 : Shift σ (fun _ => false) := ⟨[], by funext i; simp [spanShift_nil_right37]⟩
  exact coset_unique_a1 _ _ hi.pre.chart _ _ _ h h0 fun p hp =>
    Bool.eq_false_iff.mpr fun e => hn ⟨p, hp, e⟩

theorem Shift.preserved {l : Signal11} (h : Shift σ z)
    (hl : BoolLinearForm l) (he : ∀ p ∈ σ.Fp, l (σ.dir p) = false) : l z = false := by
  obtain ⟨v, hv⟩ := h
  have eq : z = spanShift (chartDirs σ.Fp σ.dir) v := by funext t; simp [hv]
  rw [eq]
  apply linearForm_spanShift hl
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact he p hp

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix

/-- An invisible shift fixes every coordinate used by a primary input. -/
structure Invisible (σ : State145) (n : Net) (a : Nat → Nat) (z : Bits) : Prop where
  shift : Shift σ z
  read : ∀ q ∈ n.X, z (a q) = false

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {z u x y : Bits} {i j p : Nat}

theorem Invisible.add (h : Invisible σ n a z) (hu : Invisible σ n a u) :
    Invisible σ n a (xorDir z u) :=
  ⟨Shift.add h.shift hu.shift, fun q hq => by simp [xorDir, h.read q hq, hu.read q hq]⟩

theorem Invisible.unread (h : Invisible σ n a z) (hi : z i = true) : i ∉ n.X.map a := by
  intro hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  exact Bool.false_ne_true ((h.read q hq).symm.trans hi)

theorem Invisible.agree (h : Invisible σ n a z) (ha : Reads σ n a) (hx : σ.Dom x)
    (q) (hq : q ∈ n.X) : n.v x q = n.v (xorDir x z) q :=
  (ha q hq).2.agree hx (dom_translate hx h.shift) (by simp [coord, xorDir, h.read q hq])

theorem Invisible.period (h : Invisible σ n a z) (ha : Reads σ n a) (hm : Fit σ n)
    (x) (hx : σ.Dom x) : target σ x = target σ (xorDir x z) :=
  hm.run.agree hx (dom_translate hx h.shift) (h.agree ha hx)

theorem Reads.invisible_iff (ha : Reads σ n a) :
    Separates σ.Dom n ↔ ∀ z, Invisible σ n a z → z = fun _ => false := by
  constructor
  · intro hs z hz
    have eq := hs _ (base σ) _ (dom_translate (base σ) hz.shift) (hz.agree ha (base σ))
    funext k
    have hh := congrFun eq k
    change σ.x0 k = xor (σ.x0 k) (z k) at hh
    revert hh; cases σ.x0 k <;> simp
  intro hh x hx y hy he
  have hz : Invisible σ n a (xorDir x y) :=
    ⟨difference_direction hx hy, fun q hq => by
      change xor (x (a q)) (y (a q)) = false
      rw [show x (a q) = y (a q) from (ha q hq).2.symm.agree hx hy (he q hq), Bool.xor_self]⟩
  exact funext fun k => bxor_false145 (congrFun (hh _ hz) k)

theorem Reads.separates_iff (ha : Reads σ n a) (hi : Inst11 σ) :
    Separates σ.Dom n ↔ Spans σ n a := by
  constructor
  · intro hs v hv he
    let z := spanShift (chartDirs σ.Fp σ.dir) v
    have hz : Invisible σ n a z := by
      refine ⟨⟨v, by funext k; simp [z]⟩, ?_⟩
      intro q hq
      unfold z
      rw [spanShift_chart37]
      exact he _ (List.mem_map.mpr ⟨_, hq, rfl⟩)
    have h0 := ha.invisible_iff.mp hs _ hz
    apply ann0_forms37 σ.Fp σ.Fp σ.dir hi.pre.chart (fun i hm => hm) v hv
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [← spanShift_chart37]
    exact congrFun h0 i
  intro hs x hx y hy he
  obtain ⟨v, hv, hf, _⟩ := chart_shift (σ := σ) (difference_direction hx hy)
  have hz : v = zerosM145 σ.Fp.length := by
    apply hs _ hv
    intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    rw [hf]
    exact ((ha q hq).2.diff hx hy).symm.trans (by
      change xor (n.v x q) (n.v y q) = false
      rw [he q hq, Bool.xor_self])
  funext k
  apply bxor_false145
  rw [hz] at hf
  exact (hf k).symm.trans (dotB_zerosM_right145 _ _)

end KnuthNet
