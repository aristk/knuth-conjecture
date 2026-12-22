import KnuthConjecture.Network.TriangleRead
import KnuthConjecture.Network.LinearMasks
import KnuthConjecture.Network.ReadProducts

set_option autoImplicit false

/-! # A triangle with reads cannot share its third name -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j k t p : Nat} {l : Signal11}

theorem PairAt.unique (h : PairAt σ l i j) (hi : Inst37 σ) (h' : PairAt σ l i k) : j = k := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨p, hp, hd⟩ := (inst11_of_inst37 hi).distinct j (hi.normal.realSub _ h.right)
    k (hi.normal.realSub _ h'.right) hn
  have he := (h.sum p hp).trans (h'.sum p hp).symm
  exact hd (by simpa using he)

theorem PairAt.dir (h : PairAt σ l i j) (hl : BoolLinearForm l)
    {z : Bits} (hz : Shift σ z) : xor (z i) (z j) = l z := by
  have hh := hz.preserved (linear_xor (boolLinear_pair114 i j) hl) (by
    intro q hq
    change xor (xor (σ.dir q i) (σ.dir q j)) (l (σ.dir q)) = false
    rw [h.sum q hq, Bool.xor_self])
  exact bxor_false145 hh

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {b : Bool} {i j k t u v p : Nat}

namespace Equality

theorem fixed_pair_distinct (h : Equality σ n a) (sub : Sub σ τ)
    (hd : τ.Fp.length < σ.Fp.length) (hp : 14 < phi11 τ) (hc : phi11 σ ≤ phi11 τ + 4)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hne : i ≠ j)
    (fi : Fixed τ.Dom (n.port i)) (fj : Fixed τ.Dom (n.port j)) :
    DistinctInputs τ.Dom n.v ((n.X.erase i).erase j) := by
  have hu := h.fit.sub sub
  have hm := varies_large sub.inst (by omega)
  obtain ⟨_, _, ha, hg⟩ := hu.run.lin.fix_pair hu.run.holds hi hj hne fi fj
  obtain ⟨m, _, hb, hx, hc'⟩ := hu.run.move h.basic hm ha
  have h1 : 0 < (n.R.flatten ++ n.P).count i := List.count_pos_iff.mpr (h.basic.used i hi)
  have h2 : 0 < (n.R.flatten ++ n.P).count j := List.count_pos_iff.mpr (h.basic.used j hj)
  unfold Net.linearCost at hc'
  have := h.price
  have ht := (h.paid (hu.rebuilt hb) (by omega) (by omega) (by omega)).2.inputs hm
  rwa [hx, hb.val] at ht

theorem pair_clash (h : Equality σ n a) (hl : i ∈ n.X.map a) (hr : j ∈ n.X.map a)
    (hm : PairAt σ (input11 k) i j) (hp : p ∈ σ.Fp) (ho : σ.dir p k = true) (b : Bool) :
    ¬DistinctInputs (cut11 σ (input11 k) p b).Dom n.v n.X := by
  intro ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
  obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hr
  have sub := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear k) hp ho b
  have hs' := (h.reads _ hs).2.restrict sub.dom
  have ht' := (h.reads _ htm).2.restrict sub.dom
  have eq := ht.unique _ hs _ htm (hs'.trans ((same_of_col sub.inst (hm.equal hp ho)).trans ht'.symm))
  exact hm.ne hp ho (congrArg a eq)

theorem pair_overlap (h : Equality σ n a) (hl : i ∈ n.X.map a) (hr : j ∈ n.X.map a)
    (hm : PairAt σ (input11 k) i j) (hk : k ∈ σ.Re) (hq : 18 ≤ phi11 σ)
    (hp : p ∈ σ.Fp) (ho : σ.dir p k = true)
    (hc : cost11 σ (input11 k) p b ≤ 2) (hn : PairAt σ (input11 k) u v) :
    u = i ∨ u = j := by
  have lin : BoolLinearForm (input11 k) := coordinateEvaluation_boolLinear k
  have ht := h.pair_clash hl hr hm hp ho b
  have hz := h.cheap hq lin hp ho ht hc
  have he := cost_exact11 h.fit.inst (input11 k) hp b
  dsimp only at he
  rw [hz, List.length_nil] at he
  have h1 : 0 < hOne145 (sect145 σ (input11 k) p b) :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨hk, cut_zero11 ho⟩)
  have h2 : 0 < cost11 σ (input11 k) p b := by
    apply Int.lt_of_not_ge
    intro hh
    unfold cost11 at hh
    have := h.price
    have := cut_dim11 (input11 k) hp b
    have sub := X11.netCutSub h.fit.inst lin hp ho b
    exact ht ((h.paid (h.fit.sub sub) (by omega) (by omega) (by omega)).2.inputs
      (varies_large sub.inst (by omega)))
  rw [← pairZ_swap_distinct145 h.fit.inst.pre h.fit.inst.distinct _ hp b] at he
  let P := sect145 σ (input11 k) p (!b)
  have hZ {s t} (ha : PairAt σ (input11 k) s t) : rep145 P s ∈ pairZ145 P :=
    (ha.other h.inst hp ho (b := b)).mpr (by rw [hz]; simp)
  have hl' : (pairZ145 P).length = 1 := by
    have := List.length_pos_of_mem (hZ hm)
    unfold P at *
    omega
  obtain ⟨r, hr'⟩ := List.length_eq_one_iff.mp hl'
  have hi := hZ hm
  have hu := hZ hn
  rw [hr', List.mem_singleton] at hi hu
  apply (hm.members h.inst hp ho (!b)).2.2.2.1
  change u ∈ cls145 P (rep145 P i)
  rw [hi, ← hu]
  exact (mem_cls145 _ _ _).mpr ⟨h.inst.normal.realSub _ hn.left,
    colEq_symm145 (rep_colEq145 P (h.inst.normal.realSub _ hn.left)).2⟩

#print axioms pair_overlap


theorem free (h : Equality σ n a) (hd : n.X.length = σ.Fp.length) : FreeOn σ (n.X.map a) :=
  freeOn_of_ann (by simpa only [List.map_map, Function.comp_def, Spans] using h.span)
    (by simpa using hd)

private theorem paid_pair (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hk : k ∈ σ.Re) (hk' : k ∉ n.X.map a) (hp : p ∈ σ.Fp) (ho : σ.dir p k = true)
    (hz : t ∈ pairZ145 (sect145 σ (input11 k) p b)) (hc : cost11 σ (input11 k) p b ≤ 4) :
    ∃ i ∈ n.X.map a, ∃ j ∈ n.X.map a, PairAt σ (input11 k) i j ∧
      rep145 (sect145 σ (input11 k) p b) i = t ∧
      ∀ u ∈ n.X.map a, ∀ v ∈ n.X.map a, PairAt σ (input11 k) u v → u = i ∨ u = j := by
  let τ := cut11 σ (input11 k) p b
  have hl : BoolLinearForm (input11 k) := coordinateEvaluation_boolLinear _
  have sub : Sub σ τ := X11.netCutSub h.fit.inst hl hp ho b
  have hd : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ hp b)
  change phi11 σ - phi11 τ ≤ 4 at hc
  obtain ⟨ht, ht'⟩ := (mem_cancel_iff h.inst hp).mp hz
  have credit : phi11 σ ≤ phi11 τ + 4 := by omega
  obtain ⟨i, hi, he⟩ := h.col_read hl hp ho (h.zero_read sub hd credit ht ht')
  obtain ⟨j, hm, hrep⟩ := PairAt.of_cancel h.inst (l := input11 k) ho hz (h.read_real hi) he
  have hj : j ∈ n.X.map a := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, g⟩ := h.reads.primary h.inst h.opt h.basic hs
    obtain ⟨_, _, _, h'⟩ := h.one_pair g hq hroom (hm.turn hk)
    exact (h'.resolve_left (fun h => hk' h.1)).1
  refine ⟨i, hi, j, hj, hm, hrep, fun u hu v hv hn => ?_⟩
  apply Classical.byContradiction
  intro notin
  obtain ⟨he1, he2⟩ := not_or.mp notin
  have ne1 : v ≠ i := fun e => he2 (hm.unique h.inst (by rw [← e]; exact hn.swap) |>.symm)
  have ne2 : v ≠ j := fun e => he1 (hm.swap.unique h.inst (by rw [← e]; exact hn.swap) |>.symm)
  rcases hroom with hq' | hf
  · obtain ⟨ρ, hs, _, hphi, _, hf⟩ := zero_section sub.inst
      (sub.inst.accepts (by omega)) (by omega) ht ht'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hj
    have hr' := (h.reads _ hr).2.restrict sub.dom
    have hi' := (hr'.trans (same_of_col sub.inst he)).restrict hs.dom
    have hj' := (((h.reads _ hsm).2.restrict sub.dom).trans
      ((same_of_col sub.inst (hm.equal hp ho)).symm.trans (same_of_col sub.inst he))).restrict hs.dom
    have hd' := h.fixed_pair_distinct (sub_trans sub hs) (Nat.lt_of_le_of_lt (sub_rank hs) hd)
      (by omega) (by omega) hr hsm (fun e => hm.ne hp ho (congrArg a e))
      (hi'.fixed hf) (hj'.fixed hf)
    have mem {w} (hw : w ∈ n.X) (he : a w ≠ a r) (he' : a w ≠ a s) :
        w ∈ (n.X.erase r).erase s :=
      (List.mem_erase_of_ne (fun e => he' (congrArg a e))).mpr
        ((List.mem_erase_of_ne (fun e => he (congrArg a e))).mpr hw)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have ht := hd'.lift hs.dom
    have eq := ht.unique _ (mem hd he1 he2) _ (mem he ne1 ne2)
      (((h.reads _ hd).2.restrict sub.dom).trans ((same_of_col sub.inst (hn.equal hp ho)).trans
        ((h.reads _ he).2.restrict sub.dom).symm))
    exact hn.ne hp ho (congrArg a eq)
  obtain ⟨z, hz, hz'⟩ := (h.free hf).unit i
  have hn' := (hm.dir hl hz).trans (hn.dir hl hz).symm
  have hij := hm.ne hp ho
  simp [hz' _ hi, hz' _ hj, hz' _ hu, hz' _ hv, unitDir, ne1, he1, hij.symm] at hn'


theorem third (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hk : k ∈ σ.Re) (hk' : k ∉ n.X.map a) (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a)
    (hm : PairAt σ (input11 k) i j) (hn : PairAt σ (input11 k) u v) : u = i ∨ u = j := by
  obtain ⟨p, hp, ho⟩ := h.inst.normal.nonzero k (h.inst.normal.realSub _ hk)
  obtain ⟨b, _, _, hz, _⟩ := cancelling_phase h.inst hp hn.left hn.right
    (hn.ne hp ho) (hn.survives h.inst hp ho) (hn.equal hp ho)
  by_cases hc : cost11 σ (input11 k) p b ≤ 4
  · obtain ⟨r, hr, s, hs, ha, he, hu⟩ := h.paid_pair hq hroom hk hk' hp ho hz hc
    have H := hu _ hi _ hj hm
    have hr' : r = u ∨ r = v := by
      apply (hn.members h.inst hp ho b).2.2.2.1
      change rep145 (sect145 σ (input11 k) p b) r = rep145 (sect145 σ (input11 k) p b) u at he
      rw [← he]
      exact (mem_cls145 _ _ _).mpr ⟨h.inst.normal.realSub _ ha.left,
        colEq_symm145 (rep_colEq145 (sect145 σ (input11 k) p b) (h.inst.normal.realSub _ ha.left)).2⟩
    have hu' : u = r ∨ u = s := by
      rcases hr' with rfl | rfl
      · exact .inl rfl
      exact .inr (hn.swap.unique h.inst ha)
    rcases H with rfl | rfl
    · rw [hm.unique h.inst ha]
      exact hu'
    rw [hm.unique h.inst ha.swap]
    exact hu'.symm
  have he := cost_input11 h.fit.inst (h.inst.normal.realSub _ hk) hp ho b
  rw [ite_eq_left hk] at he
  have := cost_even11 σ (input11 k) p b
  exact h.pair_overlap hi hj hm hk hq hp ho (b := !b) (by omega) hn

#print axioms third

end Equality
end KnuthNet
