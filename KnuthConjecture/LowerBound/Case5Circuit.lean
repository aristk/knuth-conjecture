import KnuthConjecture.LowerBound.Case4
import KnuthConjecture.LowerBound.Case5Cost

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

/-- Neither coordinate of the pair vanishes after the section. -/
theorem xor11_nonvanish {σ : State145} (hi : Inst11 σ) {i j p : Nat} (hiS : i ∈ σ.S)
    (hjS : j ∈ σ.S) (hpl : σ.dir p i ≠ σ.dir p j) (e : Bool) :
    zeroCol145 (sc11 σ i j p e).Fp (sc11 σ i j p e).dir i = false := by
  have hcol := xor11_colEq hpl e
  rw [zeroCol_false145]
  by_cases hj : σ.dir p j = false
  · obtain ⟨q, hq, hqj⟩ := hi.nonzero j hjS
    have hqp : q ≠ p := fun e' => by
      rw [e', hj] at hqj
      exact absurd hqj (by decide)
    have hqF : q ∈ (sc11 σ i j p e).Fp := (List.mem_erase_of_ne hqp).mpr hq
    refine ⟨q, hqF, ?_⟩
    rw [(colEq_true145 _ _ _ _).mp hcol q hqF]
    show pivotDirection (xor11 i j) σ.dir p q j = true
    unfold pivotDirection
    split <;> simp [xorDir, hj, hqj]
  · have hi' : σ.dir p i = false := by
      cases h1 : σ.dir p i
      · rfl
      · cases h2 : σ.dir p j
        · exact absurd h2 hj
        · exact absurd (h1.trans h2.symm) hpl
    obtain ⟨q, hq, hqi⟩ := hi.nonzero i hiS
    have hqp : q ≠ p := fun e' => by
      rw [e', hi'] at hqi
      exact absurd hqi (by decide)
    have hqF : q ∈ (sc11 σ i j p e).Fp := (List.mem_erase_of_ne hqp).mpr hq
    refine ⟨q, hqF, ?_⟩
    show pivotDirection (xor11 i j) σ.dir p q i = true
    unfold pivotDirection
    split <;> simp [xorDir, hi', hqi]

/-- `reads_sub145` for a merge: a read coordinate whose image is also the image of another read
    coordinate costs one read. -/
theorem reads_sub_merge11 (ρ : Subst145) (c : Circuit) (S S' K : List Nat) (hS' : S'.Nodup)
    (hK : K.Nodup) (hcov : ∀ i, referencesInput c i = true → i ∈ S)
    (hKread : ∀ i ∈ K, referencesInput c i = true)
    (hKmerge : ∀ a ∈ K, ∃ a', a' ∉ K ∧ referencesInput c a' = true ∧ (ρ a').1 = (ρ a).1 ∧
      (ρ a).1 ≠ none) :
    (S'.filter (referencesInput (subCircuit145 ρ c))).length + K.length
      ≤ (S.filter (referencesInput c)).length := by
  have hpre : ∀ k ∈ S'.filter (referencesInput (subCircuit145 ρ c)),
      ∃ i, i ∉ K ∧ referencesInput c i = true ∧ (ρ i).1 = some k := by
    intro k hk
    obtain ⟨i, b, h1, h2⟩ := referencesInput_sub145 ρ c k (List.mem_filter.mp hk).2
    by_cases hiK : i ∈ K
    · obtain ⟨a', ha'K, ha'r, ha'e, _⟩ := hKmerge i hiK
      refine ⟨a', ha'K, ha'r, ?_⟩
      rw [ha'e, h2]
    · exact ⟨i, hiK, h1, by rw [h2]⟩
  let g : Nat → Nat := fun k =>
    (S.find? (fun i => referencesInput c i && decide ((ρ i).1 = some k) && decide (i ∉ K))).getD 0
  have hg : ∀ k ∈ S'.filter (referencesInput (subCircuit145 ρ c)),
      referencesInput c (g k) = true ∧ (ρ (g k)).1 = some k ∧ g k ∉ K := by
    intro k hk
    obtain ⟨i, hiK, h1, h2⟩ := hpre k hk
    have hex : (S.find? (fun i => referencesInput c i && decide ((ρ i).1 = some k)
        && decide (i ∉ K))).isSome :=
      List.find?_isSome.mpr ⟨i, hcov i h1, by simp [h1, h2, hiK]⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hex
    have := List.find?_some hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp only [g, hj, Option.getD_some]
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hnd1 : ((S'.filter (referencesInput (subCircuit145 ρ c))).map g).Nodup := by
    apply nodup_map_on145 g _ (hS'.filter _)
    intro a ha b hb hab
    have h1 := (hg a ha).2.1
    have h2 := (hg b hb).2.1
    rw [hab, h2] at h1
    exact (Option.some.inj h1).symm
  have hnd : ((S'.filter (referencesInput (subCircuit145 ρ c))).map g ++ K).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, hK, ?_⟩
    intro a ha b hb hab
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact (hg k hk).2.2 (hab ▸ hb)
  have hsub : ∀ a ∈ (S'.filter (referencesInput (subCircuit145 ρ c))).map g ++ K,
      a ∈ S.filter (referencesInput c) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact List.mem_filter.mpr ⟨hcov _ (hg k hk).1, (hg k hk).1⟩
    · exact List.mem_filter.mpr ⟨hcov _ (hKread a ha), hKread a ha⟩
  have := nodup_length_le145 _ _ hnd hsub
  rwa [List.length_append, List.length_map] at this

/-- A gate on two inputs whose value is a constant is eliminated by the constant move: the circuit
    stays live, and its constant ports are at least the ports of the gate. -/
theorem elim_const_gate11 (t : Circuit) (hwf : WF t) (hlive : LiveGates145 t) (g : Nat)
    (hgl : g + 1 < t.length) (hjl : g < t.length) (hl : ∀ m, t[g].lhs ≠ Wire.gate m)
    (hr : ∀ m, t[g].rhs ≠ Wire.gate m) (hnc : cpG145 t[g] = 0)
    (bv : Bool) (hbv : ∀ x prior, evalGate t[g].fn
      (getWire x prior t[g].lhs) (getWire x prior t[g].rhs) = bv) :
    WF (rewireAndDeleteGate g (Wire.const bv) false t) ∧
      (rewireAndDeleteGate g (Wire.const bv) false t).length + 1 = t.length ∧
      (∀ x, circuitOutput (rewireAndDeleteGate g (Wire.const bv) false t) x
        = circuitOutput t x) ∧
      (∀ i, referencesInput (rewireAndDeleteGate g (Wire.const bv) false t) i = true →
        referencesInput t i = true) ∧
      ports145 t (Wire.gate g) ≤ cp145 (rewireAndDeleteGate g (Wire.const bv) false t) ∧
      LiveGates145 (rewireAndDeleteGate g (Wire.const bv) false t) := by
  have hzk : ∀ k, Wire.const bv = Wire.gate k → k < g := fun k hk =>
    absurd hk (fun e => Wire.noConfusion e)
  obtain ⟨hwf1, hlen1, hout1, hread1, hpp1, hcp1, hports1⟩ :=
    elim_move145 t hwf g hgl (Wire.const bv) false hzk
      (fun u hu => absurd hu (fun e => Wire.noConfusion e)) (fun x => by
        rw [runCircuitAux_getD_eq_evalGate t hwf x g hjl]
        refine (hbv x (runCircuitAux x [] t)).trans ?_
        cases bv <;> rfl)
  have hzc : isConstW145 (Wire.const bv) = true := rfl
  simp only [hzc, ite_true] at hcp1
  have hwfg := WFFrom_get 0 t hwf g hjl
  have hwl : wireRefOk g t[g].lhs := by simpa using hwfg.1
  have hwr : wireRefOk g t[g].rhs := by simpa using hwfg.2
  have hRj : (rewireCircuit g (Wire.const bv) false t)[g]'(by simpa using hjl) = t[g] := by
    have e : (rewireCircuit g (Wire.const bv) false t)[g]'(by simpa using hjl)
        = rewireGate g (Wire.const bv) false t[g] := by simp [rewireCircuit]
    rw [e]
    exact rewireGate_eq_self_of_le g g (Wire.const bv) false _ (Nat.le_refl g) hwl hwr
  refine ⟨hwf1, hlen1, hout1, hread1, by omega, ?_⟩
  intro m hm
  by_cases hmg : m < g
  · have hdel := ports_deleteGate_below11 g m
      (rewireCircuit g (Wire.const bv) false t) (by simpa using hjl) hmg
    rw [hRj, ite_eq_right (hl m), ite_eq_right (hr m)] at hdel
    have hrw := ports_rewire_ne145 g (Wire.const bv) false (Wire.gate m)
      (fun e => by
        have : m = g := by injection e
        omega)
      (fun e => Wire.noConfusion e) t
    have h1 := hlive m (by omega)
    unfold rewireAndDeleteGate
    omega
  · rw [hports1 m (by omega)]
    exact hlive (m + 1) (by omega)

/-- **Case 5, the circuit side.**  An XOR gate `x_i ⊕ x_j` of outdegree at least two: fixing it
    to either value costs more than four. -/
theorem Min11.case5_price {σ : State145} (h : Min11 σ) {i j p g : Nat} (a : Bool)
    (hgl : g + 1 < σ.c.length) (hg : σ.c[g] = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩)
    (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j)
    (hports : 2 ≤ ports145 σ.c (Wire.gate g)) (e : Bool) :
    4 < cost11 σ (xor11 i j) p e := by
  by_cases hc : 4 < cost11 σ (xor11 i j) p e
  · exact hc
  exfalso
  have hjl : g < σ.c.length := by omega
  have hir : referencesInput σ.c i = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) i (Or.inl (by rw [hg]))
  have hjr : referencesInput σ.c j = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) j (Or.inr (by rw [hg]))
  have hiS : i ∈ σ.S := h.inst.pre.covers i hir
  have hjS : j ∈ σ.S := h.inst.pre.covers j hjr
  have hP := sect145_pre h.inst.pre (xor11 i j) hp e
  have hτ := cut_inst11 h.inst (xor11 i j) hp e
  have hdim := cut_dim11 (σ := σ) (xor11 i j) hp e
  have hcol := xor11_colEq hpl e
  have hnvi := xor11_nonvanish h.inst hiS hjS hpl e
  have hnvj : zeroCol145 (sc11 σ i j p e).Fp (sc11 σ i j p e).dir j = false := by
    rw [← zeroCol_congr145 _ _ hcol]
    exact hnvi
  have hrep : rep145 (sc11 σ i j p e) j = rep145 (sc11 σ i j p e) i :=
    rep_congr145 (sc11 σ i j p e) hjS (colEq_symm145 hcol)
  have hiP : i ∈ (sc11 σ i j p e).S := hiS
  have hjP : j ∈ (sc11 σ i j p e).S := hjS
  have hρi : cleanSub145 (sc11 σ i j p e) i
      = (some (rep145 (sc11 σ i j p e) i), kappa145 (sc11 σ i j p e) i) := by
    unfold cleanSub145
    rw [ite_eq_left hiP, hnvi]
    rfl
  have hρj : cleanSub145 (sc11 σ i j p e) j
      = (some (rep145 (sc11 σ i j p e) i), kappa145 (sc11 σ i j p e) j) := by
    unfold cleanSub145
    rw [ite_eq_left hjP, hnvj, hrep]
    rfl
  have hlen : (cut11 σ (xor11 i j) p e).c.length = σ.c.length := subCircuit_length145 _ _
  have hget : (cut11 σ (xor11 i j) p e).c[g]'(by omega)
      = subGate145 (cleanSub145 (sc11 σ i j p e)) σ.c[g] := List.getElem_map _
  have hgl' : g < (cut11 σ (xor11 i j) p e).c.length := by omega
  have hlhs : (cut11 σ (xor11 i j) p e).c[g].lhs = Wire.inp (rep145 (sc11 σ i j p e) i) := by
    rw [hget]
    show subWire145 _ σ.c[g].lhs = _
    rw [hg]
    simp [subWire145, hρi]
  have hrhs : (cut11 σ (xor11 i j) p e).c[g].rhs = Wire.inp (rep145 (sc11 σ i j p e) i) := by
    rw [hget]
    show subWire145 _ σ.c[g].rhs = _
    rw [hg]
    simp [subWire145, hρj]
  have hfn : ∃ b' : Bool, (cut11 σ (xor11 i j) p e).c[g].fn = GateFn.xorLike b' := by
    refine ⟨xor a (xor (negWire145 (cleanSub145 (sc11 σ i j p e)) (Wire.inp i))
      (negWire145 (cleanSub145 (sc11 σ i j p e)) (Wire.inp j))), ?_⟩
    rw [hget]
    show flipFn145 σ.c[g].fn _ _ = _
    rw [hg]
    rfl
  obtain ⟨bv, hbvfn⟩ := hfn
  have hbv : ∀ x prior, evalGate (cut11 σ (xor11 i j) p e).c[g].fn
      (getWire x prior (cut11 σ (xor11 i j) p e).c[g].lhs)
      (getWire x prior (cut11 σ (xor11 i j) p e).c[g].rhs) = bv := by
    intro x prior
    rw [hbvfn, hlhs, hrhs]
    simp [evalGate, getWire]
  have hnc : cpG145 (cut11 σ (xor11 i j) p e).c[g] = 0 := by
    unfold cpG145
    rw [hlhs, hrhs]
    rfl
  have hlive : LiveGates145 (cut11 σ (xor11 i j) p e).c :=
    clean_live11 (sc11 σ i j p e) h.live
  obtain ⟨hwf1, hlen1, hout1, hread1, hcp1, hlive1⟩ :=
    elim_const_gate11 (cut11 σ (xor11 i j) p e).c hτ.pre.wf hlive g (by omega) hgl'
      (fun m => by rw [hlhs]; exact fun e' => Wire.noConfusion e')
      (fun m => by rw [hrhs]; exact fun e' => Wire.noConfusion e') hnc bv hbv
  have hpt : ports145 (cut11 σ (xor11 i j) p e).c (Wire.gate g) = ports145 σ.c (Wire.gate g) :=
    ports_sub_gate145 (cleanSub145 (sc11 σ i j p e)) g σ.c
  -- the reads
  have hmerge := reads_sub_merge11 (cleanSub145 (sc11 σ i j p e)) σ.c σ.S
    (cut11 σ (xor11 i j) p e).S [i] hτ.pre.Snodup (by simp)
    h.inst.pre.covers (fun k hk => by rw [List.mem_singleton.mp hk]; exact hir)
    (fun a ha => ⟨j, by simp [hij.symm], hjr, by
      rw [List.mem_singleton.mp ha, hρj, hρi], by
      rw [List.mem_singleton.mp ha, hρi]; simp⟩)
  have hrd : ((cut11 σ (xor11 i j) p e).S.filter
      (referencesInput (rewireAndDeleteGate g (Wire.const bv) false
        (cut11 σ (xor11 i j) p e).c))).length
      ≤ ((cut11 σ (xor11 i j) p e).S.filter
        (referencesInput (subCircuit145 (cleanSub145 (sc11 σ i j p e)) σ.c))).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun k _ => hread1 k)
  -- the count
  have ht0 : Inst11 { cut11 σ (xor11 i j) p e with
      c := rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c } :=
    hτ.replace hwf1 (fun x _ => hout1 x) (fun k hk => hτ.pre.covers k (hread1 k hk))
  have hphi := h.size.2.2.2
  unfold cost11 at hc
  have hp10 : 10 < phi11 { cut11 σ (xor11 i j) p e with
      c := rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c } := by
    have he : phi11 { cut11 σ (xor11 i j) p e with
      c := rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c }
      = phi11 (cut11 σ (xor11 i j) p e) := rfl
    omega
  have hf : ({ cut11 σ (xor11 i j) p e with
      c := rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c }).Fp.length
      < σ.Fp.length := by
    show (cut11 σ (xor11 i j) p e).Fp.length < σ.Fp.length
    omega
  have hm := h.marks ht0 hf (fun q hq => Or.inl (hlive1 q hq)) hp10
  have he : phi11 { cut11 σ (xor11 i j) p e with
      c := rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c }
      = phi11 (cut11 σ (xor11 i j) p e) := rfl
  have hvσ : vWeight37 σ = σ.c.length + (σ.S.filter (referencesInput σ.c)).length := rfl
  have hvτ : vWeight37 { cut11 σ (xor11 i j) p e with
      c := rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c }
      = (rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c).length
        + ((cut11 σ (xor11 i j) p e).S.filter (referencesInput
          (rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c))).length :=
    rfl
  have hcpτ : cp145 ({ cut11 σ (xor11 i j) p e with
      c := rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c }).c
      = cp145 (rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c) := rfl
  simp only [List.length_singleton] at hmerge
  omega

/-- **Case 5, first cut.**  An XOR gate `x_i ⊕ x_j` of outdegree at least two at a minimum
    counterexample: both halves of fixing it cost six, and on one of them a second real pair
    merges into a constant sum. -/
theorem Min11.case5_pair {σ : State145} (h : Min11 σ) {i j p g : Nat} (a : Bool)
    (hgl : g + 1 < σ.c.length) (hg : σ.c[g] = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩)
    (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j)
    (hports : 2 ≤ ports145 σ.c (Wire.gate g)) :
    ∃ e : Bool, cost11 σ (xor11 i j) p e = 6 ∧ cost11 σ (xor11 i j) p (!e) = 6 ∧
      rep145 (sc11 σ i j p e) j = rep145 (sc11 σ i j p e) i ∧
      rep145 (sc11 σ i j p e) i ∈ (cut11 σ (xor11 i j) p e).Re ∧ SecondPair11 σ i j p e := by
  have hjl : g < σ.c.length := by omega
  have hir : referencesInput σ.c i = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) i (Or.inl (by rw [hg]))
  have hjr : referencesInput σ.c j = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) j (Or.inr (by rw [hg]))
  have hRe : ∀ k ∈ σ.S, k ∈ σ.Re := by
    have h0 := no_aux11 h
    unfold aux145 at h0
    exact mem_of_length145 σ.Re σ.S h.inst.pre.Renodup h.inst.pre.realSub (by omega)
  exact case5_cost11 h.inst (hRe i (h.inst.pre.covers i hir)) (hRe j (h.inst.pre.covers j hjr))
    hij hp hpl (fun e => Min11.case5_price h a hgl hg hij hp hpl hports e)
