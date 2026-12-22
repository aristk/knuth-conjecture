import KnuthConjecture.Charts.Case5aInputElimination
import KnuthConjecture.LowerBound.Fix

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

theorem Min11.privateCut11 {σ : State145} (h : Min11 σ) {i j p g : Nat} (a : Bool)
    (hgl : g + 1 < σ.c.length) (hg : σ.c[g] = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩)
    (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j)
    (hg0 : g = 0) (hi1 : ports145 σ.c (.inp i) = 1) (hj1 : ports145 σ.c (.inp j) = 1) (e : Bool) :
    ∃ c1 : Circuit, WF c1 ∧
      (∀ x, circuitOutput c1 x = circuitOutput (cut11 σ (xor11 i j) p e).c x) ∧
      (∀ k, referencesInput c1 k = true →
        referencesInput (cut11 σ (xor11 i j) p e).c k = true) ∧
      (∀ k, referencesInput (cut11 σ (xor11 i j) p e).c k = true →
        k = rep145 (sc11 σ i j p e) i ∨ referencesInput c1 k = true) ∧
      LiveGates145 c1 ∧ c1.length + 1 = σ.c.length ∧ 1 ≤ cp145 c1 ∧
      ((cut11 σ (xor11 i j) p e).S.filter (referencesInput c1)).length + 2 ≤ reads145 σ := by
  have hjl : g < σ.c.length := by omega
  have hir : referencesInput σ.c i = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) i (Or.inl (by rw [hg]))
  have hjr : referencesInput σ.c j = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) j (Or.inr (by rw [hg]))
  have hiS : i ∈ σ.S := h.inst.pre.covers i hir
  have hjS : j ∈ σ.S := h.inst.pre.covers j hjr
  have hτ := cut_inst11 h.inst (xor11 i j) hp e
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
  have hports := h.live g hgl
  have hrd : ((cut11 σ (xor11 i j) p e).S.filter (referencesInput
      (rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c))).length + 2 ≤ reads145 σ := by
    let ρ := cleanSub145 (sc11 σ i j p e)
    have aux (c : Circuit) (hc : c = σ.c) :
        ((cut11 σ (xor11 i j) p e).S.filter (referencesInput
          (rewireAndDeleteGate 0 (Wire.const bv) false (subCircuit145 ρ c)))).length + 2 ≤
          (σ.S.filter (referencesInput c)).length := by
      cases c with
      | nil => rw [← hc] at hjl; simp at hjl
      | cons d t =>
        have hd : d = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩ := by
          subst g
          have he := List.getElem?_eq_getElem hjl
          rw [hg, ← hc] at he
          exact Option.some.inj he
        have eq : referencesInput (rewireAndDeleteGate 0 (Wire.const bv) false
            (subCircuit145 ρ (d :: t))) = referencesInput (subCircuit145 ρ t) := by
          funext k
          rw [rewireAndDeleteGate, ValidateWeightedGENormalization.referencesInput_deleteGate_eq_removeAt]
          change referencesInput (rewireCircuit 0 (Wire.const bv) false (subCircuit145 ρ t)) k = _
          exact referencesInput_rewireCircuit _ _ _ _ (by simp) _
        rw [eq]
        have sub (k : Nat) (hk : referencesInput t k = true) : referencesInput (d :: t) k = true := by
          simp [referencesInput] at hk ⊢
          exact Or.inr hk
        have hm := reads_sub145 ρ t σ.S (cut11 σ (xor11 i j) p e).S [] hτ.pre.Snodup
          (by simp) (fun k hk => h.inst.pre.covers k (hc ▸ sub k hk)) (by simp) (by simp)
        simp only [List.length_nil, Nat.add_zero] at hm
        rw [← hc, hd] at hi1 hj1
        have missing (k : Nat) (hk : ports145 t (.inp k) = 0) : referencesInput t k ≠ true := by
          intro hr
          obtain ⟨u, hu, hv⟩ := (referencesInput_iff145 _ _).mp hr
          have := one_le_ports145 hu hv
          omega
        have mi := missing i (by simpa [ports145, hij.symm] using hi1)
        have mj := missing j (by simpa [ports145, hij] using hj1)
        have bound : (i :: j :: σ.S.filter (referencesInput t)).length ≤
            (σ.S.filter (referencesInput (d :: t))).length := by
          apply chartList_length_le_of_nodup_subset
          · simp [hij, mi, mj]
            exact h.inst.pre.Snodup.filter _
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact List.mem_filter.mpr ⟨hiS, by rw [hc]; exact hir⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact List.mem_filter.mpr ⟨hjS, by rw [hc]; exact hjr⟩
          exact List.mem_filter.mpr ⟨(List.mem_filter.mp hk).1, sub k (List.mem_filter.mp hk).2⟩
        simp only [List.length_cons] at bound
        omega
    subst g
    exact aux σ.c rfl
  refine ⟨rewireAndDeleteGate g (Wire.const bv) false (cut11 σ (xor11 i j) p e).c, hwf1, hout1,
    hread1, ?_, hlive1, by omega, by omega, by omega⟩
  intro k hk
  rcases elim_refs11 (cut11 σ (xor11 i j) p e).c g bv k hk with hh | hh
  · left
    obtain ⟨_, hh⟩ := hh
    rcases hh with hh | hh
    · rw [hlhs] at hh
      exact (Wire.inp.inj hh).symm
    · rw [hrhs] at hh
      exact (Wire.inp.inj hh).symm
  · right
    exact hh

theorem Min11.privateXor11 {σ : State145} (h : Min11 σ) {i j p g : Nat} (a : Bool)
    (hgl : g + 1 < σ.c.length) (hg : σ.c[g] = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩)
    (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j)
    (hg0 : g = 0) (hi1 : ports145 σ.c (.inp i) = 1) (hj1 : ports145 σ.c (.inp j) = 1) : False := by
  have cut := h.privateCut11 a hgl hg hij hp hpl hg0 hi1 hj1
  have price (e : Bool) : 4 < cost11 σ (xor11 i j) p e := by
    obtain ⟨c, hw, ho, hr, _, hl, hn, hc, hd⟩ := cut e
    have ht := cut_inst11 h.inst (xor11 i j) hp e
    have hm := ht.replace hw (fun x _ => ho x) (fun k hk => ht.pre.covers k (hr k hk))
    have dim := cut_dim11 (σ := σ) (xor11 i j) hp e
    have big := h.size5.2.2.2
    unfold cost11
    apply Classical.byContradiction
    intro hn'
    have m := h.marks hm (show (cut11 σ (xor11 i j) p e).Fp.length < σ.Fp.length by omega)
      (fun q hq => Or.inl (hl q hq)) (show 10 < phi11 (cut11 σ (xor11 i j) p e) by omega)
    change (vWeight37 σ : Int) - ↑(c.length + ((cut11 σ (xor11 i j) p e).S.filter (referencesInput c)).length) + cp145 c < phi11 σ - phi11 (cut11 σ (xor11 i j) p e) at m
    have hv : vWeight37 σ = σ.c.length + reads145 σ := rfl
    omega
  have hjl : g < σ.c.length := by omega
  have hir : referencesInput σ.c i = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) i (Or.inl (by rw [hg]))
  have hjr : referencesInput σ.c j = true :=
    referencesInput_of_wire σ.c σ.c[g] (List.getElem_mem hjl) j (Or.inr (by rw [hg]))
  have hRe : ∀ k ∈ σ.S, k ∈ σ.Re := by
    have h0 := no_aux11 h
    unfold aux145 at h0
    exact mem_of_length145 σ.Re σ.S h.inst.pre.Renodup h.inst.pre.realSub (by omega)
  obtain ⟨e, hc6, hc6', hrep, hrepRe, k, k1, k2, hk1, hk2, hk12, hk1i, hk1j, hk2i, hk2j, hr1, hr2,
    hkS, hkR, hkR'⟩ := case5_cost11 h.inst (hRe i (h.inst.pre.covers i hir)) (hRe j (h.inst.pre.covers j hjr)) hij hp hpl price
  obtain ⟨c1, hwf1, hout1, hread1, hpers, hlive1, hlen1, hcp1, hrd⟩ :=
    cut e
  have hτ := cut_inst11 h.inst (xor11 i j) hp e
  have hτ2 := cut_inst11 h.inst (xor11 i j) hp (!e)
  have hdim := cut_dim11 (σ := σ) (xor11 i j) hp e
  obtain ⟨hr3, hl2, hv5, hphi⟩ := h.size5
  have he6 : phi11 σ - phi11 (cut11 σ (xor11 i j) p e) = 6 := hc6
  have he6' : phi11 σ - phi11 (cut11 σ (xor11 i j) p (!e)) = 6 := hc6'
  have hkne : k ≠ rep145 (sc11 σ i j p e) i := fun e' => hkR (e' ▸ hrepRe)
  obtain ⟨ρ1, hρeq⟩ : ∃ ρ1 : State145, ρ1 = { cut11 σ (xor11 i j) p e with c := c1 } := ⟨_, rfl⟩
  have hρc : ρ1.c = c1 := by rw [hρeq]
  have hρS : ρ1.S = (cut11 σ (xor11 i j) p e).S := by rw [hρeq]
  have hρRe : ρ1.Re = (cut11 σ (xor11 i j) p e).Re := by rw [hρeq]
  have hρFp : ρ1.Fp = (cut11 σ (xor11 i j) p e).Fp := by rw [hρeq]
  have hρFpl : ρ1.Fp.length = (cut11 σ (xor11 i j) p e).Fp.length := by rw [hρFp]
  have hρphi : phi11 ρ1 = phi11 (cut11 σ (xor11 i j) p e) := by rw [hρeq]; rfl
  have hρr : reads145 ρ1 = ((cut11 σ (xor11 i j) p e).S.filter (referencesInput c1)).length := by
    rw [hρeq]; rfl
  have hρ1 : Inst11 ρ1 := by
    rw [hρeq]
    exact hτ.replace hwf1 (fun x _ => hout1 x) (fun k hk => hτ.pre.covers k (hread1 k hk))
  have hkS' : k ∈ ρ1.S := by rw [hρS]; exact hkS
  have hkR1 : k ∉ ρ1.Re := by rw [hρRe]; exact hkR
  have hvσ : vWeight37 σ = σ.c.length + reads145 σ := rfl
  have hvρ : vWeight37 ρ1 = ρ1.c.length + reads145 ρ1 := rfl
  by_cases hkr : referencesInput c1 k = true
  · -- the pair is read: fix it
    obtain ⟨p', hp', hdk, b, hcb⟩ := fix_aux11 hρ1 hkS' hkR1
    have hω := cut_inst11 hρ1 (input11 k) hp' b
    have hdimω := cut_dim11 (σ := ρ1) (input11 k) hp' b
    have hP := sect145_pre hρ1.pre (input11 k) hp' b
    have hzK : ∀ j' ∈ [k], zeroCol145 (sect145 ρ1 (input11 k) p' b).Fp
        (sect145 ρ1 (input11 k) p' b).dir j' = true := fun j' hj' => by
      rw [List.mem_singleton.mp hj']
      exact cut_zero11 hdk
    have hrK : ∀ k' ∈ [k], referencesInput (sect145 ρ1 (input11 k) p' b).c k' = true :=
      fun k' hk' => by
        rw [List.mem_singleton.mp hk']
        show referencesInput ρ1.c k = true
        rw [hρc]
        exact hkr
    have hrc := reads_clean145 hP [k] (by simp) hrK hzK
    simp only [List.length_singleton] at hrc
    have hrc' : reads145 (cut11 ρ1 (input11 k) p' b) + 1 ≤ reads145 ρ1 := hrc
    have hcpω : cp145 (cut11 ρ1 (input11 k) p' b).c
        = cp145 ρ1.c + ports145 ρ1.c (Wire.inp k) := cp_subs11 hρ1 hkS' hdk b ρ1.c
    have hpk : 1 ≤ ports145 c1 (Wire.inp k) := by
      obtain ⟨gd, hgd, hk'⟩ := (referencesInput_iff145 _ _).mp hkr
      exact one_le_ports145 hgd hk'
    have hlive : LiveGates145 (cut11 ρ1 (input11 k) p' b).c :=
      clean_live11 (sect145 ρ1 (input11 k) p' b) (by
        show LiveGates145 ρ1.c
        rw [hρc]
        exact hlive1)
    have hlenω : (cut11 ρ1 (input11 k) p' b).c.length = ρ1.c.length :=
      subCircuit_length145 _ _
    have hcb' := hcb
    unfold cost11 at hcb'
    have hvω : vWeight37 (cut11 ρ1 (input11 k) p' b)
        = (cut11 ρ1 (input11 k) p' b).c.length + reads145 (cut11 ρ1 (input11 k) p' b) := rfl
    have hp10 : 10 < phi11 (cut11 ρ1 (input11 k) p' b) := by omega
    have hf : (cut11 ρ1 (input11 k) p' b).Fp.length < σ.Fp.length := by omega
    have hm := h.marks hω hf (fun q hq => Or.inl (hlive q hq)) hp10
    rw [hρc] at hcpω hlenω
    omega
  · -- the pair is unread: delete it
    have hu : referencesInput ρ1.c k = false := by
      rw [hρc]
      simpa using hkr
    have hu1 : referencesInput (cut11 σ (xor11 i j) p e).c k = false := by
      cases hh : referencesInput (cut11 σ (xor11 i j) p e).c k with
      | false => rfl
      | true =>
        rcases hpers k hh with e' | e'
        · exact absurd e' hkne
        · exact absurd e' hkr
    have hv : referencesInput (cut11 σ (xor11 i j) p (!e)).c k = false := by
      cases hh : referencesInput (cut11 σ (xor11 i j) p (!e)).c k with
      | false => rfl
      | true =>
        have := reads_half11 σ (xor11 i j) p (!e) e k hh
        rw [hu1] at this
        exact absurd this (by decide)
    have ha : (cut11 σ (xor11 i j) p (!e)).Accepting :=
      accepting_of_drop11 h.bad hτ2 (by omega)
    obtain ⟨ω, hω, hωc, hωF, hωS, hωR, hωphi, hωv, hωD⟩ := erase_aux11 hρ1 hτ2
      (by rw [hρS]; rfl) (by rw [hρFp]; rfl) (by rw [hρeq]; rfl) hkS' hkR1 hkR' hu hv ha
    have hf : ω.Fp.length < σ.Fp.length := by omega
    have hp10 : 10 < phi11 ω := by omega
    have hl : LiveOrFree145 ω.c := by
      rw [hωc, hρc]
      exact fun q hq => Or.inl (hlive1 q hq)
    have hm := h.marks hω hf hl hp10
    rw [hρc] at hvρ
    omega

theorem Min11.double11 {σ : State145} (h : Min11 σ) : ∃ i, referencesInput σ.c i = true ∧ ports145 σ.c (.inp i) = 2 := by
  apply Classical.byContradiction
  intro hn
  have hl := h.size5.2.1
  have hz : 0 < σ.c.length := by omega
  have op := h.operands hz
  obtain ⟨l, r⟩ := wf_operands145 σ.c h.inst.pre.wf 0 hz
  have inp (w : Wire) (hw : wireRefOk 0 w) (hc : ∀ b, w ≠ .const b) : ∃ i, w = .inp i := by
    cases w with
    | inp i => exact ⟨i, rfl⟩
    | const b => exact absurd rfl (hc b)
    | gate k => exact absurd hw (Nat.not_lt_zero k)
  obtain ⟨i, hi⟩ := inp _ l (fun b => (op.1 b).1)
  obtain ⟨j, hj⟩ := inp _ r (fun b => (op.1 b).2)
  have one (k : Nat) (hk : σ.c[0].lhs = .inp k ∨ σ.c[0].rhs = .inp k) :
      referencesInput σ.c k = true ∧ ports145 σ.c (.inp k) = 1 := by
    have hr := referencesInput_of_wire σ.c σ.c[0] (List.getElem_mem hz) k hk
    have := one_le_ports145 (List.getElem_mem hz) hk
    have := h.ports k
    have ne : ports145 σ.c (.inp k) ≠ 2 := fun e => hn ⟨k, hr, e⟩
    exact ⟨hr, by omega⟩
  obtain ⟨ir, ip⟩ := one i (.inl hi)
  obtain ⟨jr, jp⟩ := one j (.inr hj)
  cases hf : σ.c[0].fn with
  | andLike a b c => exact h.case4 hz a b c hf _ (.inl ⟨hi, hj⟩) jp
  | xorLike a =>
    have hij : i ≠ j := fun e => op.2 (by rw [hi, hj, e])
    obtain ⟨p, hp, hd⟩ := h.inst.distinct i (h.inst.pre.covers i ir) j (h.inst.pre.covers j jr) hij
    apply h.privateXor11 (g := 0) a (by omega) _ hij hp hd rfl ip jp
    rw [← hf, ← hi, ← hj]
