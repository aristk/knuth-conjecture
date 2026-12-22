import KnuthConjecture.LowerBound.Case5Circuit

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

theorem cpW_subs11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) (bb : Bool) (w : Wire) :
    (if isConstW145 (subWire145 (cleanSub145 (sect145 σ (input11 i) p bb)) w) then 1 else 0 : Nat)
      = (if isConstW145 w then 1 else 0) + (if w = Wire.inp i then 1 else 0) := by
  cases w with
  | const b => simp [subWire145, isConstW145]
  | gate q => simp [subWire145, isConstW145]
  | inp k =>
    by_cases hk : k = i
    · subst hk
      rw [subWire_inp11 hiS hpi bb]
      simp [isConstW145]
    · have h := isConst_sub11 hi hiS hpi bb (w := Wire.inp k) (fun b => Wire.noConfusion)
      have hne : Wire.inp k ≠ Wire.inp i := fun e => hk (by injection e)
      have hf : isConstW145 (subWire145 (cleanSub145 (sect145 σ (input11 i) p bb))
          (Wire.inp k)) = false := by
        cases hh : isConstW145 (subWire145 (cleanSub145 (sect145 σ (input11 i) p bb))
          (Wire.inp k)) with
        | false => rfl
        | true => exact absurd (h.mp hh) hne
      rw [hf]
      simp [isConstW145, hne]

theorem cpG_subs11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) (bb : Bool) (g : GateDef) :
    cpG145 (subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) g)
      = cpG145 g + ((if g.lhs = Wire.inp i then 1 else 0) + (if g.rhs = Wire.inp i then 1 else 0)) := by
  have h1 := cpW_subs11 hi hiS hpi bb g.lhs
  have h2 := cpW_subs11 hi hiS hpi bb g.rhs
  show (if isConstW145 (subWire145 _ g.lhs) then 1 else 0)
      + (if isConstW145 (subWire145 _ g.rhs) then 1 else 0) = cpG145 g + _
  unfold cpG145
  omega

/-- The constant ports after fixing the input `i`: the old ones and the ports that read `i`. -/
theorem cp_subs11 {σ : State145} (hi : Inst11 σ) {i p : Nat} (hiS : i ∈ σ.S)
    (hpi : σ.dir p i = true) (bb : Bool) : ∀ c : Circuit,
    cp145 (subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb)) c)
      = cp145 c + ports145 c (Wire.inp i)
  | [] => rfl
  | g :: t => by
    have h1 : subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb)) (g :: t)
        = subGate145 (cleanSub145 (sect145 σ (input11 i) p bb)) g
          :: subCircuit145 (cleanSub145 (sect145 σ (input11 i) p bb)) t := rfl
    rw [h1, cp_cons145, cp_cons145, ports_cons145, cp_subs11 hi hiS hpi bb t,
      cpG_subs11 hi hiS hpi bb g]
    omega

theorem mem_removeAt_idx11 {α : Type} :
    ∀ (l : List α) (j m : Nat) (hm : m < l.length), m ≠ j → l[m] ∈ removeAt j l
  | [], _, _, hm, _ => by simp at hm
  | a :: rest, 0, 0, _, h => absurd rfl h
  | a :: rest, 0, m + 1, hm, _ => by
    have hm' : m < rest.length := by simpa using hm
    show rest[m] ∈ rest
    exact List.getElem_mem hm'
  | a :: rest, j + 1, 0, _, _ => by
    show a ∈ a :: removeAt j rest
    exact List.mem_cons_self
  | a :: rest, j + 1, m + 1, hm, h => by
    have hm' : m < rest.length := by simpa using hm
    show rest[m] ∈ a :: removeAt j rest
    exact List.mem_cons_of_mem _ (mem_removeAt_idx11 rest j m hm' (fun e => h (by omega)))

/-- An input read before the elimination is read after it, unless it was an operand of the
    eliminated gate. -/
theorem elim_refs11 (t : Circuit) (g : Nat) (bv : Bool) (k : Nat)
    (h : referencesInput t k = true) :
    (∃ hg : g < t.length, t[g].lhs = Wire.inp k ∨ t[g].rhs = Wire.inp k) ∨
      referencesInput (rewireAndDeleteGate g (Wire.const bv) false t) k = true := by
  obtain ⟨gd, hgd, hk⟩ := (referencesInput_iff145 _ _).mp h
  obtain ⟨m, hm, hmg⟩ := List.getElem_of_mem hgd
  by_cases hmgi : m = g
  · subst hmgi
    left
    exact ⟨hm, by rw [hmg]; exact hk⟩
  · right
    rw [referencesInput_iff145]
    unfold rewireAndDeleteGate deleteGate rewireCircuit
    have hm2 : m < (t.map (rewireGate g (Wire.const bv) false)).length := by simpa using hm
    have hmem := mem_removeAt_idx11 (t.map (rewireGate g (Wire.const bv) false)) g m hm2 hmgi
    refine ⟨shiftGate g ((t.map (rewireGate g (Wire.const bv) false))[m]),
      List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩
    rw [List.getElem_map, hmg]
    rcases hk with hk | hk
    · left
      simp [shiftGate, rewireGate, rewireWire, shiftDownWire, hk]
    · right
      simp [shiftGate, rewireGate, rewireWire, shiftDownWire, hk]

theorem Min11.case5_first_cut {σ : State145} (h : Min11 σ) {i j p g : Nat} (a : Bool)
    (hgl : g + 1 < σ.c.length) (hg : σ.c[g] = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩)
    (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j)
    (hports : 2 ≤ ports145 σ.c (Wire.gate g)) (e : Bool) :
    ∃ c1 : Circuit, WF c1 ∧
      (∀ x, circuitOutput c1 x = circuitOutput (cut11 σ (xor11 i j) p e).c x) ∧
      (∀ k, referencesInput c1 k = true →
        referencesInput (cut11 σ (xor11 i j) p e).c k = true) ∧
      (∀ k, referencesInput (cut11 σ (xor11 i j) p e).c k = true →
        k = rep145 (sc11 σ i j p e) i ∨ referencesInput c1 k = true) ∧
      LiveGates145 c1 ∧ c1.length + 1 = σ.c.length ∧ 2 ≤ cp145 c1 ∧
      ((cut11 σ (xor11 i j) p e).S.filter (referencesInput c1)).length + 1 ≤ reads145 σ := by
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
  have hrσ : reads145 σ = (σ.S.filter (referencesInput σ.c)).length := rfl
  simp only [List.length_singleton] at hmerge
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

theorem accepting_of_drop11 {σ τ : State145} (hp : 12 ≤ pot11 σ) (hτ : Inst11 τ)
    (hdrop : phi11 σ - phi11 τ ≤ (vWeight37 σ : Int) + 1) : τ.Accepting := by
  apply Classical.byContradiction
  intro hn
  apply rule2_11 hp hτ hdrop
  refine ⟨zerosM145 τ.Fp.length, false, length_zerosM145 _, fun y _ => ?_⟩
  rw [dotB_zerosM145, Bool.false_xor]
  exact Bool.eq_false_iff.mpr (fun h => hn ⟨y, h⟩)

theorem cleanSub_fst11 (σ : State145) (l : (Nat → Bool) → Bool) (p : Nat) (e e' : Bool) (i : Nat) :
    (cleanSub145 (sect145 σ l p e) i).1 = (cleanSub145 (sect145 σ l p e') i).1 := by
  unfold cleanSub145
  by_cases h1 : i ∈ (sect145 σ l p e).S
  · have h1' : i ∈ (sect145 σ l p e').S := h1
    by_cases h2 : zeroCol145 (sect145 σ l p e).Fp (sect145 σ l p e).dir i = true
    · have h2' : zeroCol145 (sect145 σ l p e').Fp (sect145 σ l p e').dir i = true := h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1', ite_eq_left h2']
    · have h2' : ¬ zeroCol145 (sect145 σ l p e').Fp (sect145 σ l p e').dir i = true := h2
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1', ite_eq_right h2']
      rfl
  · have h1' : i ∉ (sect145 σ l p e').S := h1
    rw [ite_eq_right h1, ite_eq_right h1']

theorem reads_half11 (σ : State145) (l : (Nat → Bool) → Bool) (p : Nat) (e e' : Bool) (k : Nat)
    (h : referencesInput (cut11 σ l p e).c k = true) :
    referencesInput (cut11 σ l p e').c k = true := by
  obtain ⟨a, b, ha, hρ⟩ := referencesInput_sub145 (cleanSub145 (sect145 σ l p e)) σ.c k h
  have h1 := cleanSub_fst11 σ l p e e' a
  rw [hρ] at h1
  obtain ⟨c0, hc0⟩ : ∃ c0, cleanSub145 (sect145 σ l p e') a = (some k, c0) := by
    revert h1
    cases hx : cleanSub145 (sect145 σ l p e') a with
    | mk f s =>
      intro h1
      exact ⟨s, by rw [show f = some k from h1.symm]⟩
  exact referencesInput_sub_of145 _ σ.c a k c0 ha hc0

/-- **Case 5** of the manual: a gate `H = x_i ⊕ x_j` on two inputs with outdegree at least two
    does not occur in a minimum counterexample. -/
theorem Min11.case5 {σ : State145} (h : Min11 σ) {i j p g : Nat} (a : Bool)
    (hgl : g + 1 < σ.c.length) (hg : σ.c[g] = ⟨GateFn.xorLike a, Wire.inp i, Wire.inp j⟩)
    (hij : i ≠ j) (hp : p ∈ σ.Fp) (hpl : σ.dir p i ≠ σ.dir p j)
    (hports : 2 ≤ ports145 σ.c (Wire.gate g)) : False := by
  obtain ⟨e, hc6, hc6', hrep, hrepRe, k, k1, k2, hk1, hk2, hk12, hk1i, hk1j, hk2i, hk2j, hr1, hr2,
    hkS, hkR, hkR'⟩ := h.case5_pair a hgl hg hij hp hpl hports
  obtain ⟨c1, hwf1, hout1, hread1, hpers, hlive1, hlen1, hcp1, hrd⟩ :=
    h.case5_first_cut a hgl hg hij hp hpl hports e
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
