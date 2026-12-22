import KnuthConjecture.Network.TrianglePorts
import KnuthConjecture.Network.TriangleCost

set_option autoImplicit false

/-! # The blocking face of a critical independent problem

On three or four independent signs both restrictions of a primary
are noncritical. At most two gates can disappear. Blocking a direct
AND always costs a third gate, either from the second read or from
the private partner.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {i p : Nat}

theorem flip_target (hi : Inst11 σ) (hb : Balanced σ)
    (v : Bits) {z : Bits} (hf : ∀ i ∈ σ.Re, z i = true) :
    target σ v = target σ (xorDir v z) := by
  have h₀ : Oriented σ true false := by
    simp only [Oriented, ite_true,Bool.false_eq_true,ite_false]
    have hb0 : bias σ % 3 = 0 := hb.1
    omega
  have h₁ : Oriented σ false false := hb.1
  rw [Bool.eq_iff_iff,h₀.target hi,h₁.target hi]
  rw [List.map_congr_left (show ∀ j ∈ σ.Re, signZ (oriented σ true v j) =
    signZ (oriented σ false (xorDir v z) j) from fun j hj => by
      simp [oriented,signBit,xorDir,hf _ hj])]

theorem independent_solo (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length)
    (hm : i ∈ σ.Re) : ∃ z, Solo σ i z := by
  have ht (j) (hj : j ∈ σ.Re) :=
    independent_pivot (inst11_of_inst37 hi) hi.noAux hd (hi.normal.realSub j hj)
  have he (j) (hj : j ∈ σ.Re) := hi.normal.chart.coordinate i (ht i hm) j (ht j hj)
  refine ⟨_, hm, generator σ (ht i hm), ?_, fun j hj ne => ?_⟩
  · rw [he i hm, unitDir_self]
  rw [he j hj, unitDir_ne _ _ ne.symm]

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {i j q p : Nat} {b : Bool} {n m : Net} {a : Nat → Nat}
  {g : Box} {z : Bits}

theorem Fit.two_price (h : Fit σ n) (hi : Inst37 σ) (hp : 4 < phi11 σ) :
    3 ≤ n.price := by
  obtain ⟨m, ho, hb, le⟩ := h.best (nonconstant hi (by omega))
  have := (ho.toOpt.fit h.inst).two_inputs hi hp
  have := ho.run.inputs_le hb
  unfold Net.price at *
  omega

private theorem blocking_face (pr : Primary σ n q i p)
    (hd : σ.Re.length = σ.Fp.length) (hb : Balanced σ)
    (lo : 3 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 4) (b : Bool) :
    let τ := cut11 σ (input11 i) p b
    Inst37 τ ∧ 4 < phi11 τ ∧ ∀ m, Fit τ m → phi11 σ ≤ (m.price : Int) + 9 := by
  intro τ
  have hi := inst11_of_inst37 pr.inst
  have hp : phi11 σ = 4 * (σ.Fp.length : Int) := by
    rw [phi11, pr.inst.noAux, hd]
    omega
  have iso := isolated_of_free (independent_free pr.inst hd) pr.real
  obtain ⟨_,hz,he⟩ := primary_forms_at pr.inst iso pr.real pr.pivot pr.odd b
  have hv : phi11 τ = phi11 σ - 4 := he
  have hs : Inst11 τ := cut_inst11 hi (input11 i) pr.pivot b
  have dim : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ pr.pivot b
  have len : τ.Re.length = τ.Fp.length := by
    rw [phi11, hz] at hv
    omega
  have clean := inst37_of_inst11 hs (independent_accepts hs hz len (by omega)) hz
  refine ⟨clean, by omega, fun m hm => ?_⟩
  have := hm.two_price clean (by omega)
  by_cases small : m.price ≤ 6
  · by_cases two : τ.Fp.length = 2
    · omega
    have bias' : spec (cut11 σ (input11 i) p b) _ % 3 = 0 :=
      hm.three_bias clean (by omega) (by omega) small
    rw [primary_coefficient hi pr.real pr.pivot pr.odd] at bias'
    have h0 := hb.1
    cases b <;> cases hj : σ.sign i <;> simp [wt37, signZ, hj] at bias' <;> omega
  omega

/-- Every accepting assignment is accompanied by its complement.
    Thus the enabling input of an AND with a private primary cannot
    itself be a primary. -/
theorem critical_partner (hi : Inst37 σ) (hb : Balanced σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (ha : Reads σ n a) (hv : 4 < phi11 σ)
    (hy : n.Y = []) (hs : Solo σ (a q) z)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hg : g ∈ n.G) (hr : g.reads q)
    (hp : g.reads p) (hne : p ≠ q) (hc : g.conj = true) :
    p ∈ ids n.G ∧ (refs n.G n.o).count p ≤ 1 := by
  obtain ⟨b, pass, _, varies⟩ := Solo.forces hs hi ho ha hv hq hd hg hr hp hne hc
  have ref : p ∈ refs n.G n.o :=
    hp.elim (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2)
  rcases List.mem_append.mp (ho.run.chain.cover _ ref) with hu | hu
  · have hm : p ∈ n.X := by simpa [Net.U, hy] using hu
    have hc' := inst11_of_inst37 hi
    obtain ⟨x, hx, yes⟩ := (accepts_point hc').mp hi.accepting
    obtain ⟨w, hw, flip⟩ := balanced_flip hc' hb
    have he := (ha.delta hw hx _ hm).trans (flip _ (real_of_mem hi (ha p hm).1))
    have also := (flip_target hc' hb x flip).symm.trans yes
    rw [pass _ hx yes, pass _ (dom_translate hx hw) also, Bool.xor_self] at he
    contradiction
  exact ⟨hu, ho.factor_once hu pass varies⟩

/-- A direct primary AND in an ordinary circuit always saves four
    units of price on its blocking face. -/
theorem critical_block (pr : Primary σ n q (a q) p)
    (ha : Reads σ n a) (hb : Balanced σ) (hv : 4 < phi11 σ)
    (hy : n.Y = []) (hz : Solo σ (a q) z)
    (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads q)
    (ht : ¬Fixed (cut11 σ (input11 (a q)) p b).Dom (target (cut11 σ (input11 (a q)) p b)))
    (hf : Fixed (cut11 σ (input11 (a q)) p b).Dom (n.port g.dst)) :
    ∃ m, Fit (cut11 σ (input11 (a q)) p b) m ∧ m.price + 4 ≤ n.price := by
  let τ := cut11 σ (input11 (a q)) p b
  have hi := inst11_of_inst37 pr.inst
  have sub : Sub σ τ := X11.netCutSub hi (coordinateEvaluation_boolLinear _) pr.pivot pr.odd b
  have fit := (pr.opt.fit hi).sub sub
  have var := nonconstant pr.inst (by omega)
  by_cases hd : n.d q = 1
  · obtain ⟨i, hp, ne⟩ := hr.other (pr.opt.different var _ hg)
    obtain ⟨mem, one⟩ := critical_partner pr.inst hb pr.opt ha hv hy hz pr.input hd hg hr hp ne hc
    exact fit.remove_partner pr.basic.live ht hg hf pr.input hd hr hp mem one
  have pos : 0 < n.d q := List.count_pos_iff.mpr (pr.basic.used _ pr.input)
  have fix : Fixed τ.Dom (n.port q) :=
    (pr.same.restrict sub.dom).fixed ⟨b, fun x hx =>
      ((cut_dom11 hi (coordinateEvaluation_boolLinear _) pr.pivot pr.odd b x).mp hx).2⟩
  obtain ⟨m, f, hm, _, hl⟩ := fit.run.fix_input pr.basic ht pr.input fix
  apply Classical.byContradiction
  intro hn
  have low (t) (hv : Fit τ t) : n.price < t.price + 4 :=
    Nat.lt_of_not_ge (fun e => hn ⟨_,hv,e⟩)
  have := low _ (fit.rebuilt hm)
  have opt := (fit.rebuilt hm).opt_of_low ht (fun t hv => by have := low _ hv; omega)
  exact hm.gates_vary fit.run (pr.opt.different var) opt ht
    (fun j hj => pr.opt.only_primary hi pr.basic var pr.input pr.same pr.pivot pr.odd
      (pr.opt.run.lin.ports j hj)) (by omega) _ (mem_ids.mpr ⟨_,hg,rfl⟩) hf

theorem cube_no_and (hi : Inst37 σ) (ha : Reads σ n a)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (basic : Basic n)
    (hd : σ.Re.length = σ.Fp.length) (hb : Balanced σ) (hy : n.Y = [])
    (lo : 3 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 4) (fee : (n.price : Int) + 6 ≤ phi11 σ)
    (hq : q ∈ n.X) : ¬AndInput n q := by
  rintro ⟨g, hg, hc, hr⟩
  obtain ⟨p, pr⟩ := ha.primary hi ho basic hq
  obtain ⟨b, hf⟩ := pr.blocking_side hg hc hr
  obtain ⟨clean, hp, low⟩ := blocking_face pr hd hb lo up b
  obtain ⟨_, hz⟩ := independent_solo hi hd pr.real
  obtain ⟨m, fit, le⟩ := critical_block pr ha hb (by omega) hy hz hg hc hr
    (nonconstant clean (by omega)) hf
  have := low m fit
  omega

end KnuthNet
