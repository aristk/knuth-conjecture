import KnuthConjecture.Network.FrontPair

set_option autoImplicit false

/-! # Private pairs entering an XOR or a common equation -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {s t : Nat}

/-- A real coordinate that can be changed alone must be read. -/
theorem Fit.dependent (h : Fit σ n) (hp : 4 < phi11 σ) (hi : s ∈ σ.Re)
    (hu : ∀ j ∈ n.X, ¬Same σ.Dom (n.port j) (coord s))
    (z : Bits) (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z) (hs : z s = true)
    (hf : ∀ j ∈ σ.S, j ≠ s → z j = false) : False := by
  obtain ⟨x, hx, hy, he⟩ := free_sensitive h.inst hp hi hz hs
    (fun j hj => hf j (h.inst.pre.realSub _ hj))
  apply he
  apply h.run.agree hx hy
  intro j hj
  rcases atom_iff.mp (h.atoms j hj) with hc | ⟨k, hk, ha⟩
  · exact hc.eq hx hy
  exact ha.agree hx hy (by simp [coord, xorDir, hf k hk (fun e => hu j hj (e ▸ ha))])

def Net.freeze (n : Net) (s t : Nat) : Net :=
  {n with v := fun x k => if k = s ∨ k = t then false else n.v x k}

theorem Net.freeze_eq (n : Net) {k : Nat} (hs : k ≠ s) (ht : k ≠ t) :
    (n.freeze s t).port k = n.port k := by
  funext x; simp [Net.freeze, Net.port, wire, hs, ht]

/-- On either parity section the two primary values may be replaced
    by constants. At least one of the resulting computations is too cheap. -/
theorem Opt.no_private_sum (opt : Opt σ.Dom (target σ) (Input σ) n)
    (basic : Basic n) (inst : Inst37 σ) (reads : Reads σ n a) (below : Below Lower σ)
    (hp : 20 ≤ phi11 σ) (hv : (n.price : Int) + 6 ≤ phi11 σ) (hs : s ∈ n.X) (ht : t ∈ n.X)
    (hne : s ≠ t)
    (hr : ∀ τ, Sub σ τ → Same τ.Dom (n.port s) (n.port t) →
      Runs τ.Dom (target τ) (n.freeze s t)) : False := by
  have fit₀ := opt.fit (inst11_of_inst37 inst)
  let i := a s
  let j := a t
  have hi := real_of_mem inst (reads s hs).1
  have hj := real_of_mem inst (reads t ht).1
  have ne : i ≠ j := by
    intro e
    have ha := (reads s hs).2
    change a s = a t at e
    rw [e] at ha
    exact hne (opt.distinct (KnuthNet.nonconstant inst (by omega)) s hs t ht
      (ha.trans (reads t ht).2.symm))
  have hc := fit₀.inst
  obtain ⟨p, hm, hd⟩ := hc.distinct i (reads s hs).1 j (reads t ht).1 ne
  let l := xor11 i j
  have hl : BoolLinearForm l := boolLinear_pair114 i j
  have ho : l (σ.dir p) = true := bne_iff_ne.mpr hd
  let C := cut11 σ l p
  let m := n.freeze s t
  have sub (b) : Sub σ (C b) := X11.netCutSub hc hl hm ho b
  have fs (D : Domain) : Fixed D (m.port s) := ⟨false, fun x _ => by simp [m, Net.port, Net.freeze, wire]⟩
  have ft (D : Domain) : Fixed D (m.port t) := ⟨false, fun x _ => by simp [m, Net.port, Net.freeze, wire]⟩
  have fit (b) : Fit (C b) m := by
    have eq : Same (C b).Dom (coord i) (coord j) :=
      ⟨b, fun x hx => ((cut_dom11 hc hl hm ho b x).mp hx).2⟩
    refine ⟨(sub b).inst, hr _ (sub b) (((reads s hs).2.restrict (sub b).dom).trans
      (eq.trans ((reads t ht).2.restrict (sub b).dom).symm)), ?_⟩
    intro k hk
    change Atom _ ((n.freeze s t).port k)
    by_cases hks : k = s
    · subst k; exact atom_iff.mpr (.inl (fs _))
    by_cases hkt : k = t
    · subst k; exact atom_iff.mpr (.inl (ft _))
    rw [n.freeze_eq hks hkt]
    exact (fit₀.sub (sub b)).atoms k hk
  have too_cheap {τ} (hu : Fit τ m) (hdim : τ.Fp.length < σ.Fp.length)
      (hq : phi11 σ - phi11 τ < 4) : False := by
    obtain ⟨u, hh, he⟩ := hu.two_fixed ⟨basic.normal, basic.used, basic.live⟩
      (by omega) hs ht hne (fs _) (ft _)
    change u.price + 4 ≤ n.price at he
    have := below.large hh (by omega) hdim
    omega
  have cost (b) : 4 ≤ cost11 σ l p b :=
    Int.le_of_not_gt (too_cheap (fit b) (Nat.le_of_eq (cut_dim11 _ hm b)))
  obtain ⟨b, hk, hnr, _, hclass⟩ := cancelling_phase inst hm hi hj ne
    (pair_survives inst hi hj hd) (xor11_colEq hd false)
  let k := rep145 (sect145 σ l p false) i
  have unread (d : Bool) (q) (hq : q ∈ m.X) : ¬Same (C d).Dom (m.port q) (coord k) := by
    intro he
    have hvary := coord_varies (sub d).inst (s := k) hk
    by_cases hqs : q = s
    · subst q; exact hvary (he.symm.fixed (fs _))
    by_cases hqt : q = t
    · subst q; exact hvary (he.symm.fixed (ft _))
    rw [show m.port q = n.port q from n.freeze_eq hqs hqt] at he
    have eq := coord_equal (sub d).inst (he.symm.trans ((reads q hq).2.restrict (sub d).dom))
    have inj (u) (hu : u ∈ n.X) (e : a q = a u) : q = u := by
      have hh := (reads q hq).2
      rw [e] at hh
      exact opt.distinct (KnuthNet.nonconstant inst (by omega)) _ hq _ hu (hh.trans (reads u hu).2.symm)
    exact (hclass (a q) ((mem_cls145 _ _ _).mpr ⟨(reads q hq).1, eq⟩)).elim
      (fun e => hqs (inj s hs e)) (fun e => hqt (inj t ht e))
  have hsum := cost_pair11 hc l hm b
  dsimp only at hsum
  have h0 : 4 ≤ phi11 σ - phi11 (C b) := cost b
  have h1 : 4 ≤ phi11 σ - phi11 (C (!b)) := cost (!b)
  change phi11 σ - phi11 (C b) + (phi11 σ - phi11 (C (!b))) = _ at hsum
  obtain ⟨ρ, hh, hd', _, _, _, _, hphi⟩ := (fit b).refund hk hnr (unread b)
    ((fit (!b)).dependent (by omega) (opposite_real inst hm hk hnr) (unread (!b)))
  have : (C b).Fp.length + 1 = σ.Fp.length := cut_dim11 _ hm _
  exact too_cheap hh (by omega) (by omega)

theorem Violation.no_private_sum (h : Violation σ n a) (hs : s ∈ n.X) (ht : t ∈ n.X)
    (hne : s ≠ t)
    (hr : ∀ τ, Sub σ τ → Same τ.Dom (n.port s) (n.port t) →
      Runs τ.Dom (target τ) (n.freeze s t)) : False :=
  h.opt.no_private_sum h.basic h.inst h.reads h.below h.large (by have := h.bad; omega) hs ht hne hr

#print axioms Violation.no_private_sum

theorem Runs.freeze {D : Domain} {u : Sig} (run : Runs D u n) {r : Row} (hr : r ∈ n.R)
    (hs : s ∈ privateInputs n.X n.R n.P r) (ht : t ∈ privateInputs n.X n.R n.P r)
    (hn : s ≠ t) (he : Same D (n.port s) (n.port t)) : Runs D u (n.freeze s t) := by
  obtain ⟨hsr, hsx, hds⟩ := privateInputs.mem.mp hs
  obtain ⟨htr, htx, hdt⟩ := privateInputs.mem.mp ht
  let L := n.R.erase r
  let c := (r.erase s).erase t
  have pe : n.R.Perm (r :: L) := List.perm_cons_erase hr
  have pa : r.Perm (s :: t :: c) := (List.perm_cons_erase hsr).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hn)).mpr htr)).cons s)
  have pf : n.L.Perm (s :: t :: ((c ++ L.flatten) ++ n.P)) :=
    (pe.flatten.trans (pa.append_right _)).append_right _
  change n.L.count s = 1 at hds
  change n.L.count t = 1 at hdt
  rw [pf.count_eq, List.count_cons, List.count_cons] at hds hdt
  simp only [beq_self_eq_true, ite_true] at hds hdt
  have ns : s ∉ (c ++ L.flatten) ++ n.P := List.count_eq_zero.mp (by omega)
  have nt : t ∉ (c ++ L.flatten) ++ n.P := List.count_eq_zero.mp (by omega)
  let m := n.freeze s t
  have keep (k) (hk : k ∈ (c ++ L.flatten) ++ n.P) : m.port k = n.port k :=
    n.freeze_eq (fun e => ns (e ▸ hk)) (fun e => nt (e ▸ hk))
  have ref (k) (hk : k ∈ refs n.G n.o) : m.port k = n.port k :=
    n.freeze_eq (fun e => ns (List.mem_append_right _ (mem_ports.mpr
      ⟨e ▸ hk, List.mem_append_left _ hsx⟩))) (fun e => nt (List.mem_append_right _ (mem_ports.mpr
      ⟨e ▸ hk, List.mem_append_left _ htx⟩)))
  refine ⟨run.lin, ?_, run.wide, run.chain, ?_, ?_⟩
  · apply Holds.of_diff
    intro x hx y hy u hu
    have hu' := run.holds.diff hx hy hu
    have eq (k) (hk : k ∈ c ++ L.flatten) :
        xorDir (m.v x) (m.v y) k = xorDir (n.v x) (n.v y) k := by
      change xor (m.port k x) (m.port k y) = xor (n.port k x) (n.port k y)
      rw [keep k (List.mem_append_left _ hk)]
    rcases List.mem_cons.mp (pe.mem_iff.mp hu) with rfl | hu
    · rw [par_perm pa] at hu' ⊢
      have hd : xor (n.v x s) (n.v y s) = xor (n.v x t) (n.v y t) := he.diff hx hy
      have ec := par_congr (r := c) (fun i hi => eq i (List.mem_append_left _ hi))
      change xor (xor (n.v x s) (n.v y s)) (xor (xor (n.v x t) (n.v y t))
        (parityOver c (xorDir (n.v x) (n.v y)))) = false at hu'
      rw [hd, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at hu'
      change parityOver (s :: t :: c) (xorDir (m.v x) (m.v y)) = false
      rw [show parityOver (s :: t :: c) (xorDir (m.v x) (m.v y)) =
        parityOver c (xorDir (m.v x) (m.v y)) by simp [m, Net.freeze, parityOver, xorDir], ec]
      exact hu'
    rw [par_congr (r := u) (fun i hi => eq i (List.mem_append_right _
      (List.mem_flatten.mpr ⟨u, hu, hi⟩)))]
    exact hu'
  · intro g hg
    obtain ⟨ha, hb⟩ := box_refs hg n.o
    have ne (k) (hk : k ∈ n.X) : g.dst ≠ k :=
      fun e => run.chain.sep (List.mem_append_left n.Y hk) (mem_ids.mpr ⟨g, hg, e⟩)
    change Op D _ (m.port g.a) (m.port g.b) (m.port g.dst)
    rw [ref _ ha, ref _ hb, show m.port g.dst = n.port g.dst from n.freeze_eq (ne _ hsx) (ne _ htx)]
    exact run.sound g hg
  · change Same _ _ (m.port n.o)
    rw [ref _ (answer_ref _ _)]
    exact run.result

theorem Opt.no_private_row (h : Opt σ.Dom (target σ) (Input σ) n)
    (basic : Basic n) (inst : Inst37 σ) (reads : Reads σ n a) (below : Below Lower σ)
    (hbig : 20 ≤ phi11 σ) (hv : (n.price : Int) + 6 ≤ phi11 σ) {r : Row} (hr : r ∈ n.R)
    (hs : s ∈ privateInputs n.X n.R n.P r) (ht : t ∈ privateInputs n.X n.R n.P r) :
    s = t := by
  apply Classical.byContradiction
  intro hn
  apply h.no_private_sum basic inst reads below hbig hv (privateInputs.mem.mp hs).2.1
    (privateInputs.mem.mp ht).2.1 hn
  intro τ sub he
  exact ((h.fit (inst11_of_inst37 inst)).sub sub).run.freeze hr hs ht hn he

theorem Violation.no_private_row (h : Violation σ n a) {r : Row} (hr : r ∈ n.R)
    (hs : s ∈ privateInputs n.X n.R n.P r) (ht : t ∈ privateInputs n.X n.R n.P r) :
    s = t :=
  h.opt.no_private_row h.basic h.inst h.reads h.below h.large (by have := h.bad; omega) hr hs ht

#print axioms Violation.no_private_row

theorem Opt.front_repeat (opt : Opt σ.Dom (target σ) (Input σ) n)
    (basic : Basic n) (inst : Inst37 σ) (reads : Reads σ n a) (below : Below Lower σ)
    (hp : 20 ≤ phi11 σ) (hv : (n.price : Int) + 6 ≤ phi11 σ) {g : Box} {G : Program}
    (hg : n.G = g :: G) (hc : g.conj = false)
    (ha : g.a ∈ n.X) (hb : g.b ∈ n.X) :
    2 ≤ n.d g.a ∨ 2 ≤ n.d g.b := by
  apply Classical.byContradiction
  intro hn
  have ne := opt.different (KnuthNet.nonconstant inst (by omega)) g (by rw [hg]; exact List.mem_cons_self)
  have priv (i) (hi : i ∈ n.X) (he : i = g.a ∨ i = g.b) :
      i ∉ n.R.flatten ∧ i ∉ refs G n.o := by
    have hd : n.d i < 2 := by rcases he with rfl | rfl <;> omega
    rw [n.degree (List.mem_append_left _ hi), hg, refs, List.count_cons, List.count_cons] at hd
    rcases he with rfl | rfl <;> simp only [beq_self_eq_true, ite_true] at hd <;>
      exact ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
  obtain ⟨ar, atail⟩ := priv _ ha (.inl rfl)
  obtain ⟨br, btail⟩ := priv _ hb (.inr rfl)
  let m := n.freeze g.a g.b
  have keep (i) (hi : i ∈ refs G n.o) : m.port i = n.port i :=
    n.freeze_eq (fun e => atail (e ▸ hi)) (fun e => btail (e ▸ hi))
  apply opt.no_private_sum basic inst reads below hp hv ha hb ne
  intro τ sub he
  have run := ((opt.fit (inst11_of_inst37 inst)).sub sub).run
  refine ⟨run.lin, ?_, run.wide, run.chain, ?_, ?_⟩
  · apply run.holds.congr
    intro i hi
    rw [show wire m.v i = n.port i from n.freeze_eq (fun e => ar (e ▸ hi)) (fun e => br (e ▸ hi))]
    exact Same.refl _ _
  · intro k hk
    have nd (i) (hi : i ∈ n.X) : k.dst ≠ i :=
      fun e => run.chain.sep (List.mem_append_left n.Y hi) (mem_ids.mpr ⟨k, hk, e⟩)
    have op := run.sound k hk
    change Op τ.Dom _ (m.port k.a) (m.port k.b) (m.port k.dst)
    rw [show m.port k.dst = n.port k.dst from n.freeze_eq (nd _ ha) (nd _ hb)]
    change k ∈ n.G at hk
    rw [hg] at hk
    rcases List.mem_cons.mp hk with ek | hk
    · subst k
      unfold Box.ok at op
      rw [hc] at op ⊢
      have fixed : Fixed τ.Dom (n.port g.dst) := Same.fixed op he
      exact fixed.same ⟨false, fun x _ => by simp [m, Net.port, Net.freeze, wire]⟩
    obtain ⟨u, w⟩ := box_refs hk n.o
    rw [keep _ u, keep _ w]
    exact op
  · change Same _ _ (m.port n.o)
    rw [keep _ (answer_ref _ _)]
    exact run.result

theorem Violation.front_repeat (h : Violation σ n a) {g : Box} {G : Program}
    (hg : n.G = g :: G) (ha : g.a ∈ n.X) (hb : g.b ∈ n.X) :
    2 ≤ n.d g.a ∨ 2 ≤ n.d g.b := by
  have hc : g.conj = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hu := (List.nodup_append.mp h.opt.run.lin.names).2.2
    exact (h.front_aux hg he).elim (fun e => hu _ ha _ e rfl) (fun e => hu _ hb _ e rfl)
  exact h.opt.front_repeat h.basic h.inst h.reads h.below h.large (by have := h.bad; omega)
    hg hc ha hb

/-- With small excess the linear system unfolds into an ordinary
    program. By the first-gate obstruction it needs a repeated primary. -/
theorem Violation.repeat_or_excess (h : Violation σ n a) :
    (∃ i ∈ n.X, 2 ≤ n.d i) ∨ 4 ≤ excess n.L n.Y 2 := by
  by_cases he : 4 ≤ excess n.L n.Y 2
  · exact .inr he
  left
  have hp := h.large
  obtain ⟨m, hm, hx, hy, hr, hc, hv, hd⟩ := h.opt.run.expose h.basic.normal
    (h.opt.no_pair (nonconstant h.inst (by omega)) h.basic.normal) (by omega)
  have ho : Opt σ.Dom (target σ) (Input σ) m := by
    refine ⟨hm, ⟨?_⟩, fun t ht hs => Nat.le_trans (Nat.le_of_eq hc) (h.opt.low t ht hs)⟩
    intro i hi
    rw [hx] at hi
    change ∃ t, Input σ t ∧ Same σ.Dom (m.port i) t
    rw [hv i hi]
    exact h.opt.src.input i hi
  have basic : Basic m := ⟨⟨by simp [hr], hm.wide, ho.paid, by simp [hy]⟩, ho.used, ho.live⟩
  obtain ⟨b, hb⟩ := ho.src.reads
  have bad : Violation σ m b := ⟨h.inst, ho, basic, hb, hp, hc.symm ▸ h.bad, h.below⟩
  obtain ⟨g, G, hg⟩ : ∃ g G, m.G = g :: G := List.exists_cons_of_ne_nil
    (bad.fit.program_ne_nil h.inst (by omega))
  have ch := hm.chain
  rw [hg, Net.U, hy, List.append_nil] at ch
  have lift (i) (hi : i ∈ m.X) (hu : 2 ≤ m.d i) : ∃ i ∈ n.X, 2 ≤ n.d i :=
    ⟨i, hx ▸ hi, (hd i (hx ▸ hi)) ▸ hu⟩
  exact (bad.front_repeat hg ch.1 ch.2.1).elim (lift _ ch.1) (lift _ ch.2.1)

theorem Violation.index (h : Violation σ n a) : σ.Re.length + 4 ≤ 2 * σ.Fp.length := by
  have hp := h.bad
  have := h.span.length
  have := h.opt.run.surplus h.basic
  have := h.opt.run.beta h.basic
  unfold phi11 at hp
  rcases h.repeat_or_excess with ⟨i, hi, he⟩ | he
  · have := h.opt.run.input_bound h.basic hi
    omega
  unfold Net.price at hp
  omega

#print axioms Violation.front_repeat
#print axioms Violation.repeat_or_excess
#print axioms Violation.index

end KnuthNet
