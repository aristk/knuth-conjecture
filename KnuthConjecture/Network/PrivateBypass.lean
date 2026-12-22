import KnuthConjecture.Network.PrivateRemainder

set_option autoImplicit false

/-! # Excluding the labelling in the private case -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {x : Bits} {p : Nat} {t : Sig}

theorem positive_section (hi : Inst37 σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (hp : p ∈ σ.Fp) (l : Sig) (b : Bool) : 0 < phi11 (cut11 σ l p b) := by
  have he := inst11_of_inst37 hi
  have count := (section_counts_distinct145 he.pre he.distinct (ell := l) hp b).1
  have fee := cost_exact11 he l hp b
  simp only [cost11] at fee
  have pos : 6 + σ.Re.length < phi11 σ := by rw [phi11,hi.noAux];omega
  omega

theorem no_full_plane (hi : Inst37 σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (aff : Affine σ.Dom t) (all : ∀ x, σ.Dom x → t x = true → target σ x = true)
    (hx : σ.Dom x) : t x = false := by
  apply Bool.eq_false_iff.mpr
  intro tx
  have no := nonconstant hi (by rw [phi11,hi.noAux];omega)
  obtain ⟨y,hy,ty⟩ : ∃ y, σ.Dom y ∧ t y = false := by
    apply Classical.byContradiction
    intro hn
    exact no ⟨true,fun y hy => all _ hy (by cases e : t y;exact (hn ⟨_,hy,e⟩).elim;rfl)⟩
  obtain ⟨l,hl,e⟩ := aff
  obtain ⟨p,hp,ho⟩ := (show Shift σ (xorDir x y) from difference_direction hx hy).pivot hl
    (by rw [hl.map_xor,← e.diff hx hy,tx,ty];rfl)
  let τ := cut11 σ l p (l x)
  have he := inst11_of_inst37 hi
  have ht := cut_inst11 he l hp (l x)
  have ok (u) (hu : τ.Dom u) : target τ u = true := by
    obtain ⟨hs,eq⟩ := (cut_dom11 he hl hp ho _ _).mp hu
    have same := all u hs ((e.agree hs hx eq).trans tx)
    rw [target_iff he] at same
    rw [target_iff ht]
    exact (score_cut he hp hu).trans same
  exact varies ht ((accepts_point ht).mpr ⟨_,base _,ok _ (base τ)⟩)
    (positive_section hi hk hp _ _) ⟨true,ok⟩

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n k : Net} {x y z : Bits} {q i j p : Nat} {b : Bool}
    {f : Wiring} {g A : Box} {δ θ : Bool}

/-! ## The partner of a private pair is a linear wire -/

structure PrivateReader (σ τ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (p : Nat) (b : Bool) (k : Net) (f : Wiring) (y : Bits) (A : Box) (j : Nat)
    (θ δ : Bool) : Prop extends ActiveReader σ τ n a q i g p b k f y A j where
  one : n.d q = 1
  inlet_j : j ∈ n.U
  phases : ∀ x, σ.Dom x → n.v x A.dst =
    xor δ ((!(xor b (x (a q)) && xor (partnerBit σ (a q) (a i) b) (x (a i)))) && xor θ (n.v x j))

namespace ActiveReader
variable (h : ActiveReader σ τ n a q i g p b k f y A j)
include h

theorem private_reader (peak : Peak σ n a) (one : n.d q = 1) :
    ∃ θ δ, PrivateReader σ τ n a q i g p b k f y A j θ δ := by
  obtain ⟨ε,θ,δ,_,pg,pa⟩ := h.normal
  refine ⟨θ,δ,h,one,?_,fun x hx => by rw [pa _ hx,h.literal pg hx]⟩
  have ha := (List.mem_erase_of_ne h.neq).mpr h.reader
  have hc := h.fit.run.chain.cut_gate h.gate
  obtain ⟨C,H,eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ha)
  rw [eq] at hc
  by_cases ca : C = A
  · subst C
    exact (List.mem_cons.mp (h.aj.mem hc.1 hc.2.1)).resolve_left h.diff.symm
  have hc' : C ∈ n.G.erase g := eq.symm ▸ List.mem_cons_self
  have hm := List.mem_of_mem_erase hc'
  have cg : C ≠ g := by rintro rfl;exact h.fit.run.chain.gates_nd.not_mem_erase hc'
  have mem (e) (ce : C.reads e) : e ∈ n.U :=
    (List.mem_cons.mp (ce.mem hc.1 hc.2.1)).resolve_left
      (fun he => ca (h.sole.only C hm (he ▸ ce)))
  have cc := peak.pack C hm (mem _ (.inl rfl)) (mem _ (.inr rfl))
  have fg : FirstAnd n C := ⟨hm,cc,mem _ (.inl rfl),mem _ (.inr rfl)⟩
  have ne : C.a ≠ q := fun e => cg (h.and_unique h.prim.input h.gate h.conj h.arg hm cc (.inl e.symm))
  exact (Bool.false_ne_true (((h.rest hm cg ca).input_zero cc (.inl rfl)).symm.trans
    (h.flip _ (peak.first_input h.unbalanced fg (.inl rfl)) ne))).elim

end ActiveReader

namespace PrivateReader
variable (h : PrivateReader σ τ n a q i g p b k f y A j θ δ)
include h

theorem private_q : q ∉ n.R.flatten ∧ Sole n.G n.o q g :=
  Net.private_reader h.prim.input h.one h.gate h.arg

theorem private_i : i ∉ n.R.flatten ∧ Sole n.G n.o i g :=
  Net.private_reader h.other (h.degree_eq.symm.trans h.one) h.gate h.partner

theorem away : j ≠ q ∧ j ≠ i :=
  ⟨fun e => h.neq (h.private_q.2.only _ h.reader (e ▸ h.aj)),
   fun e => h.neq (h.private_i.2.only _ h.reader (e ▸ h.aj))⟩

theorem unchanged (hx : σ.Dom x) (hz : σ.Dom z)
    (eq : ∀ e ∈ τ.Re.erase (a i), z e = x e) : n.v x j = n.v z j := by
  apply h.fit.run.enclosed (fun e => e = q ∨ e = i) _ hx hz _ _ h.inlet_j (not_or.mpr h.away)
  · intro r hr l hl he
    have mem := List.mem_flatten.mpr ⟨_,hr,hl⟩
    exact (he.elim (fun e => h.private_q.1 (e ▸ mem)) (fun e => h.private_i.1 (e ▸ mem))).elim
  intro l hl off
  have ne := not_or.mp off
  exact (h.reads _ hl).2.agree hx hz (eq _ (h.external hl ne.1 ne.2)).symm

theorem silent (hx : σ.Dom x) (hz : σ.Dom z) (eq : ∀ e ∈ τ.Re.erase (a i), z e = x e)
    (off : xor θ (n.v x j) = false) : target σ x = target σ z := by
  let P (e : Nat) := e = q ∨ e = i ∨ e = g.dst
  apply h.fit.run.observe P _ hx hz _ _ (not_or.mpr ⟨h.private_q.2.out.symm,
    not_or.mpr ⟨h.private_i.2.out.symm,h.sole.out.symm⟩⟩)
  · intro r hr l hl he
    have mem := List.mem_flatten.mpr ⟨_,hr,hl⟩
    rcases he with rfl|rfl|he
    · exact (h.private_q.1 mem).elim
    · exact (h.private_i.1 mem).elim
    exact (h.fit.run.chain.sep (h.fit.run.lin.rows _ mem) (mem_ids.mpr ⟨_,h.gate,he.symm⟩)).elim
  · intro l hl no
    have ne := not_or.mp no
    exact (h.reads _ hl).2.agree hx hz (eq _ (h.external hl ne.1 (not_or.mp ne.2).1)).symm
  intro C hc out l cl he
  rcases he with rfl|rfl|he
  · exact (out (.inr (.inr (congrArg Box.dst (h.private_q.2.only _ hc cl))))).elim
  · exact (out (.inr (.inr (congrArg Box.dst (h.private_i.2.only _ hc cl))))).elim
  rw [h.sole.only _ hc (he ▸ cl),h.phases _ hx,h.phases _ hz,← h.unchanged hx hz eq,off]
  simp

end PrivateReader

/-! ## An odd linear partner must test equality of the two signs -/

namespace PrivateReader
variable (h : PrivateReader σ τ n a q i g p b k f y A j θ δ)
include h

theorem inactive (hx : τ.Dom x) (hi : x (a i) = partnerBit σ (a q) (a i) b)
    (off : xor θ (n.v x j) = false) :
    ((τ.Re.erase (a i)).map (term σ x)).sum % 3 = term σ x (a i) % 3 := by
  obtain ⟨z,hz,zq,zi,eq⟩ := h.turn (h.face.sub.dom _ hx)
  have xq : x (a q) = b := ((h.face.dom _).mp hx).2
  rw [xq] at zq
  rw [hi] at zi
  have sm : (τ.Re.erase (a i)).map (term σ z) = (τ.Re.erase (a i)).map (term σ x) :=
    List.map_congr_left (fun _ hm => by simp [term,signBit,xorDir,eq _ hm])
  have he := Bool.eq_iff_iff.mp (h.silent (h.face.sub.dom _ hx) hz eq off)
  obtain ⟨l,r⟩ := h.blocked_terms hx hi
  rw [h.activated zq zi,sm,target_iff h.fit.inst,h.terms,l,r] at he
  rw [r]
  have hc := h.sign_q.bias_eq
  cases e : xor (σ.sign (a q)) b <;> rw [e] at hc he <;> simp only [signZ] at hc he ⊢ <;> omega

theorem confused (hx : τ.Dom x)
    (eq : xor θ (n.v x j) = xor (partnerBit σ (a q) (a i) b) (x (a i))) :
    ((τ.Re.erase (a i)).map (term σ x)).sum % 3 = term σ x (a i) % 3 := by
  by_cases hi : x (a i) = partnerBit σ (a q) (a i) b
  · exact h.inactive hx hi (by rw [eq,hi,Bool.xor_self])
  obtain ⟨z,hz,_,flip⟩ := h.complement_on hx
  have xq : x (a q) = b := ((h.face.dom _).mp hx).2
  have zq : z (a q) = b := ((h.face.dom _).mp hz).2
  have flip' (l) (hl : l ∈ τ.Re) : x l ≠ z l := by simp [flip _ hl]
  have vi := h.inlet (h.face.sub.dom _ hx) (h.face.sub.dom _ hz) (xq.trans zq.symm)
    (fun _ hm ne => flip' _ ((h.cut.real _).mpr ⟨hm,ne⟩)) j h.inlet_j
  have zi : z (a i) = partnerBit σ (a q) (a i) b := by
    rw [flip _ h.in_section,Bool.eq_not_of_ne hi];simp
  have off : xor θ (n.v z j) = false := by
    rw [h.odd] at vi
    rw [Bool.eq_not_of_ne hi] at eq
    exact (by decide : ∀ a b t d : Bool, xor a b = true → xor t a = xor d (!d) →
      xor t b = false) _ _ _ _ vi eq
  have hz' := h.inactive hz zi off
  have neg : term σ z (a i) = -term σ x (a i) := by
    unfold term signBit xorDir
    rw [flip _ h.in_section]
    cases σ.sign (a i) <;> cases x (a i) <;> decide
  rw [opposite_sum (y := z) (fun _ hm => flip' _ (List.mem_of_mem_erase hm))]
  omega

theorem literal_on (hx : τ.Dom x) :
    xor θ (n.v x j) = !(xor (partnerBit σ (a q) (a i) b) (x (a i))) := by
  let d := partnerBit σ (a q) (a i) b
  let w : Bits := fun u => if u = a i then !(σ.sign u) else σ.sign u
  let test : Sig := fun x => !(xor (xor θ (n.v x j)) (xor d (x (a i))))
  obtain ⟨ρ,pr⟩ := (Coordinates.real h.cut.clean).present (inst11_of_inst37 h.cut.clean) w 0
  have size := h.perm.length_eq
  simp only [List.length_cons] at size
  have len := h.cut.rank
  have hk : ρ.Re.length + 3 ≤ 2 * ρ.Fp.length := by
    rw [pr.real,pr.rank]
    have := h.index
    omega
  have hi : Inst37 ρ := by
    apply pr.clean
    rw [pr.phi]
    have := h.cut.price
    have := h.big
    rw [phi11,h.cut.clean.noAux] at *
    omega
  have all (v) (hv : ρ.Dom v) (hit : test v = true) : target ρ v = true := by
    have hz := (pr.points _).mp hv
    have off := h.confused hz (by apply bxor_false145;exact (by decide : ∀ b : Bool, (!b) = true → b = false) _ hit)
    have sm : (τ.Re.erase (a i)).map (fun i => signZ (xor (w i) (v i))) =
        (τ.Re.erase (a i)).map (term σ v) := by
      exact List.map_congr_left (fun _ hm => by simp [w,(h.outside hm).2.2,term,signBit,xorDir])
    have neg : signZ (xor (w (a i)) (v (a i))) = -term σ v (a i) := by
      simp only [w,ite_true,term,signBit,xorDir]
      cases σ.sign (a i) <;> cases v (a i) <;> decide
    rw [pr.test,sum_map_perm_int145 _ (List.perm_cons_erase h.in_section),List.map_cons,
      List.sum_cons,sm,neg]
    omega
  have aff : Affine ρ.Dom test := by
    obtain ⟨l,hl,e⟩ := (h.opt.affine _ h.inlet_j).xor
      (show Affine σ.Dom (coord (a i)) from ⟨_,coordinateEvaluation_boolLinear _,Same.refl _ _⟩)
    refine ⟨l,hl,Same.trans (Same.of_phase (b := !(xor θ d)) ?_)
      (e.restrict (fun _ hv => h.face.sub.dom _ ((pr.points _).mp hv)))⟩
    intro v hv
    exact (by decide : ∀ t d j i : Bool, (!(xor (xor t j) (xor d i))) =
      xor (!(xor t d)) (xor j i)) _ _ _ _
  have := no_full_plane hi hk aff all ((pr.points _).mpr hx)
  unfold test at this
  exact Bool.eq_not_of_ne (by intro eq;rw [eq,Bool.xor_self] at this;contradiction)

/-! ## Bypassing the private AND and finishing the labelled case -/

theorem shortcut (hx : σ.Dom x) :
    n.v x A.dst = xor δ (xor (!b) (x (a q)) && xor θ (n.v x j)) := by
  rw [h.phases x hx]
  cases e : xor b (x (a q))
  · simp [e]
  have xq : x (a q) = !b := Bool.eq_not_of_ne (by intro eq;rw [eq,Bool.xor_self] at e;contradiction)
  obtain ⟨z,hz,zq,zi,eq⟩ := h.turn hx
  have on : τ.Dom z := (h.face.dom _).mpr ⟨hz,by change z (a q) = b;rw [zq,xq,Bool.not_not]⟩
  have test := h.literal_on on
  rw [← h.unchanged hx hz eq,zi] at test
  simp [xq,test]

theorem impossible : False := by
  let v := extend n.v g.dst (coord (a q))
  have keep (l) (ne : l ≠ g.dst) : wire v l = n.port l := funext fun _ => ite_eq_right ne
  have old (l) (hl : l ∈ n.U) := keep l (fun eq =>
    h.fit.run.chain.sep hl (mem_ids.mpr ⟨_,h.gate,eq.symm⟩))
  have fresh : wire v g.dst = coord (a q) := funext fun _ => ite_eq_left rfl
  apply h.opt.no_duplicate (v := v) (nonconstant h.inst (by have := h.big;omega)) h.gate h.arg
  · intro l hl;rw [old _ (List.mem_append_left _ hl)];exact Same.refl _ _
  · exact h.fit.run.holds.congr (fun _ hl => by
      rw [old _ (h.fit.run.lin.rows _ hl)];exact Same.refl _ _)
  · rw [keep _ h.sole.out.symm];exact h.fit.run.result
  · rw [fresh,old _ (List.mem_append_left _ h.prim.input)]
    exact h.prim.same.symm
  intro C hc ne
  have nd : C.dst ≠ g.dst := fun eq => ne (h.fit.run.chain.same_gate hc h.gate eq)
  by_cases ca : C = A
  · subst C
    have op : Op σ.Dom true (wire v g.dst) (wire v j) (wire v A.dst) := by
      rw [fresh,keep _ h.diff.symm,keep _ nd]
      exact ⟨!b,θ,Same.of_phase (b := δ) (fun _ hx => h.shortcut hx)⟩
    rw [Box.ok,h.ac]
    rcases Box.inputs h.ag h.aj h.diff with ⟨eq,eq'⟩|⟨eq,eq'⟩ <;> rw [eq,eq']
    · exact op
    exact op.swap
  have off := not_or.mp (show ¬C.reads g.dst from fun cg => ca (h.sole.only _ hc cg))
  rw [Box.ok,keep _ (Ne.symm off.1),keep _ (Ne.symm off.2),keep _ nd]
  exact h.fit.run.sound _ hc

end PrivateReader

namespace PairProjection
variable (h : PairProjection σ τ n a q i g p b k f)
include h

theorem no_la (peak : Peak σ n a) : ¬LA k := by
  intro la
  rcases h.form with ⟨two,_⟩|⟨one,_⟩
  · exact h.no_repeated_la two la
  obtain ⟨_,hl⟩ := h.labels la
  rcases hl.split with valid|⟨_,_,hd⟩
  · exact hl.private_tail one valid
  obtain ⟨_,_,hp⟩ := hd.private_reader peak one
  exact hp.impossible

theorem obstruction (peak : Peak σ n a) : Obstructed τ k a ∧ ¬AndPorts k := by
  have rank := Nat.le_of_eq h.cut.rank
  have lower := h.below.earlier rank
  exact ⟨h.eq.obstructed lower h.balanced (h.no_la peak),fun hp => h.no_la peak
    (h.eq.labels_all lower (h.below.symmetry _ h.cut.clean rank) h.balanced hp)⟩

end PairProjection

#print axioms PairProjection.obstruction

end KnuthNet
