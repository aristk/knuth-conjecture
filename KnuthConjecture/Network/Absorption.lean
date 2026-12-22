import KnuthConjecture.Network.CycleBlock

set_option autoImplicit false

/-! # Blocking an AND within the part being restricted -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m : Net} {v : Values} {z : Bits}
    {X Q T Z : List Nat} {S : Rows} {q i p : Nat} {t : Sig} {b : Bool} {f : Wiring} {g : Box}
    {e o : Nat} {D : Domain} {s : Sig} {l : Net} {U V : List Nat} {α : Int}

/-- The original linear ports that still have a reader after removing g. -/
def Net.leads (n : Net) (g : Box) := ports n.U (n.G.erase g) n.o

/-- The contribution left for the linear system after charging all
remaining boxes, including the uses of the removed result. -/
def Net.reserve (n : Net) (g : Box) : Int :=
  (n.price : Int) + (n.openAt g).P.length - (n.G.erase g).length

structure AbsorbGate (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (e : Nat) : Prop extends BlockSide σ τ n a q t p b g where
  other : g.reads e
  ne : e ≠ q
  live : Live (n.G.erase g) n.o

theorem BlockSide.absorb (h : BlockSide σ τ n a q t p b g)
    (ge : g.reads e) (ne : e ≠ q) (keep : e ∈ n.U ∨ 2 ≤ (refs n.G n.o).count e) :
    AbsorbGate σ τ n a q t p b g e := by
  refine ⟨h,ge,ne,?_⟩
  intro A ha
  have ha' := List.mem_of_mem_erase ha
  have nq : A.dst ≠ q := fun eq => h.fit.run.chain.sep (List.mem_append_right _ h.aux)
    (mem_ids.mpr ⟨_,ha',eq⟩)
  have he := List.count_pos_iff.mpr (h.basic.live _ ha')
  have hh : A.dst = e → 2 ≤ (refs n.G n.o).count A.dst := by
    intro eq
    rw [eq]
    exact keep.resolve_left fun he => h.fit.run.chain.sep he (mem_ids.mpr ⟨_,ha',eq⟩)
  rw [(refs_perm (List.perm_cons_erase h.gate) n.o).count_eq,refs,List.count_cons,List.count_cons]
    at he hh
  apply List.count_pos_iff.mp
  rcases Box.inputs h.arg ge ne.symm with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;>
    simp only [e₁,e₂,beq_iff_eq,nq.symm,ite_false] at he hh
  all_goals
    by_cases ae : e = A.dst
    · have hle := hh ae.symm
      rw [ite_eq_left ae] at hle
      omega
    rw [ite_eq_right ae] at he
    omega

namespace AbsorbGate
variable (h : AbsorbGate σ τ n a q t p b g e)
include h

theorem fresh : g.dst ∉ n.U :=
  fun h' => h.fit.run.chain.sep h' (mem_ids.mpr ⟨_,h.gate,rfl⟩)

theorem used : g.dst ∈ refs (n.G.erase g) n.o := by
  have he := (refs_perm (List.perm_cons_erase h.gate) n.o).mem_iff.mp (h.basic.live _ h.gate)
  have loop := h.fit.run.chain.no_loop h.gate
  simp only [refs,List.mem_cons] at he
  exact he.elim (fun e => (loop (.inl e)).elim)
    (fun h => h.resolve_left (fun e => loop (.inr e)))

theorem sub : n.leads g ⊆ n.P := by
  intro i hi
  obtain ⟨he,hx⟩ := mem_ports.mp hi
  exact mem_ports.mpr ⟨(refs_perm (List.perm_cons_erase h.gate) n.o).mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)),hx⟩

theorem ports_eq : n.P.Perm (q :: (if e ∈ n.U then [e] else []) ++ n.leads g) := by
  have perm := (refs_perm (List.perm_cons_erase h.gate) n.o).filter (fun i => n.U.contains i)
  have qin : q ∈ n.U := List.mem_append_right _ h.aux
  refine perm.trans ?_
  rcases Box.inputs h.arg h.other h.ne.symm with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;>
    by_cases mem : e ∈ n.U <;> simp [refs,e₁,e₂,qin,mem,Net.leads,ports]
  exact List.Perm.swap _ _ _

theorem exposed : (n.openAt g).P.length = (n.leads g).length + (refs (n.G.erase g) n.o).count g.dst := by
  let L := (n.openAt g).P
  have eq : L.filter (fun i => i != g.dst) = n.leads g := by
    change ((refs (n.G.erase g) n.o).filter (fun i => (g.dst :: n.U).contains i)).filter _ = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases e : i = g.dst
    · simp [e,h.fresh]
    simp [e]
  have hc : L.count g.dst = (refs (n.G.erase g) n.o).count g.dst :=
    count_ports (List.mem_cons_self (a := g.dst) (l := n.U)) _ _
  have := filtered_count L g.dst
  rw [hc,eq] at this
  exact this.symm

theorem reserve : n.reserve g = (n.linearCost : Int) + (refs (n.G.erase g) n.o).count g.dst -
    (if e ∈ n.U then 1 else 0) := by
  have := h.fit.run.linear h.basic.normal.paid
  have := List.length_pos_of_mem h.gate
  have len := h.ports_eq.length_eq
  have := h.exposed
  rw [Net.reserve,List.length_erase_of_mem h.gate]
  split <;> rename_i mem <;> simp [mem] at len <;> omega

theorem limit : n.reserve g ≤ (n.price : Int) + 1 := by
  have he := (h.fit.run.chain.cut_gate h.gate).mark_total h.live (fun _ => none)
  simp only [Option.isNone_none,List.countP_true,length_refs,ids,List.length_map] at he
  change _ = (n.openAt g).P.length + _ + _ at he
  unfold Net.reserve
  omega

theorem span (inside : ∀ x, ρ.Dom x → τ.Dom x)
    (frozen : ∃ i ∈ σ.Re, Fixed ρ.Dom (coord i)) : Separating ρ n.v (n.leads g) := by
  intro x hx y hy he
  have hx' := h.face.sub.dom _ (inside _ hx)
  have hz : Shift τ (xorDir x y) := difference_direction (inside _ hx) (inside _ hy)
  have eq : xorDir x (xorDir x y) = y := by funext i; simp [xorDir]
  suffices xorDir x y = fun _ => false by
    funext i
    simpa [xorDir] using congrFun this i
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,hi,hf⟩ := frozen
  have hk : τ.Re.length + 3 ≤ 2 * τ.Fp.length := by
    have := h.index
    have := h.face.perm.length_eq
    have := h.face.rank
    omega
  have hp : ∀ u, τ.Dom u → target τ u = target τ (xorDir u (xorDir x y)) := by
    intro u hu
    have hv := dom_translate hu hz
    apply (sub_target h.fit.inst h.face.sub).agree hu hv
    apply h.fit.run.result.agree (h.face.sub.dom _ hu) (h.face.sub.dom _ hv)
    apply (h.fit.run.chain.cut_gate h.gate).on_ports.agree
      (fun _ e => h.fit.run.sound _ (List.mem_of_mem_erase e))
      (h.face.sub.dom _ hu) (h.face.sub.dom _ hv)
    intro l hl
    obtain ⟨hr,hl'⟩ := mem_ports.mp hl
    rcases List.mem_cons.mp hl' with rfl | hl'
    · exact h.fixedG.eq hu hv
    have ha := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ hl'
    exact ha.steady (hz.lift h.face.sub.dom) hx' (eq.symm ▸ he _ (mem_ports.mpr ⟨hr,hl'⟩))
      u (h.face.sub.dom _ hu)
  have flip := (period_all h.face.clean hk hz ne hp).2 i
    (h.face.clean.normal.realSub i (h.face.perm.mem_iff.mp hi))
  have stay : x i = y i := hf.eq hx hy
  simp [xorDir,stay] at flip

end AbsorbGate

/-! ## Propagating marks after the removal of one AND -/

/-- The linear ports for which the new system must supply values. -/
def Net.kept (n : Net) (g : Box) (q : Nat) := omitNames [q] (n.leads g)

structure Cast (D : Domain) (v : Values) (n : Net) (g : Box) (q : Nat)
    (V Q : List Nat) (f : Wiring) (o : Nat) : Prop where
  action : Action f n.G
  arg : f q = none
  marked : f g.dst = none
  arrives : Arrives f n.P V
  routed : ∀ i ∈ n.P ++ ids n.G, ∀ j, f i = some j → Same D (wire v i) (wire v j)
  faithful : Faithful D v f (n.leads g)
  ports : (n.openAt g).P.filterMap f = Q
  output : f n.o = some o
  result : Same D (wire v n.o) (wire v o)

namespace AbsorbGate
variable (h : AbsorbGate σ τ n a q t p b g e)
include h

theorem left_port : q ∈ n.P := mem_ports.mpr
  ⟨h.arg.refs h.gate _,List.mem_append_right _ h.aux⟩

theorem kept : n.kept g q ⊆ n.P :=
  fun _ hi => h.sub (mem_omit.mp hi).1

omit h in
theorem lead_output (ho : n.o ∈ n.P) : n.o ∈ n.leads g :=
  mem_ports.mpr ⟨answer_ref _ _,(mem_ports.mp ho).2⟩

omit h in
theorem port_map (hq : f q = none) (hg : f g.dst = none) :
    (n.openAt g).P.filterMap f = (n.kept g q).filterMap f := by
  change ((refs (n.G.erase g) n.o).filter (fun i => (g.dst :: n.U).contains i)).filterMap f =
    (((refs (n.G.erase g) n.o).filter (fun i => n.U.contains i)).filter
      (fun i => ![q].contains i)).filterMap f
  simp only [List.filterMap_filter]
  apply filter_agree
  intro i _
  by_cases eq : i = g.dst
  · simp [eq,hg]
  by_cases ei : i = q
  · simp [ei,hq]
  simp [eq,ei]

theorem cast (hs : Sound D v n.G) (hn : ¬Fixed D (wire v n.o))
    (hf : Fixed D (wire v q)) (hg : Fixed D (wire v g.dst))
    (hr : Routes D v v (n.kept g q) Q) (hv : Q ⊆ V) :
    ∃ f o, Cast D v n g q V Q f o := by
  let M := omitNames (n.leads g) n.P
  obtain ⟨w,hw,ha⟩ := hr
  let k := fun i => if i ∈ n.kept g q then w i else none
  have hk (i) (hi : i ∈ n.P) (he : i ∉ M) : Same D (wire v i) (signal v (k i)) := by
    have hu : i ∈ n.leads g := Classical.byContradiction fun h => he (mem_omit.mpr ⟨hi,h⟩)
    unfold k
    split
    · exact ha _ (by assumption)
    rename_i hm
    have eq : i = q := Classical.byContradiction fun ne =>
      hm (mem_omit.mpr ⟨hu,by simp [ne]⟩)
    subst i
    exact hf.same (Fixed.const _ _)
  have miss (i) (hi : i ∈ M) : i ∈ n.P ∧ k i = none :=
    ⟨(mem_omit.mp hi).1,ite_eq_right fun e => (mem_omit.mp hi).2 (mem_omit.mp e).1⟩
  have stop (B) (hb : B ∈ n.G) (he : B.a ∈ M ∨ B.b ∈ M) : Fixed D (wire v B.dst) := by
    have hh := (List.perm_cons_erase h.gate).mem_iff.mp hb
    rcases List.mem_cons.mp hh with rfl | hh
    · exact hg
    have aux (i) (hr : B.reads i) (hi : i ∈ M) : False :=
      (mem_omit.mp hi).2 (mem_ports.mpr ⟨hr.refs hh _,(mem_ports.mp (mem_omit.mp hi).1).2⟩)
    exact (he.elim (aux _ (.inl rfl)) (aux _ (.inr rfl))).elim
  obtain ⟨f,fe,ft,act,force⟩ := h.fit.run.chain.on_ports.propagate_ignoring
    (f := k) hs M hk miss stop
  have fq : f q = none := (fe _ h.left_port).trans (ite_eq_right (by simp [Net.kept,mem_omit]))
  have fg := force g h.gate (by rcases h.arg with he|he <;> simp [← he,fq]) hg
  have un (i) (hi : i ∈ M) : f i = none := (fe _ (miss i hi).1).trans (miss i hi).2
  have follow (i) (hi : i ∈ n.kept g q) : f i = w i := (fe _ (h.kept hi)).trans (ite_eq_left hi)
  have ho := ft n.o h.fit.run.chain.on_ports.answer
    (fun e => (mem_omit.mp e).2 (lead_output (mem_omit.mp e).1))
  cases out : f n.o with
  | none => rw [out] at ho; exact (hn (ho.fixed (Fixed.const _ _))).elim
  | some o =>
    rw [out] at ho
    refine ⟨f,o,act,fq,fg,?_,?_,?_,(port_map fq fg).trans ((filter_agree follow).trans hw.symm),
      out,ho⟩
    · intro i hi j hj
      rw [fe _ hi] at hj
      unfold k at hj
      split at hj
      · exact hv (hw ▸ List.mem_filterMap.mpr ⟨i,by assumption,hj⟩)
      contradiction
    · intro i hi j hj
      have hh := ft _ hi (fun e => by rw [un _ e] at hj; contradiction)
      rw [hj] at hh
      exact hh
    intro i hi
    exact ft _ (List.mem_append_left _ (h.sub hi)) fun e => (mem_omit.mp e).2 hi

end AbsorbGate

/-! ## Rebuilding after absorption with exact accounting -/

structure Absorbed (D : Domain) (s : Sig) (v : Values) (n m : Net) (g : Box) (q : Nat)
    (U Q : List Nat) (f : Wiring) : Prop extends Cast D v n g q m.U Q f m.o where
  run : Runs D s m
  value : m.v = v
  prog : m.G = rewrite f n.G
  price : (m.price : Int) + bonus f (n.G.erase g) n.o + n.reserve g + U.length =
    (n.price : Int) + cost m.X m.Y m.R (U ++ Q)

namespace AbsorbGate
variable (h : AbsorbGate σ τ n a q t p b g e)
include h

theorem rebuild (hs : Sound D v n.G) (res : Same D s (wire v n.o)) (hn : ¬Fixed D s)
    (hf : Fixed D (wire v q)) (hg : Fixed D (wire v g.dst))
    (hm : Move D v n.X n.Y n.R (n.kept g q) T Z S Q)
    (hl : Lin T Z S (U ++ Q)) (norm : Normal Z S (U ++ Q)) :
    ∃ m f, Absorbed D s v n m g q U Q f ∧ m.X = T ∧ m.Y = Z ∧ m.R = S := by
  obtain ⟨f,o,hc⟩ := h.cast hs (fun e => hn (res.fixed e)) hf hg hm.route
    (V := T ++ Z) (fun _ e => hm.lin.ports _ e)
  let m : Net := ⟨T,Z,S,rewrite f n.G,o,v⟩
  have hd (i) (hi : i ∈ T ++ Z) : i ∉ ids n.G := by
    apply h.fit.run.chain.sep
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (hm.inputs _) (hm.names _))
  have hr : Runs D s m := by
    have chain := h.fit.run.chain.on_ports
    refine ⟨⟨hm.lin.names,hm.lin.rows,fun _ e => (mem_ports.mp e).2,hm.lin.square⟩,
      hm.holds,norm.wide,chain.rewrite_ok hc.action hc.arrives hd hc.output,
      chain.rewrite_sound_some hs ?_,res.trans hc.result⟩
    intro i hi he
    cases ef : f i with
    | none => contradiction
    | some j => exact hc.routed i hi j ef
  refine ⟨m,f,⟨hc,hr,rfl,rfl,?_⟩,rfl,rfl,rfl⟩
  have fee := (h.fit.run.chain.cut_gate h.gate).fee h.live
    (f := f) (fun _ e => hc.action _ (List.mem_of_mem_erase e))
    (by rw [hc.output];simp)
  have im : g.image f = none := by
    rcases h.arg with eq|eq
    · simp [Box.image,← eq,hc.arg]
    cases ha : f g.a <;> simp [Box.image,ha,← eq,hc.arg]
  have len := ((List.perm_cons_erase h.gate).filterMap (fun x => x.image f)).length_eq
  rw [List.filterMap_cons,im] at len
  change (rewrite f n.G).length = (rewrite f (n.G.erase g)).length at len
  change _ + (n.openAt g).P.length + _ = _ + ((n.openAt g).P.filterMap f).length at fee
  rw [hc.ports,← len] at fee
  have hp := hr.price
  have length := hl.formula norm.paid
  rw [List.length_append] at length
  change m.price + 2 * S.length = T.length + S.flatten.length + (rewrite f n.G).length at hp
  change (m.price : Int) + _ + _ + _ = _ + cost T Z S (U ++ Q)
  unfold Net.reserve
  omega

end AbsorbGate

/-! ## Parallel sections with a blocked AND -/

def Net.remaining (n : Net) (g : Box) (ρ : State145) (σ : State145) (T Z : List Nat)
    (S : Rows) (Q : List Nat) := n.reserve g - cost T Z S Q - bill σ ρ

structure Absorption (σ τ ρ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (e : Nat) (T Z : List Nat) (S : Rows) (Q : List Nat) : Prop
    extends AbsorbGate σ τ n a q t p b g e where
  inside : ∀ x, ρ.Dom x → τ.Dom x
  frozen : ∃ i ∈ σ.Re, Fixed ρ.Dom (coord i)
  move : Move ρ.Dom n.v n.X n.Y n.R (n.kept g q) T Z S Q
  toll : Toll σ ρ (n.reserve g - cost T Z S Q)

namespace Absorption
variable (h : Absorption σ τ ρ n a q t p b g e T Z S Q)
include h

theorem fixed_q : Fixed ρ.Dom (n.port q) := by
  have he := h.fixed b
  rw [← h.cut] at he
  exact he.restrict h.inside

theorem separates : Separating ρ n.v (n.kept g q) := by
  intro x hx y hy he
  apply h.span h.inside h.frozen _ hx _ hy
  intro i hi
  by_cases eq : i = q
  · subst i; exact h.fixed_q.eq hx hy
  exact he i (mem_omit.mpr ⟨hi,by simp [eq]⟩)

theorem residual : Residual ρ (n.remaining g ρ σ T Z S Q) := by
  have hp := h.fit.sub h.toll.sub
  have rank := h.move.full_rank_price h.toll.sub.inst
    (fun _ hi => hp.atoms.affine hp.run.lin hp.run.holds _ (List.mem_append_left _ hi)) h.separates
  have := h.toll.price
  have := h.limit
  have := h.price
  refine ⟨h.toll.sub.inst,?_,?_⟩ <;> unfold Net.remaining bill <;> unfold bill at * <;> omega

theorem slides : Slides σ ρ t (n.remaining g ρ σ T Z S Q) := by
  constructor
  intro z hz ht hv
  obtain ⟨run,ha,he⟩ := h.fit.sample hz h.toll.sub
  have lift := h.move.congr (fun _ e => (mem_ports.mp (h.kept e)).2) he
  obtain ⟨U,J,L,hm,hn,hc⟩ := lift.normal
  have hf : Fixed ρ.Dom (fun x => n.v (xorDir x z) q) :=
    (he q (List.mem_append_right _ h.aux)).fixed h.fixed_q
  have hg : Fixed ρ.Dom (fun x => n.v (xorDir x z) g.dst) := by
    obtain ⟨b',hb⟩ := h.fixedG
    refine ⟨b',fun x hx => hb _ ((h.face.dom _).mpr ⟨dom_translate (h.toll.sub.dom _ hx) hz,?_⟩)⟩
    rw [h.linear.map_xor,ht,Bool.xor_false]
    exact ((h.face.dom _).mp (h.inside _ hx)).2
  obtain ⟨m,f,re,hx,hy,hr⟩ := h.rebuild (U := []) run.sound run.result hv hf hg hm hm.lin hn
  refine ⟨m,re.run,?_,?_,?_⟩
  · rw [re.value,hx]
    exact ha.subset h.move.inputs
  · rw [re.value,hx]
    exact (h.move.determines h.separates).congr
      (fun _ hi => he _ (List.mem_append_left _ (h.move.inputs _ hi)))
  have eq := re.price
  rw [hx,hy,hr,List.nil_append,List.length_nil] at eq
  have := h.price
  unfold Net.remaining bill
  omega

theorem family : Family σ ρ t (n.remaining g ρ σ T Z S Q) := by
  have := h.toll.price
  have := h.toll.rank
  refine ⟨h.slides,h.inst,h.below,h.toll.trail.weaken ?_,?_,h.residual,?_,h.linear⟩
  · unfold Net.remaining; omega
  · exact h.toll.trail.order.resolve_left (by
      obtain ⟨i,hi,hf⟩ := h.frozen
      rintro rfl
      obtain ⟨z,hz,ho⟩ := (Coordinates.real h.inst).nz i hi
      have eq : σ.x0 i = xorDir σ.x0 z i := hf.eq (base _) (dom_translate (base _) hz)
      simp [xorDir,ho] at eq)
  unfold Net.remaining
  omega

theorem multi (hx : X ⊆ n.X) (hn : X.Nodup) (hl : 3 ≤ X.length)
    (hf : ∀ i ∈ X, Fixed ρ.Dom (n.port i))
    (eq : ∀ z, Shift σ z → Coherent σ ρ z → t z = parityOver (X.map a) z) :
    ∃ W, Multi σ ρ t (n.remaining g ρ σ T Z S Q) W := by
  obtain ⟨W,hw⟩ := Frozen.exists_list h.fit.inst ρ
  have nd := nodup_map_on_gen145 a X hn (fun _ hi _ hj =>
    h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) (hx hi) (hx hj))
  have sub : X.map a ⊆ W := by
    intro l he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact h.primary_fixed h.toll.sub hw (hx hi) (hf _ hi)
  have len : 3 ≤ (X.map a).length := by simpa
  have mem (i) (hi : i ∈ W) := h.face.perm.mem_iff.mp (hw.sub hi)
  refine ⟨W,h.family,hw,Nat.le_trans len (nodup_length_le145 _ _ nd sub),
    .inr ⟨_,nd,sub,len,eq⟩,?_,?_⟩
  · intro i he
    obtain ⟨z,hz,ho⟩ := (Coordinates.real h.face.clean).nz i (mem _ he)
    exact ⟨z,⟨hz.lift h.face.sub.dom,h.face.zero hz⟩,ho⟩
  intro i he j hj ne
  obtain ⟨z,hz,ho⟩ := (Coordinates.real h.face.clean).sep i (mem _ he) j (mem _ hj) ne
  exact ⟨z,⟨hz.lift h.face.sub.dom,h.face.zero hz⟩,ho⟩

theorem parity (hx : X ⊆ n.X) (hs : Same σ.Dom (n.port q) (par n.v X)) (hz : Shift σ z) :
    t z = parityOver (X.map a) z := by
  have hh := Same.parity (D := σ.Dom) (r := X) (v := n.v) (w := fun x i => x (a i))
    (fun _ hi => (h.reads _ (hx hi)).2)
  have he : Same σ.Dom t (parityOver (X.map a)) := by
    have e : parityOver (X.map a) = par (fun x i => x (a i)) X := funext (par_map _ _)
    rw [e]
    exact (h.value.symm.trans hs).trans hh
  have eq := he.diff (base σ) (dom_translate (base σ) hz)
  simpa [h.linear.map_xor,(parityOver_boolLinear _).map_xor] using eq

end Absorption

end KnuthNet
