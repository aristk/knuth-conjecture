import KnuthConjecture.Network.Absorption

set_option autoImplicit false

/-! # Tracing changes after the removal of a blocked gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m : Net} {z : Bits} {Q T Z : List Nat} {S : Rows}
    {q i j p : Nat} {t : Sig} {b : Bool} {d : Nat → Nat} {f : Wiring} {g A B : Box} {u e : Nat}
    {W : List Nat} {l : Net} {V : List Nat}

structure GateShadow (σ ρ : State145) (n : Net) (a : Nat → Nat) (m : Net) (d : Nat → Nat)
    (f : Wiring) (q : Nat) (g : Box) (e : Nat) : Prop extends Shadow σ ρ n a m d f where
  pack : Packed n
  fee : phi11 ρ = (m.price : Int) + 6
  aux : q ∈ n.Y
  gate : g ∈ n.G
  arg : g.reads q
  other : g.reads e
  ne : e ≠ q
  left : f q = none
  marked : f g.dst = none
  once : (refs (n.G.erase g) n.o).count g.dst ≤ 1
  zero : bonus f (n.G.erase g) n.o = 0
  marks : ∀ i ∈ n.P, f i = none → i ≠ e → Fixed ρ.Dom (n.port i)

namespace Absorption
variable (h : Absorption σ τ ρ n a q t p b g e T Z S Q)
include h

theorem project (multi : Multi σ ρ t (n.remaining g ρ σ T Z S Q) W)
    (once : (refs (n.G.erase g) n.o).count g.dst ≤ 1)
    (hl : Lin T Z S (V ++ Q)) (le : bill σ ρ + cost T Z S (V ++ Q) ≤ n.reserve g) :
    ∃ m d f, GateShadow σ ρ n a m d f q g e ∧ m.X = T ∧
      (Solvent Z S (V ++ Q) → RowTest ρ.Dom n.v T S m.R) ∧
      ∀ i ∈ V, Fixed ρ.Dom (n.port i) := by
  obtain ⟨U,J,L,hs,hn,hc⟩ := hl.color_normal h.move.holds
  obtain ⟨k,eq,hk⟩ := hs.route
  rw [List.filterMap_append] at eq
  subst L
  have move : Move ρ.Dom n.v T Z S Q T U J (Q.filterMap k) :=
    ⟨(hs.lin.fewer_ports (List.sublist_append_right _ _)).1,hs.holds,fun _ e => e,hs.names,
      k,rfl,fun _ e => hk _ (List.mem_append_right _ e)⟩
  have high : 10 < phi11 ρ := by have := multi.large;omega
  have run := (h.fit.sub h.toll.sub).run
  obtain ⟨m,f,re,hx,hy,hr⟩ := h.rebuild run.sound run.result (nonconstant multi.clean (by omega))
    h.fixed_q (h.fixedG.restrict h.inside) (h.move.trans move) hs.lin hn
  have eq := re.price
  rw [hx,hy,hr] at eq
  have := hs.cost_le
  have := h.price
  unfold bill at le
  have sub : m.X ⊆ n.X := by rw [hx];exact fun _ e => h.move.inputs _ e
  obtain ⟨fee,opt⟩ := h.on_shadow h.toll.sub multi.clean high multi.rank multi.nonexceptional
    re.run re.value sub (by omega)
  obtain ⟨d,hd,hl⟩ := h.shadow_labels h.toll.sub re.value sub opt
  have sh : Shadow σ ρ n a m d f := ⟨h.toMainCase,h.toll.sub.dom,multi.clean,high,
    opt,hd,re.value,sub,hl,re.prog,re.output,re.action,re.arrives,re.routed⟩
  refine ⟨m,d,f,⟨sh,h.pack,fee,h.aux,h.gate,h.arg,h.other,h.ne,re.arg,re.marked,once,by omega,?_⟩,
    hx,hr ▸ hc (by omega),?_⟩
  · intro i hi ef ne
    rcases List.mem_append.mp (h.ports_eq.mem_iff.mp hi) with mem|mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact h.fixed_q
      split at mem <;> simp [ne] at mem
    have hh := re.faithful i mem
    rw [ef] at hh
    exact hh.fixed (Fixed.const _ _)
  intro i hi
  have hu := hk i (List.mem_append_left _ hi)
  have he : k i = none := by
    cases ef : k i with
    | none => rfl
    | some j =>
      have := List.length_pos_of_mem (List.mem_filterMap.mpr ⟨i,hi,ef⟩ : j ∈ V.filterMap k)
      omega
  rw [he] at hu
  exact hu.fixed (Fixed.const _ _)

end Absorption

namespace GateShadow
variable (h : GateShadow σ ρ n a m d f q g e)
include h

theorem alone (hb : B ∈ n.G) (ef : f B.dst = none) :
    (refs (n.G.erase g) n.o).count B.dst ≤ 1 := by
  by_cases eq : B = g
  · exact eq.symm ▸ h.once
  have := bonus.branch (mem_ids.mpr ⟨_,(List.mem_erase_of_ne eq).mpr hb,rfl⟩) ef n.o
  have := h.zero
  omega

theorem sole (hb : B ∈ n.G) (ef : f B.dst = none) (ne : B.dst ≠ e) :
    (refs n.G n.o).count B.dst ≤ 1 := by
  have nq : B.dst ≠ q := fun eq => h.fit.run.chain.sep (List.mem_append_right _ h.aux)
    (mem_ids.mpr ⟨_,hb,eq⟩)
  rw [(refs_perm (List.perm_cons_erase h.gate) _).count_eq,refs,List.count_cons,List.count_cons]
  rcases Box.inputs h.arg h.other h.ne.symm with ⟨ha,hb'⟩ | ⟨ha,hb'⟩ <;>
    simpa [ha,hb',ne.symm,nq.symm] using h.alone hb ef

theorem private_of (he : e ∈ ids n.G → f e = none → False) : PrivateControls n f i := by
  intro _ _ _ B hb _ ef
  exact h.sole hb ef fun eq => he (mem_ids.mpr ⟨_,hb,eq⟩) (eq ▸ ef)

theorem private_except : ∃ p, ∀ i, i ≠ p → PrivateControls n f i := by
  by_cases bad : ∃ i, ¬PrivateControls n f i
  · have witness (i) (hn : ¬PrivateControls n f i) :
        ∃ A ∈ n.G.erase g, A.reads e ∧ f A.dst = some i ∧ Sole (n.G.erase g) n.o e A := by
      apply Classical.byContradiction
      intro no
      apply hn
      intro A ha fi B hb hr ef
      by_cases eq : B.dst = e
      · have ne : A ≠ g := by rintro rfl; rw [h.marked] at fi; contradiction
        have ha' := (List.mem_erase_of_ne ne).mpr ha
        have he : A.reads e := eq ▸ hr
        have := h.alone hb ef
        rw [eq] at this
        have := List.count_pos_iff.mpr (he.refs ha' n.o)
        exact (no ⟨_,ha',he,fi,sole_of_count ha' he (by omega)⟩).elim
      exact h.sole hb ef eq
    obtain ⟨p,hp⟩ := bad
    obtain ⟨A,ha,hr,fp,ss⟩ := witness p hp
    refine ⟨p,fun i ne => Classical.byContradiction fun hi => ?_⟩
    obtain ⟨B,hb,hr',fi,_⟩ := witness i hi
    rw [ss.only _ hb hr',fp] at fi
    exact ne (Option.some.inj fi.symm)
  exact ⟨0,fun _ _ => Classical.byContradiction fun hh => bad ⟨_,hh⟩⟩

theorem only (ha : A ∈ n.G) (bl : blocked f A = true) : A = g := by
  apply Classical.byContradiction
  intro ne
  have := bonus.block ((List.mem_erase_of_ne ne).mpr ha) bl n.o
  have := h.zero
  omega

theorem initial (hz : Shift ρ z) (he : e ∈ n.P → f e = none → Steady σ n z e) :
    ∀ l ∈ n.P, f l = none → Steady σ n z l := by
  intro l hl fl
  by_cases eq : l = e
  · subst l; exact he hl fl
  exact h.transfer hz hl ((h.marks l hl fl eq).eq (base ρ) (dom_translate (base ρ) hz))

theorem clear (hz : Shift ρ z) (he : Steady σ n z e) : ClearAt σ ρ n f z := by
  have init := h.initial hz (fun _ _ => he)
  refine ⟨hz,init,?_⟩
  intro A ha bl l hl
  rw [h.only ha bl] at hl
  rcases h.arg.pair h.other h.ne.symm hl with rfl | rfl
  · exact init _ (mem_ports.mpr ⟨h.arg.refs h.gate _,List.mem_append_right _ h.aux⟩) h.left
  exact he

theorem steady_mark (hz : Shift ρ z) (hee : e ∉ n.P) (fe : f e = none) :
    ClearAt σ ρ n f z := by
  refine ⟨hz,h.initial hz (fun h => (hee h).elim),?_⟩
  intro A ha bl
  rw [h.only ha bl] at bl
  rcases Box.inputs h.arg h.other h.ne.symm with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp [blocked,ha,hb,fe,h.left] at bl

theorem passes (ne : f e ≠ some i) (ha : A ∈ n.G) (hr : A.receives f i) :
    blocked f A ≠ true := by
  intro bl
  rw [h.only ha bl] at hr
  obtain ⟨l,hl,el⟩ := hr.name
  rcases h.arg.pair h.other h.ne.symm hl with rfl | rfl
  · rw [h.left] at el; contradiction
  exact ne el

end GateShadow

/-! ## Which primary can receive a change from the removed gate? -/

/-- A path through marked gates that ends at a transmission to i. -/
inductive Feeds (n : Net) (g : Box) (f : Wiring) (i : Nat) : Nat → Prop where
  | last {l : Nat} (hf : f l = some i) : Feeds n g f i l
  | step {l : Nat} {A : Box} (hf : f l = none) (ha : A ∈ n.G.erase g) (hr : A.reads l)
      (next : Feeds n g f i A.dst) : Feeds n g f i l

theorem Feeds.value (h : Feeds n g f i u) : f u = none ∨ f u = some i := by
  cases h with
  | last hf => exact .inr hf
  | step hf => exact .inl hf

namespace GateShadow
variable (h : GateShadow σ ρ n a m d f q g e)
include h

theorem unique (hp : Feeds n g f i u) (hp' : Feeds n g f j u) (hu : u ∈ ids n.G) :
    i = j := by
  induction hp with
  | last hf =>
    exact Option.some.inj (hf.symm.trans (hp'.value.resolve_left (by simp [hf])))
  | @step l A hf ha hr next ih =>
    cases hp' with
    | last he => rw [hf] at he; contradiction
    | @step _ B _ hb hb' next' =>
      obtain ⟨C,hc,rfl⟩ := mem_ids.mp hu
      have := h.alone hc hf
      have := List.count_pos_iff.mpr (hr.refs ha n.o)
      have eq := (sole_of_count ha hr (o := n.o) (by omega)).only _ hb hb'
      subst B
      exact ih next' (mem_ids.mpr ⟨_,List.mem_of_mem_erase ha,rfl⟩)

theorem one_path : ∃ p, ∀ i, i ≠ p → ¬Feeds n g f i g.dst := by
  by_cases hh : ∃ p, Feeds n g f p g.dst
  · obtain ⟨p,hp⟩ := hh
    exact ⟨p,fun i ne hi => ne (h.unique hi hp (mem_ids.mpr ⟨_,h.gate,rfl⟩))⟩
  exact ⟨0,fun _ _ hp => hh ⟨_,hp⟩⟩

theorem backward (hi : i ∈ m.X) (ha : A ∈ n.G.erase g) (hf : Feeds n g f i A.dst) :
    Feeds n g f i A.a ∧ Feeds n g f i A.b := by
  have ha' := List.mem_of_mem_erase ha
  have ne : A ≠ g := h.fit.run.chain.rest (List.perm_cons_erase h.gate) ha
  have nz : blocked f A ≠ true := fun e => ne (h.only ha' e)
  have st := h.action _ ha'
  have dx : i ≠ A.dst := fun e => h.fit.run.chain.sep (List.mem_append_left _ (h.inputs hi))
    (mem_ids.mpr ⟨_,ha',e.symm⟩)
  have pair : (f A.a = none ∨ f A.a = some i) ∧ (f A.b = none ∨ f A.b = some i) := by
    have hh := hf.value
    cases ea : f A.a <;> cases eb : f A.b <;>
      simp [blocked,Box.step,ea,eb] at st hh nz ⊢ <;> grind
  exact ⟨pair.1.elim (fun e => .step e ha (.inl rfl) hf) .last,
    pair.2.elim (fun e => .step e ha (.inr rfl) hf) .last⟩

theorem steady_path (hi : i ∈ m.X) (hz : Shift ρ z) (zi : z (d i) = false)
    (init : ∀ l ∈ n.P, f l = none → Steady σ n z l)
    (free : Feeds n g f i g.dst → f e = some i) :
    Settled σ n f i z := by
  intro l hl ef
  suffices ∀ c ∈ n.P ++ ids n.G, Feeds n g f i c → Steady σ n z c
    from this _ hl (.last ef)
  refine h.fit.run.chain.on_ports.induct_wires (P := fun c =>
    Feeds n g f i c → Steady σ n z c) ?_ ?_
  · intro l hl hp
    rcases hp.value with el | el
    · exact init _ hl el
    have hr := h.routed _ (List.mem_append_left _ hl) _ el
    have ha := (h.reads' i hi).2
    rw [Net.port,h.value] at ha
    apply h.transfer hz hl
    exact (hr.trans ha).agree (base ρ) (dom_translate (base ρ) hz)
      (by simp [coord,xorDir,zi])
  intro A ha a₁ a₂ hp
  have both : Steady σ n z A.a ∧ Steady σ n z A.b := by
    by_cases ne : A = g
    · subst A
      have sq := init _ (mem_ports.mpr ⟨h.arg.refs h.gate _,List.mem_append_right _ h.aux⟩) h.left
      rcases Box.inputs h.arg h.other h.ne.symm with ⟨ea,eb⟩|⟨ea,eb⟩
      · simp only [ea,eb] at a₁ a₂ ⊢
        exact ⟨sq,a₂ (.last (free hp))⟩
      simp only [ea,eb] at a₁ a₂ ⊢
      exact ⟨a₁ (.last (free hp)),sq⟩
    obtain ⟨aa,ab⟩ := h.backward hi ((List.mem_erase_of_ne ne).mpr ha) hp
    exact ⟨a₁ aa,a₂ ab⟩
  intro x hx
  obtain ⟨F,hF⟩ := Box.table (h.fit.run.sound _ ha)
  exact hF.agree hx (dom_translate hx (hz.lift h.sub)) (by rw [both.1 _ hx,both.2 _ hx])

end GateShadow

/-! ## One excluded sign suffices for a nonlinear second argument -/

/-- The properties of a direction used for lifting, with a possible
exception at the specified sign. -/
structure Permitted (σ ρ : State145) (n m : Net) (d : Nat → Nat) (f : Wiring)
    (p : Nat) (z : Bits) : Prop where
  init : ∀ l ∈ n.P, f l = none → Steady σ n z l
  single : ∀ i ∈ m.X, d i ≠ p → PrivateControls n f i
  free : ∀ i ∈ m.X, d i ≠ p → z (d i) = true → ∀ A ∈ n.G, A.receives f i → blocked f A ≠ true
  quiet : ∀ i ∈ m.X, d i ≠ p → z (d i) = false → Settled σ n f i z

def PairMove (ρ : State145) (u i j : Nat) (z : Bits) : Prop :=
  Motion ρ (fun _ => false) i u z ∨ Motion ρ (fun _ => false) j u z

theorem PairMove.support (hz : PairMove ρ u i j z) : SupportedOn ρ [u,i,j] z := by
  rcases hz with h|h <;> exact ⟨h.shift,fun _ e he =>
    h.rest _ e (fun s => he (by simp [s])) (fun s => he (by simp [s]))⟩

theorem PairMove.swap (hz : PairMove ρ u i j z) : PairMove ρ u j i z := Or.symm hz

namespace GateShadow
variable (h : GateShadow σ ρ n a m d f q g e)
include h

theorem permit (hz : ClearAt σ ρ n f z)
    (hs : ∀ i ∈ m.X, d i ≠ p → PrivateControls n f i) :
    Permitted σ ρ n m d f p z :=
  ⟨hz.initial,hs,fun _ hi _ zi => h.clear_pass hz hi zi,fun _ hi _ zi => h.settled hz hi zi⟩

theorem nonlinear (he : e ∉ n.P) :
    ∃ p, ∀ z, Shift ρ z → (p ∈ ρ.Re → z p = false) → Permitted σ ρ n m d f p z := by
  cases ef : f e with
  | none =>
    obtain ⟨p,hp⟩ := h.private_except
    exact ⟨d p,fun _ hz _ => h.permit (h.steady_mark hz he ef)
      (fun i _ ne => hp i (fun eq => ne (congrArg d eq)))⟩
  | some l =>
    have priv (i) : PrivateControls n f i := h.private_of (fun _ => by simp [ef])
    have init {z} (hz : Shift ρ z) := h.initial hz (fun _ => by simp [ef])
    by_cases hl : l ∈ m.X
    · refine ⟨d l,fun z hz zl => ?_⟩
      have hh := h.steady_path hl hz (zl (real_of_mem h.clean (h.reads' _ hl).1)) (init hz) (fun _ => ef)
      exact h.permit (h.clear hz (hh _ (h.fit.run.chain.on_ports.cover _
        (h.other.refs h.gate _)) ef)) (fun _ _ _ => priv _)
    obtain ⟨p,hp⟩ := h.one_path
    refine ⟨d p,fun z hz _ => ⟨init hz,fun _ _ _ => priv _,?_,?_⟩⟩
    · intro i hi _ _
      exact fun _ ha hr => h.passes
        (fun eq => hl ((Option.some.inj (ef.symm.trans eq)).symm ▸ hi)) ha hr
    intro i hi ne zi
    exact h.steady_path hi hz zi (init hz)
      (fun e => (hp i (fun eq => ne (congrArg d eq)) e).elim)

end GateShadow

theorem Permitted.ready (hm : Mounted ρ m d u i j) (avoid : p ∉ [u,d i,d j])
    (good : ∀ z, PairMove ρ u (d i) (d j) z → Permitted σ ρ n m d f p z) :
    ArmReady σ ρ n d f u i j := by
  obtain ⟨x,hx,_⟩ := hm.direct.left_motion
  have ne : d i ≠ p := fun e => avoid (by simp [e])
  have nj : d j ≠ p := fun e => avoid (by simp [e])
  have hh := good x (.inl hx)
  refine ⟨hh.single _ hm.left ne,hh.free _ hm.left ne hx.first,?_⟩
  intro z hz
  have hk := good z (.inl hz)
  exact ⟨hk.init,hk.quiet _ hm.right nj (hz.rest _ hm.direct.mobile.real.2.2
    hm.direct.mobile.distinct.2.2.symm hm.direct.mobile.distinct.2.1)⟩

end KnuthNet
