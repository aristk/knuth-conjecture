import KnuthConjecture.Network.QuartetContact

set_option autoImplicit false

/-! # Replacing an operand of the blocking conjunction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {U : List Nat} {G : Program} {o q i j u p : Nat} {g r : Box}
  {D : Domain} {A : Sig → Prop} {s : Sig} {n m k : Net}
  {σ τ : State145} {a : Nat → Nat} {b : Bool}

theorem Chain.retarget (h : Chain U G o) (hg : g ∈ G) (hr : r.dst = g.dst)
    (ha : r.a ∈ U ∨ g.reads r.a) (hb : r.b ∈ U ∨ g.reads r.b) :
    ∃ H J, G.Perm (g :: J) ∧ H.Perm (r :: J) ∧ Chain U H o := by
  induction G generalizing U with
  | nil => contradiction
  | cons t G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨r::G,G,.refl _,.refl _,⟨?_,?_,by rw [hr]; exact h.2.2.1,by rw [hr]; exact h.2.2.2⟩⟩
      · exact ha.elim id fun e => e.mem h.1 h.2.1
      exact hb.elim id fun e => e.mem h.1 h.2.1
    obtain ⟨H,J,ep,eq,hc⟩ := ih h.2.2.2 hg (ha.imp_left (List.mem_cons_of_mem _))
      (hb.imp_left (List.mem_cons_of_mem _))
    exact ⟨t::H,t::J,(ep.cons _).trans (.swap _ _ _),(eq.cons _).trans (.swap _ _ _),
      h.1,h.2.1,h.2.2.1,hc⟩

theorem MainCase.another (h : MainCase σ n a) (hu : ¬Balanced σ)
    (run : Runs σ.Dom (target σ) k) (hx : k.X = n.X)
    (hv : ∀ i ∈ n.X, k.port i = n.port i) (hp : k.price = n.price) :
    ∃ m, MainCase σ m a ∧ m.X = n.X ∧ m.v = k.v ∧ m.G = k.G ∧ ∀ t ∈ n.X, m.d t = k.d t := by
  have nc := nonconstant h.inst (by have := h.big; omega)
  have src : Sources σ.Dom (Input σ) k := by
    constructor
    intro j hj
    rw [hv _ (hx ▸ hj)]
    exact h.opt.src.input _ (hx ▸ hj)
  have ho : Opt σ.Dom (target σ) (Input σ) k :=
    ⟨run,src,fun t ht hs => by rw [hp]; exact h.opt.low _ ht hs⟩
  obtain ⟨m,hm,hb,pm,mx,mv,mg,mo,_,mc⟩ := ho.tidy_with nc run.holds
  have inputs := mx.trans hx
  have read : Reads σ m a := by
    intro t ht
    have eq : m.port t = n.port t := by rw [← hv _ (inputs ▸ ht),Net.port,mv];rfl
    rw [eq]
    exact h.reads _ (inputs ▸ ht)
  have eq : Equality σ m a :=
    ⟨h.inst,by have := h.big; omega,by rw [pm,hp]; exact h.price,hm,hb,read,h.lowerIH,h.rankIH⟩
  refine ⟨m,⟨eq,h.below,h.big,h.index,h.free,fun he =>
    hu (eq.balanced_of_symmetry (by have := h.big; omega) eq.index he),fun e => (hu e).elim⟩,
    inputs,mv,mg,?_⟩
  intro t ht
  have hk : t ∈ k.X := hx.symm ▸ ht
  rw [m.degree (List.mem_append_left _ (show t ∈ m.X from inputs.symm ▸ ht)),
    k.degree (List.mem_append_left _ hk),mc t hk,mg,mo]

theorem Opt.no_copy (h : Opt D s A n) (ho : ¬Fixed D s)
    (hg : g ∈ n.G) (hq : q ∈ n.U) : ¬Same D (n.port g.dst) (n.port q) := by
  intro he
  obtain ⟨H,r,hc,hs,hr,hl⟩ := h.run.chain.shorten_copy h.run.sound
    (fun e => ho (h.run.result.fixed e)) hg hq he
  exact h.no_drop ⟨{n with G := H,o := r},⟨h.run.lin.program_ports _ _,h.run.holds,h.run.wide,
    hc,hs,h.run.result.trans hr⟩,rfl,rfl,Nat.add_lt_add_left hl _⟩

namespace RepeatedAnd

variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem no_rewire (hd : Direct τ u (a i) j) (hi : i ∈ n.X) :
    ¬Op σ.Dom true (n.port q) (n.port i) (n.port g.dst) := by
  intro op
  let r : Box := ⟨g.dst,q,i,true⟩
  have hq := h.prim.input
  have neq : q ≠ i := fun e => h.face.outside hd.rel.pair.left (congrArg a e.symm)
  obtain ⟨H,J,hp,he,hc⟩ := h.opt.run.chain.retarget (r := r) h.gate rfl
    (.inl (List.mem_append_left _ hq)) (.inl (List.mem_append_left _ hi))
  let t := {n with G := H}
  have run : Runs σ.Dom (target σ) t := by
    refine ⟨h.opt.run.lin.program_ports _ _,h.opt.run.holds,h.opt.run.wide,hc,?_,h.opt.run.result⟩
    intro l hl
    rcases List.mem_cons.mp (he.mem_iff.mp hl) with rfl | hl
    · exact op
    exact h.opt.run.sound _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hl))
  have px : t.price = n.price := by simp [Net.price,Net.gates,t,he.length_eq,hp.length_eq]
  have qu := List.mem_append_left n.Y hq
  have dt : t.d q = 2 := by
    rw [← h.twice,t.degree qu,n.degree qu,show t.G = H from rfl,show t.o = n.o from rfl,
      (refs_perm he _).count_eq,(refs_perm hp _).count_eq,refs,refs]
    have ne := h.opt.different (nonconstant h.inst (by have := h.big; omega)) _ h.gate
    have : t.R = n.R := rfl
    rw [this]
    rcases h.arg with rfl | rfl <;> simp [r,neq.symm,ne,ne.symm]
  obtain ⟨m,hm,mx,mv,mg,md⟩ := h.another h.unbalanced run rfl (fun _ _ => rfl) px
  have pr : Primary σ m q (a q) p := ⟨h.inst,hm.opt,hm.basic,mx.symm ▸ hq,h.prim.real,
    by rw [Net.port,mv]; exact h.prim.same,h.prim.pivot,h.prim.odd⟩
  have hh : RepeatedAnd σ τ m a q r p b := ⟨hm,pr,(md _ hq).trans dt,mg.symm ▸
    (he.mem_iff.mpr List.mem_cons_self : r ∈ t.G),rfl,.inl rfl,h.chart,by
      rw [Net.port,mv]; exact h.fixed⟩
  exact hh.no_partner hd (mx.symm ▸ hi) (.inr rfl)

theorem no_opposite (hd : Direct τ u (a i) j) (hi : i ∈ n.X) :
    let E := fun x => σ.Dom x ∧ x (a q) = !b
    ¬(Fixed E (n.port g.dst) ∨ Same E (n.port g.dst) (n.port i)) := by
  intro E bad
  have nc := nonconstant h.inst (by have := h.big; omega)
  obtain ⟨c,hc⟩ := h.fixed
  obtain ⟨d,hq⟩ := h.prim.same.phase
  have eq (x) (hx : σ.Dom x) : xor (xor d b) (n.port q x) = xor b (x (a q)) := by
    rw [hq x hx]
    simp [coord,Bool.xor_left_comm]
  rcases bad with ⟨e,he⟩ | he
  · by_cases ec : e = c
    · apply h.opt.essential nc h.gate
      refine .inl ⟨c,fun x hx => ?_⟩
      by_cases eb : x (a q) = b
      · exact hc _ ((h.face.dom x).mpr ⟨hx,eb⟩)
      exact (he _ ⟨hx,Bool.eq_not_of_ne eb⟩).trans ec
    apply h.opt.no_copy nc h.gate (List.mem_append_left _ h.prim.input)
    refine Same.of_phase (b := xor c (xor d b)) (fun x hx => ?_)
    rw [Bool.xor_assoc,eq _ hx]
    by_cases eb : x (a q) = b
    · simp [eb,hc _ ((h.face.dom x).mpr ⟨hx,eb⟩)]
    simp [Bool.eq_not_of_ne eb,he _ ⟨hx,Bool.eq_not_of_ne eb⟩,Bool.eq_not_of_ne ec]
  obtain ⟨e,he⟩ := he.phase
  apply h.no_rewire hd hi
  refine ⟨xor d b,xor c e,Same.of_phase (b := c) (fun x hx => ?_)⟩
  rw [eq x hx]
  by_cases eb : x (a q) = b
  · simp [eb,hc _ ((h.face.dom x).mpr ⟨hx,eb⟩)]
  simp [Bool.eq_not_of_ne eb,he _ ⟨hx,Bool.eq_not_of_ne eb⟩]

end RepeatedAnd

#print axioms RepeatedAnd.no_opposite

end KnuthNet
