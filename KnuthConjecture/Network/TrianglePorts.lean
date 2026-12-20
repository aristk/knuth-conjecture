import KnuthConjecture.Network.DirectHit

set_option autoImplicit false

/-! # The common gate of a direct triangle

Fix the first sign to the transmitting phase and the second to the
blocking phase. The task left outside the triangle is the same as
if both signs had been fixed to the blocking phase. -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {W : List Nat}
  {i j u : Nat} {g : Box} {f : Wiring} {D : Domain} {s : Sig}

theorem Fit.remove_partner (h : Fit σ n) (hl : Live n.G n.o)
    (ht : ¬Fixed σ.Dom (target σ)) (hg : g ∈ n.G) (hf : Fixed σ.Dom (n.port g.dst))
    (hx : i ∈ n.X) (hd : n.d i = 1) (he : g.reads i)
    (hp : g.reads j) (hi : j ∈ ids n.G) (hj : (refs n.G n.o).count j ≤ 1) :
    ∃ m, Fit σ m ∧ m.price + 4 ≤ n.price := by
  obtain ⟨t,ht,le,_,_,hu⟩ := h.remove_lone hl ht hg hf hx hd he
  obtain ⟨ha,hb⟩ := hu j hp hj
  obtain ⟨k,hk,hx,hv,lt⟩ := ht.run.dead (by
    intro live
    obtain ⟨b,hb,eq⟩ := mem_ids.mp (hb hi)
    exact ha (eq ▸ live b hb))
  exact ⟨_,⟨ht.inst,hk,by rw [hx,hv]; exact ht.atoms⟩,by
    unfold Net.price at *
    rw [hx]
    omega⟩

theorem InputTrace.image (h : InputTrace D s n m [i] f)
    (hr : Chain n.U n.G n.o) (hd : ∀ g ∈ n.G, g.a ≠ g.b) (hb : bonus f n.G n.o = 0)
    (hg : g ∈ n.G) (hn : ¬g.reads i) :
    ∃ x y, f g.a = some x ∧ f g.b = some y ∧ {g with a := x, b := y} ∈ m.G := by
  have no := hr.no_mark h.action hd (fun g hg => Bool.eq_false_iff.mpr fun e => by
    have := bonus.block hg e n.o; omega)
    (q := i) (fun _ hu he => List.mem_singleton.mp ((h.marks _ hu).mp he))
  have keep (t) (ht : t ∈ refs n.G n.o) (ne : i ≠ t) : ∃ r, f t = some r := by
    cases e : f t with
    | some r => exact ⟨_,rfl⟩
    | none =>
      rcases List.mem_append.mp (hr.cover _ ht) with hh | hh
      · exact (ne (List.mem_singleton.mp ((h.marks _ hh).mp e)).symm).elim
      exact (no t hh e).elim
  obtain ⟨ha,hb⟩ := box_refs hg n.o
  obtain ⟨x,ex⟩ := keep _ ha (not_or.mp hn).1
  obtain ⟨y,ey⟩ := keep _ hb (not_or.mp hn).2
  rw [h.prog]
  exact ⟨_,_,ex,ey,List.mem_filterMap.mpr ⟨g,hg,by simp [Box.image,ex,ey]⟩⟩

theorem InputTrace.keep_box (h : InputTrace D s n m [i] f)
    (hr : Chain n.U n.G n.o) (hd : ∀ g ∈ n.G, g.a ≠ g.b) (hb : bonus f n.G n.o = 0)
    (hj : j ∈ m.X) (hg : g ∈ n.G) (hs : g.reads j) (hn : ¬g.reads i) :
    ∃ k ∈ m.G, k.conj = g.conj ∧ k.reads j ∧ k.dst = g.dst := by
  obtain ⟨x,y,ex,ey,hg'⟩ := h.image hr hd hb hg hn
  refine ⟨{g with a := x, b := y},hg',rfl,?_,rfl⟩
  have eq := h.identity _ hj
  rcases hs with rfl | rfl
  · exact .inl (Option.some.inj (eq.symm.trans ex))
  exact .inr (Option.some.inj (eq.symm.trans ey))

namespace DirectRead

variable (h : DirectRead σ n a W u i j)
include h

theorem transmits (hg : g ∈ n.G) (hr : g.reads i) :
    ¬Fixed (fun x => σ.Dom x ∧ signBit σ x (a i) = triple σ u (a i) (a j)) (n.port g.dst) := by
  have hp := h.big
  obtain ⟨τ,hs⟩ := h.direct.slice h.inst (by omega) h.perm (triple σ u (a i) (a j))
  obtain ⟨m,f,proj,_,_,he⟩ := h.transfer hs
  have diff := h.opt.different (nonconstant h.inst (by omega))
  have ha : Apart [i] n.G := by
    intro k hk hm hn
    exact diff _ hk ((List.mem_singleton.mp hm).trans (List.mem_singleton.mp hn).symm)
  have no := proj.no_fix h.fit.run.chain ha he (List.mem_append_left _ h.left) hg hr List.mem_cons_self
  exact fun hf => no (hf.restrict (fun _ hx => (hs.dom _).mp hx))

theorem blocks (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads i) :
    Fixed (fun x => σ.Dom x ∧ signBit σ x (a i) = !triple σ u (a i) (a j)) (n.port g.dst) := by
  obtain ⟨b,hb⟩ := Box.blocked_value (h.fit.run.sound _ hg) hc hr
  obtain ⟨c,hc⟩ := (h.reads i h.left).2.phase
  have hs' (x) (hx : σ.Dom x) : n.v x i = xor (xor c (σ.sign (a i))) (signBit σ x (a i)) := by
    change n.port i x = _
    rw [hc _ hx]
    simp [coord,signBit,xorDir]
  have ne : xor (xor c (σ.sign (a i))) (triple σ u (a i) (a j)) ≠ b := by
    intro e
    apply h.transmits hg hr
    apply hb.restrict
    rintro x ⟨hx,hv⟩
    exact ⟨hx,by rw [hs' _ hx,hv,e]⟩
  apply hb.restrict
  rintro x ⟨hx,eq⟩
  refine ⟨hx,?_⟩
  rw [hs' _ hx,eq,Bool.xor_not]
  exact (Bool.not_eq_eq_eq_not.mpr (Bool.eq_not_of_ne ne))

theorem adjacent (ih : Below BalanceStep σ) (hp : 20 ≤ phi11 σ)
    (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads j) : g.reads i := by
  apply Classical.byContradiction
  intro hn
  have dj := h.swap.once
  have no : ¬Contact n i j := by
    have pos := List.count_pos_iff.mpr (hr.elim
      (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2) :
        j ∈ refs n.G n.o)
    rw [n.degree (List.mem_append_left _ h.right)] at dj
    rintro (⟨r,hm,_,_,hj⟩ | ⟨k,hk,hi,hj⟩)
    · exact List.count_eq_zero.mp (show n.R.flatten.count j = 0 by omega)
        (List.mem_flatten.mpr ⟨_,hm,hj⟩)
    exact hn ((sole_of_count hg hr (o := n.o) (by omega)).only _ hk hj ▸ hi)
  obtain ⟨τ,hs⟩ := h.direct.slice h.inst (by omega) h.perm (triple σ u (a i) (a j))
  obtain ⟨ρ,he⟩ := hs.exterior h.inst (by omega) h.direct.rel h.perm
  have sub (x) (hx : ρ.Dom x) := he.inside hs hx
  obtain ⟨m,f,proj,ho,hv,zero⟩ := h.transfer hs
  have diff := h.opt.different (nonconstant h.inst (by omega))
  have hj : j ∈ m.X := by
    rw [proj.inputs]
    exact mem_omit.mpr ⟨h.right,by simp [Ne.symm h.ne]⟩
  have hd := proj.degree_le h.fit.run.chain h.basic diff zero hj no
  obtain ⟨k,hk,hc',hr',eq⟩ := proj.keep_box h.fit.run.chain diff zero hj hg hr hn
  have hv' := hs.price
  have ht := nonconstant hs.clean (by omega)
  obtain ⟨t,ot,hb,pt,xt,vt,gt,rt,_,count⟩ := ho.tidy_with ht ho.run.holds
  have hj' : j ∈ t.X := xt.symm ▸ hj
  have hk' : k ∈ t.G := gt.symm ▸ hk
  have hw := vt.trans proj.val
  have hx := xt.trans proj.inputs
  have read := h.reads_after hs hx hw
  have dt : t.d j = 1 := by
    have pos : 0 < t.d j := List.count_pos_iff.mpr (hb.used _ hj')
    have eq : t.d j = m.d j := by
      rw [t.degree (List.mem_append_left _ hj'),m.degree (List.mem_append_left _ hj),count _ hj,gt,rt]
    omega
  obtain ⟨p,hp',ne⟩ := hr'.other (ot.different ht _ hk')
  obtain ⟨z,hz⟩ := hs.solo
  obtain ⟨mem,priv⟩ := ot.solo_partner hs.clean hb read (by omega)
    (h.index_slice hs) hz hj' dt hk' hr' hp' ne (hc'.trans hc)
  have fixed : Fixed ρ.Dom (t.port k.dst) := by
    rw [Net.port,hw,eq]
    have block := h.swap.blocks hg hc hr
    rw [triple_swap σ u (a j) (a i)] at block
    exact block.restrict (fun _ hx => ⟨he.view.sub _ hx,((he.dom _).mp hx).2.2⟩)
  have fit : Fit ρ t := by
    refine ⟨inst11_of_inst37 he.clean,(ot.run.restrict sub).target
      (Same.of_eq (fun x hx => (he.answer x hx).trans
        (hs.answer h.inst h.direct.rel h.perm (sub x hx)).symm)),?_⟩
    intro l hl
    have hmem := mem_omit.mp (hx ▸ hl)
    apply atom_iff.mpr
    by_cases e : l = j
    · subst l
      left
      apply ((read _ hl).2.restrict sub).fixed
      refine ⟨(coord (a j)) ρ.x0,fun x he' => (signBit_eq σ (a j)).mp ?_⟩
      rw [((he.dom _).mp he').2.2,((he.dom _).mp (base ρ)).2.2]
    exact .inr ⟨a l,he.clean.normal.realSub _ (by
      rw [he.real]
      exact h.outside _ hmem.1 (by simpa using hmem.2) e), (read _ hl).2.restrict sub⟩
  have := he.price
  obtain ⟨w,fw,pw⟩ := fit.remove_partner hb.live (nonconstant he.clean (by omega))
    hk' fixed hj' dt hr' hp' mem priv
  have := h.strict ih hp hs he w fw
  have := h.price
  omega

theorem shared (ih : Below BalanceStep σ) (hp : 20 ≤ phi11 σ) :
    ∃ g ∈ n.G, g.conj = true ∧ g.reads i ∧ g.reads j := by
  obtain ⟨g,hg,hc,hr⟩ := h.swap.and_input ih hp
  exact ⟨_,hg,hc,h.adjacent ih hp hg hc hr,hr⟩

end DirectRead

#print axioms DirectRead.shared

end KnuthNet
