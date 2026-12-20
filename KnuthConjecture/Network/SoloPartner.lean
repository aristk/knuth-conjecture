import KnuthConjecture.Network.Guard

set_option autoImplicit false

/-! # The partner of an independent sign at an AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {U : List Nat} {G : Program} {o p q : Nat} {D : Domain} {g : Box} {v : Values}
  {x y z : Bits} {σ : State145} {n : Net} {a : Nat → Nat} {s : Sig}

/-- Before the unique reader, every other signal is unchanged. -/
theorem Sole.before (h : Sole G o q g) (hc : Chain U G o) (hs : Sound D v G)
    (hx : D x) (hy : D y) (hi : ∀ t ∈ U, t ≠ q → v x t = v y t)
    (hg : g ∈ G) (hp : g.reads p) (hne : p ≠ q) : v x p = v y p := by
  induction G generalizing U with
  | nil => contradiction
  | cons b G ih =>
    by_cases he : g = b
    · subst b
      exact hi p (hp.elim (fun e => e.symm ▸ hc.1) (fun e => e.symm ▸ hc.2.1)) hne
    have hn : ¬b.reads q := fun hm => he (h.only b List.mem_cons_self hm).symm
    obtain ⟨ha,hb⟩ := not_or.mp hn
    refine ih ⟨h.out,fun k hk => h.only _ (List.mem_cons_of_mem _ hk)⟩ hc.2.2.2 hs.tail ?_
      ((List.mem_cons.mp hg).resolve_left he)
    intro i hm ne
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨_,hh⟩ := Box.table hs.head
      exact hh.agree hx hy (by rw [hi _ hc.1 (Ne.symm ha),hi _ hc.2.1 (Ne.symm hb)])
    exact hi _ hm ne

theorem Lin.other_wires (h : Lin n.X n.Y n.R n.P) (hq : q ∈ n.X) (hr : q ∉ n.R.flatten)
    (hh : ∀ r ∈ n.R, parityOver r x = parityOver r y)
    (he : ∀ t ∈ n.X, t ≠ q → x t = y t) :
    ∀ t ∈ n.U, t ≠ q → x t = y t := by
  let V := n.X.erase q ++ n.Y
  have hp : n.U.Perm (q :: V) := (List.perm_cons_erase hq).append_right n.Y
  have hm (i) (hi : i ∈ n.U) (hn : i ≠ q) := (List.mem_cons.mp (hp.mem_iff.mp hi)).resolve_left hn
  have hl : Lin (n.X.erase q) n.Y n.R [] :=
    ⟨(List.nodup_cons.mp (hp.nodup_iff.mp h.names)).2,
      fun i hi => hm i (h.rows _ hi) (fun e => hr (e ▸ hi)),by simp,h.square⟩
  have hh : ∀ i ∈ V, x i = y i := by
    refine hl.unique ?_ hh
    intro i hi
    obtain ⟨hn,hi⟩ := h.inputs.mem_erase_iff.mp hi
    exact he _ hi hn
  exact fun i hi hn => hh i (hm _ hi hn)

theorem Runs.other_wires (h : Runs D s n) (hq : q ∈ n.X) (hr : q ∉ n.R.flatten)
    (hx : D x) (hy : D y) (he : ∀ t ∈ n.X, t ≠ q → n.v x t = n.v y t) :
    ∀ t ∈ n.U, t ≠ q → n.v x t = n.v y t := by
  exact h.lin.other_wires (n := n) hq hr (fun _ hm => (h.holds _ hm).eq hx hy) he

theorem Solo.forces (h : Solo σ (a q) z) (hi : Inst37 σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (ha : Reads σ n a) (hv : 4 < phi11 σ)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hg : g ∈ n.G) (hr : g.reads q)
    (hp : g.reads p) (hne : p ≠ q) (hc : g.conj = true) :
    ∃ b, (∀ x, σ.Dom x → target σ x = true → n.v x p = b) ∧
      (∀ x, σ.Dom x → n.v x p = n.v (xorDir x z) p) ∧
      ¬Fixed (fun x => σ.Dom x ∧ n.v x p = b) (target σ) := by
  have pos := List.count_pos_iff.mpr (hr.elim
    (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2) :
      q ∈ refs n.G n.o)
  rw [n.degree (List.mem_append_left _ hq)] at hd
  have sole := sole_of_count hg hr (o := n.o) (by omega)
  have old (x) (hx : σ.Dom x) := ho.run.other_wires hq (List.count_eq_zero.mp (by omega))
    hx (dom_translate hx h.shift) (by
      intro t ht hn
      have ne : a t ≠ a q := fun e => hn (ha.injective ho (nonconstant hi (by omega)) ht hq e)
      exact bxor_false145 ((ha.delta h.shift hx t ht).trans (h.rest _ (real_of_mem hi (ha _ ht).1) ne)))
  have eq (x) (hx : σ.Dom x) := sole.before ho.run.chain ho.run.sound hx
    (dom_translate hx h.shift) (old x hx) hg hp hne
  obtain ⟨c,hc'⟩ := Box.blocked_value (ho.run.sound _ hg) hc hp
  have enable (x) (hx : σ.Dom x) (he : target σ x ≠ target σ (xorDir x z)) : n.v x p = !c := by
    apply Bool.eq_not_of_ne
    intro hy
    have hh := sole.change sole ho.run.chain ho.run.sound hx (dom_translate hx h.shift) (by
      intro t ht hn
      exact .inl (Classical.byContradiction fun e => hn (old _ hx t ht e)))
      (fun e => he (ho.run.result.agree hx (dom_translate hx h.shift) e))
    exact hh (hc'.eq ⟨hx,hy⟩ ⟨dom_translate hx h.shift,(eq x hx).symm.trans hy⟩)
  refine ⟨!c,fun x hx he => enable x hx (fun e => h.exclusive hi he (e.symm.trans he)),eq,?_⟩
  obtain ⟨x,hx,hy,he⟩ := free_sensitive (inst11_of_inst37 hi) hv h.real h.shift h.flip h.rest
  have en := enable _ hx he
  exact fun hf => he (hf.eq ⟨hx,en⟩ ⟨hy,(eq x hx).symm.trans en⟩)

theorem Opt.solo_partner (ho : Opt σ.Dom (target σ) (Input σ) n)
    (hi : Inst37 σ) (hb : Basic n) (ha : Reads σ n a) (hv : 4 < phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (h : Solo σ (a q) z)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hg : g ∈ n.G) (hr : g.reads q)
    (hp : g.reads p) (hne : p ≠ q) (hc : g.conj = true) :
    p ∈ ids n.G ∧ (refs n.G n.o).count p ≤ 1 := by
  obtain ⟨b,hs,eq,hn⟩ := Solo.forces h hi ho ha hv hq hd hg hr hp hne hc
  have hm : p ∈ refs n.G n.o :=
    hp.elim (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2)
  rcases List.mem_append.mp (ho.run.chain.cover _ hm) with hu | hu
  · have nv : ¬Fixed σ.Dom (n.port p) := by
      have ht := KnuthNet.nonconstant hi (by omega)
      rcases List.mem_append.mp hu with hm | hm
      · exact ho.nonconstant ht _ hm
      exact ho.aux_varies ht hb hm
    obtain ⟨l,hl,el⟩ := ho.affine _ hu
    have hz : l z = false := by
      have hh := el.symm.agree (base σ) (dom_translate (base σ) h.shift) (eq _ (base σ))
      rw [hl.map_xor] at hh
      exact Bool.xor_right_inj.mp (hh.symm.trans (Bool.xor_false _).symm)
    obtain ⟨v,hv,hh⟩ : ∃ v, Shift σ v ∧ l v = true := by
      apply Classical.byContradiction
      intro hno
      apply nv
      apply el.fixed
      refine ⟨l σ.x0,fun x hx => bxor_false145 ?_⟩
      rw [← hl.map_xor]
      exact Bool.eq_false_iff.mpr fun e => hno ⟨_,difference_direction hx (base σ),e⟩
    obtain ⟨j,hj,hj'⟩ := hv.pivot hl hh
    obtain ⟨c,ec⟩ := el.phase
    obtain ⟨x,hx,he,ht⟩ := h.sensitive hi hk hl hj hj' hz (xor c (!b))
    have no (x) (hx : σ.Dom x) (he : l x = xor c (!b)) : target σ x = false := by
      apply Bool.eq_false_iff.mpr
      intro et
      have hh : b = xor c (l x) := (hs x hx et).symm.trans (ec _ hx)
      simp [he] at hh
    exact (ht ((no _ hx he).trans (no _ (dom_translate hx h.shift)
      (by rw [hl.map_xor,hz,Bool.xor_false,he])).symm)).elim
  exact ⟨hu,ho.factor_once hu hs hn⟩

#print axioms Opt.solo_partner

end KnuthNet
