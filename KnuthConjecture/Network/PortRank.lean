import KnuthConjecture.Network.PaidBranch

set_option autoImplicit false

/-! # Two price units per independent direction after a joint assignment

One coordinate in addition to the used inputs suffices to distinguish
all points. An invisible shift would otherwise give a period on the
original chart, and a nonzero period flips every coordinate.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {D : Domain} {s : Sig} {v : Values}
    {X Y P Q T Z : List Nat} {R S : Rows} {l : Sig}

theorem Runs.ports_price (h : Runs D s n) (hb : Basic n) :
    n.linearCost + excess (refs n.G n.o) (ids n.G) 1 = n.price + 1 := by
  have hh := count_over_names (h.chain.names h.lin.names) h.chain.cover
  have occ (i) (hi : i ∈ ids n.G) : 1 ≤ (refs n.G n.o).count i := by
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp hi
    exact List.count_pos_iff.mpr (hb.live _ hg)
  rw [List.map_append,List.sum_append,count_over_subset (show n.U.Nodup from h.lin.names),excess_count _ _ 1 occ,
    length_refs] at hh
  have len : (ids n.G).length = n.G.length := List.length_map _
  have fee := h.linear hb.normal.paid
  unfold Net.P ports at fee
  omega

theorem Routes.agree {w : Values} (h : Routes D v w P Q)
    {x y : Bits} (hx : D x) (hy : D y) (ha : ∀ i ∈ Q, w x i = w y i) :
    ∀ i ∈ P, v x i = v y i := by
  obtain ⟨f,rfl,hf⟩ := h
  intro i hi
  apply (hf i hi).agree hx hy
  cases e : f i with
  | none => rfl
  | some t => exact ha _ (List.mem_filterMap.mpr ⟨i,hi,e⟩)

def Sufficient (τ : State145) (v : Values) (P : List Nat) : Prop :=
  ∃ t, BoolLinearForm t ∧ ∀ z, Shift τ z → t z = false →
    (∀ i ∈ P, v τ.x0 i = v (xorDir τ.x0 z) i) → z = fun _ => false

theorem Grant.sufficient_at {t : Nat} (h : Grant σ n l) (hi : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hs : ∀ x, τ.Dom x → σ.Dom x)
    (ht : t ∈ σ.S) : ∀ z, Shift τ z → z t = false →
      (∀ i ∈ n.P, n.v τ.x0 i = n.v (xorDir τ.x0 z) i) → z = fun _ => false := by
  intro z hz h0 he
  have hz' := hz.lift hs
  have hx := hs _ (base τ)
  have hy := hs _ (dom_translate (base τ) hz)
  have per (w) (hw : σ.Dom w) : target σ w = target σ (xorDir w z) := by
    have hu := dom_translate hw hz'
    have hc : Chain n.P n.G n.o := h.run.chain.change
      (fun _ hm hmem => mem_ports.mpr ⟨hm,hmem⟩)
      (fun _ e => h.run.chain.sep (mem_ports.mp e).2)
    apply h.run.result.agree hw hu
    apply hc.agree h.run.sound hw hu
    intro i hi'
    obtain ⟨f,hf,hs'⟩ := h.affine i (mem_ports.mp hi').2
    have hne := hs'.symm.agree hx hy (he _ hi')
    rw [hf.map_xor] at hne
    have hg : f z = false := by cases h' : f z <;> simp [h'] at hne ⊢
    exact hs'.agree hw hu (by rw [hf.map_xor,hg,Bool.xor_false])
  apply Classical.byContradiction
  intro hn
  have := (period_all hi hk hz' hn per).2 _ ht
  simp [h0] at this

theorem Grant.sufficient (h : Grant σ n l) (hi : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hs : ∀ x, τ.Dom x → σ.Dom x) : Sufficient τ n.v n.P := by
  have hl := nodup_length_le145 _ _ hi.normal.chart.nodup hi.normal.pivotsSub
  have := hi.noAux
  unfold aux145 at this
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (show 0 < σ.S.length by omega)
  exact ⟨coord t,coordinateEvaluation_boolLinear _,h.sufficient_at hi hk hs ht⟩

theorem Move.rank_price (h : Move τ.Dom v X Y R P T Z S Q)
    (hi : Inst11 τ) (ha : ∀ i ∈ X, Affine τ.Dom (wire v i)) (hp : Sufficient τ v P) :
    2 * τ.Fp.length ≤ cost T Z S Q + 2 := by
  classical
  obtain ⟨U,sub,lin,hu,fee⟩ := h.lin.just_used
  have hm : Move τ.Dom v X Y R P U Z S Q :=
    ⟨lin,h.holds,fun _ e => h.inputs _ (sub.subset e),h.names,h.route⟩
  have hlen := sub.length_le
  obtain ⟨t,ht,hp⟩ := hp
  let f (i) := if hi : i ∈ X then Classical.choose (ha i hi) else t
  have spec (i) (e : i ∈ X) : BoolLinearForm (f i) ∧ Same τ.Dom (wire v i) (f i) := by
    simp only [f,dite_eq_left e]
    exact Classical.choose_spec (ha _ e)
  have dim := length_of_forms hi (t :: U.map f) (by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact (spec _ (hm.inputs _ hj)).1) (by
      intro z hz he
      apply hp _ hz (he _ List.mem_cons_self)
      have hx := base τ
      have hy := dom_translate hx hz
      apply hm.route.agree hx hy
      intro i e
      apply hm.lin.agree hm.holds hx hy _ i (hm.lin.ports _ e)
      intro j hj
      obtain ⟨hl,hs⟩ := spec _ (hm.inputs _ hj)
      exact hs.agree hx hy (by rw [hl.map_xor,he _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hj)),
        Bool.xor_false]))
  rw [List.length_cons,List.length_map] at dim
  have le : U.length ≤ excess (S.flatten ++ Q) U 0 := by
    have hc := excess_count (S.flatten ++ Q) U 1
      (fun i e => List.count_pos_iff.mpr (hu i e))
    simp only [excess,Nat.sub_zero]
    omega
  unfold cost charge at fee ⊢
  omega

theorem Grant.limit_rank (h : Grant σ n l) (hi : Inst37 σ)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hb : Basic n)
    (hp : (n.price : Int) + 9 ≤ phi11 σ) (hs : Sub σ τ)
    (hm : Move τ.Dom n.v n.X n.Y n.R n.P T Z S Q)
    (hc : bill σ τ + cost T Z S Q ≤ n.linearCost + 1) :
    10 < phi11 τ := by
  have hh := hm.rank_price hs.inst (fun i he => ((h.sub hs).inputs _ he).affine h.linear)
    (h.sufficient hi hk hs.dom)
  have := h.run.ports_price hb
  have := phi_le hs.inst
  have := phi_even11 τ
  unfold bill at hc
  omega

variable {a : Nat → Nat} {q : Nat}

theorem Extra.step (h : Extra σ n a q l)
    (ht : Step σ τ n.v n.X n.Y n.R n.P T Z S Q 1)
    (hd : τ.Fp.length < σ.Fp.length) :
    bill σ τ + cost T Z S Q = n.linearCost + 1 ∧
      ∃ m f, Rebuilt τ.Dom (target τ) n m f ∧ m.X = T ∧ bonus f n.G n.o = 0 ∧
        (m.price : Int) + bill σ τ = n.price + 1 ∧ Opt τ.Dom (target τ) (Allowed τ l) m := by
  have hc : bill σ τ + cost T Z S Q ≤ n.linearCost + 1 := by
    have := ht.toll.price
    unfold Net.linearCost
    omega
  have hp := h.grant.limit_rank h.inst (by have := h.index; omega) h.basic h.bad ht.sub ht.move hc
  obtain ⟨m,f,hm,hx,he⟩ := (h.grant.sub ht.sub).run.move h.basic (varies_large ht.sub.inst hp) ht.move
  have hm' := (h.grant.sub ht.sub).rebuilt hm
  have hh := h.limit hm' hp hd
  refine ⟨by omega,m,f,hm,hx,by omega,by omega,hm'.run,hm'.sources,?_⟩
  intro k hk hs
  have grant : Grant τ k l := by
    refine ⟨ht.sub.inst,hk,h.linear,fun i hi => ?_⟩
    obtain ⟨t,ha,hs⟩ := hs.input _ hi
    exact ha.imp (Same.atom hs) (Same.trans hs)
  have := h.limit grant hp hd
  omega

theorem Extra.no_step (h : Extra σ n a q l)
    (ht : Step σ τ n.v n.X n.Y n.R n.P T Z S Q 0)
    (hd : τ.Fp.length < σ.Fp.length) : False := by
  have := (h.step (ht.mono (by decide)) hd).1
  have := ht.toll.price
  unfold Net.linearCost at *
  omega

#print axioms Move.rank_price
#print axioms Extra.step



end KnuthNet
