import KnuthConjecture.Network.PaidCut

set_option autoImplicit false

/-! # Index at least five with a paid input -/

namespace KnuthNet.Extra

open KnuthMatrix KnuthChart

variable {σ : State145} {n m : Net} {a : Nat → Nat} {q i j : Nat} {l : Sig}
    {g : Box} (h : Extra σ n a q l)
include h

theorem program : n.G ≠ [] := by
  intro hg
  have hc := h.opt.run.chain
  rw [hg] at hc
  obtain ⟨f,hf,he⟩ := h.grant.affine n.o hc
  exact h.no_affine ⟨f,hf,h.opt.run.result.trans he⟩

theorem transfer (ho : Opt σ.Dom (target σ) (Allowed σ l) m)
    (hb : Basic m) (hx : m.X = n.X) (hp : m.price = n.price)
    (hv : ∀ i ∈ n.X, m.port i = n.port i) : Extra σ m a q l := by
  refine ⟨h.inst,h.lower,h.below,h.earlier,hp.symm ▸ h.bad,ho,hb,h.linear,hx.symm ▸ h.input,
    by rw [hv q h.input];exact h.value,h.outside,?_⟩
  intro i hi
  rw [hx] at hi
  rw [hv i (List.mem_of_mem_erase hi)]
  exact h.reads _ hi

theorem no_cherry (hd : n.X.length = σ.Fp.length)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j) (di : n.d i = 1) (dj : n.d j = 1)
    (hg : g ∈ n.G) (gi : g.reads i) (gj : g.reads j) : False := by
  have hc : g.conj = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    by_cases eq : i = q
    · exact h.no_pair ((List.mem_erase_of_ne (show j ≠ q from eq ▸ ne.symm)).mpr hj)
        hi ne.symm di hg ht gj gi
    exact h.no_pair ((List.mem_erase_of_ne eq).mpr hi) hj ne dj hg ht gi gj
  obtain ⟨m,hr,_,hjoin⟩ := h.opt.run.join h.basic hi hj ne di dj hg gi gj
  have sub : [i,j] ⊆ n.X := by simp [List.cons_subset,hi,hj]
  have len := length_omit_sub sub (by simp [ne]) h.opt.run.lin.inputs
  have := h.large
  have := phi_le h.grant.inst
  simp only [List.length_cons,List.length_nil] at len
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos
    (show 0 < ((omitNames [i,j] n.X).erase q).length by rw [List.length_erase];split <;> omega)
  have nd : (omitNames [i,j] n.X).Nodup := h.opt.run.lin.inputs.sublist List.filter_sublist
  obtain ⟨nt,ht⟩ := nd.mem_erase_iff.mp ht
  obtain ⟨htx,_⟩ := mem_omit.mp ht
  obtain ⟨htr,htv⟩ := h.reads t ((List.mem_erase_of_ne nt).mpr htx)
  have aff (w) (hw : w ∈ m.X) : Affine σ.Dom (m.port w) := by
    rw [hjoin.inputs] at hw
    rw [Net.port,hjoin.val]
    rcases List.mem_cons.mp hw with rfl | hw
    · have hgu (x) (_ : g.reads x) (hmem : x ∈ n.X) := h.grant.affine x
        (List.mem_append_left n.Y hmem)
      have ag : Affine σ.Dom (fun x => xor (n.v x g.a) (n.v x g.b)) := by
        rcases Box.ports gi gj ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (hgu _ gi hi).xor (hgu _ gj hj)
        exact (hgu _ gj hj).xor (hgu _ gi hi)
      obtain ⟨s,hs,eq⟩ := ag
      have op := h.opt.run.sound g hg
      rw [Box.ok,hc] at op
      exact ⟨s,hs,Same.trans op eq⟩
    exact h.grant.affine _ (List.mem_append_left _ (mem_omit.mp hw).1)
  have hl := hr.affine_length h.inst (by have := h.index; omega) aff htr
    (hjoin.inputs.symm ▸ List.mem_cons_of_mem _ ht)
    (by rw [Net.port,hjoin.val];exact htv)
  rw [hjoin.inputs,List.length_cons] at hl
  omega

theorem index_five : σ.Re.length + 5 ≤ 2 * σ.Fp.length := by
  apply Classical.byContradiction
  intro hn
  have hp := h.budget
  rw [phi11,h.inst.noAux] at hp
  have := h.length
  have hd : n.X.length = σ.Fp.length := by omega
  have hz : n.surplus = 0 := by omega
  obtain ⟨m,ho,hb,hx,hy,_,hprice,hv,he⟩ := h.opt.ordinary h.basic
    (h.opt.no_pair h.varies h.basic.normal) (by omega)
  have hm := h.transfer ho hb hx hprice hv
  obtain ⟨g,G,hg⟩ := List.exists_cons_of_ne_nil hm.program
  have ch := ho.run.chain
  rw [Net.U,hy,List.append_nil,hg] at ch
  have single (i) (hi : i ∈ m.X) : m.d i = 1 := by
    rw [hx] at hi
    have := h.opt.run.input_bound h.basic hi
    have hd : 0 < n.d i := List.count_pos_iff.mpr (h.basic.used _ hi)
    rw [he i hi]
    omega
  have mem : g ∈ m.G := hg.symm ▸ List.mem_cons_self
  exact hm.no_cherry ((congrArg List.length hx).trans hd) ch.1 ch.2.1 (ho.different h.varies _ mem)
    (single _ ch.1) (single _ ch.2.1) mem (.inl rfl) (.inr rfl)

theorem big : 20 ≤ phi11 σ := by
  have := h.index_five
  have hl := nodup_length_le145 _ _ h.inst.normal.chart.nodup h.inst.normal.pivotsSub
  have := h.inst.noAux
  unfold phi11 aux145 at *
  omega

#print axioms index_five
#print axioms big

end KnuthNet.Extra
