import KnuthConjecture.Network.LinearPort

set_option autoImplicit false

/-! # Exact prices for ordinary primaries with one paid input -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
  {l : Sig} {b : Bool} {g : Box} {f : Wiring}

theorem Grant.rebuilt (h : Grant σ n l) (hr : Rebuilt σ.Dom (target σ) n m f) :
    Grant σ m l := h.keep hr.run (fun _ e => hr.inputs _ e) (by intro i _; rw [Net.port,hr.val]; rfl)

namespace Extra

variable (h : Extra σ n a q l)
include h

theorem limit (ht : Grant τ m l) (hp : 10 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) :
    (n.price : Int) < m.price + bill σ τ := by
  have := h.earlier.paid_bound ht (ht.inst.accepts hp) (by omega) hd
  have := h.bad
  unfold bill
  omega

theorem primary (hi : i ∈ n.X.erase q) : a i ∈ σ.S :=
  h.inst.normal.realSub _ (h.reads _ hi).1

theorem four_lower (hi : i ∈ n.X.erase q)
    (hp : p ∈ σ.Fp) (ho : σ.dir p (a i) = true) (b) :
    4 ≤ cost11 σ (input11 (a i)) p b := by
  have hv := h.large
  have hs : Sub σ (cut11 σ (input11 (a i)) p b) := X11.netCutSub h.grant.inst (coordinateEvaluation_boolLinear _) hp ho b
  have ht := h.grant.sub hs
  have hdim := cut_dim11 (input11 (a i)) hp b
  have hmem := List.mem_of_mem_erase hi
  have fixed : Fixed (cut11 σ (input11 (a i)) p b).Dom (n.port i) :=
    ((h.reads i hi).2.restrict hs.dom).fixed
      ⟨b,fun x hx => ((cut_dom11 h.grant.inst (coordinateEvaluation_boolLinear _) hp ho b x).mp hx).2⟩
  have he := cost_even11 σ (input11 (a i)) p b
  apply Int.le_of_not_gt
  intro hn
  unfold cost11 at hn he
  obtain ⟨m,_,hr,_,fee⟩ := ht.run.fix_input h.basic (varies_large ht.inst (by omega)) hmem fixed
  have := h.limit (ht.rebuilt hr) (by omega) (by omega)
  have := List.count_pos_iff.mpr (h.basic.used _ hmem)
  change 0 < n.d i at this
  unfold bill at *
  omega

theorem four (hi : i ∈ n.X.erase q)
    (hp : p ∈ σ.Fp) (ho : σ.dir p (a i) = true) (b) :
    cost11 σ (input11 (a i)) p b = 4 := by
  have := h.four_lower hi hp ho b
  have := h.four_lower hi hp ho (!b)
  have hc := cost_input11 h.grant.inst (h.primary hi) hp ho b
  rw [ite_eq_left (h.reads _ hi).1] at hc
  omega

theorem trace (hi : i ∈ n.X.erase q)
    (hp : p ∈ σ.Fp) (ho : σ.dir p (a i) = true) (b) :
    let τ := cut11 σ (input11 (a i)) p b
    ∃ m f, InputTrace τ.Dom (target τ) n m [i] f ∧ n.d i + bonus f n.G n.o ≤ 2 := by
  intro τ
  have hv := h.large
  have hc : phi11 σ - phi11 τ = 4 := h.four hi hp ho b
  have hs : Sub σ τ := X11.netCutSub h.grant.inst (coordinateEvaluation_boolLinear _) hp ho b
  have ht := h.grant.sub hs
  have hdim : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  have hmem := List.mem_of_mem_erase hi
  have fixed : Fixed τ.Dom (n.port i) := ((h.reads i hi).2.restrict hs.dom).fixed
    ⟨b,fun x hx => ((cut_dom11 h.grant.inst (coordinateEvaluation_boolLinear _) hp ho b x).mp hx).2⟩
  obtain ⟨m,f,tr⟩ := ht.run.trace_inputs h.basic.live (varies_large ht.inst (by omega))
    (M := [i]) (by simp [hmem]) (by simp) (by simpa) (fun _ hu => (single_width h.basic i _ hu).1)
  have gh := ht.keep tr.run (by rw [tr.inputs];exact List.filter_sublist.subset)
    (by intro t _; rw [Net.port,tr.val];rfl)
  have he := h.limit gh (by omega) (by omega)
  have hh := tr.price
  simp at hh
  unfold bill at he
  exact ⟨m,f,tr,by omega⟩

theorem degree (hi : i ∈ n.X.erase q) : 1 ≤ n.d i ∧ n.d i ≤ 2 := by
  obtain ⟨p,hp,ho⟩ := h.inst.normal.nonzero _ (h.primary hi)
  obtain ⟨_,_,_,he⟩ := h.trace hi hp ho false
  exact ⟨List.count_pos_iff.mpr (h.basic.used _ (List.mem_of_mem_erase hi)),by omega⟩

theorem single (hi : i ∈ n.X.erase q) (hg : g ∈ n.G) (hc : g.conj = true)
    (hr : g.reads i) : n.d i = 1 := by
  obtain ⟨p,hp,ho⟩ := h.inst.normal.nonzero _ (h.primary hi)
  obtain ⟨b,hb⟩ := h.opt.run.blocking_cut h.grant.inst (coordinateEvaluation_boolLinear _)
    (h.reads i hi).2 hp ho hg hc hr
  obtain ⟨m,f,tr,he⟩ := h.trace hi hp ho b
  have hmem := List.mem_of_mem_erase hi
  have hiu : i ∈ n.U := List.mem_append_left _ hmem
  have fix := tr.force g hg (hr.marked ((tr.marks i hiu).mpr (by simp))) hb
  have h1 := (h.degree hi).1
  obtain ⟨bl,_,_⟩ := h.opt.solo_block h.varies hiu tr.action (by
    intro k hk;rw [tr.marks _ hk];simp) (by omega) hg fix
  have := bonus.block hg bl n.o
  omega

theorem no_pair (hi : i ∈ n.X.erase q) (hj : j ∈ n.X)
    (ne : i ≠ j) (dj : n.d j = 1) (hg : g ∈ n.G) (hc : g.conj = true)
    (gi : g.reads i) (gj : g.reads j) : False := by
  obtain ⟨p,hp,ho⟩ := h.inst.normal.nonzero _ (h.primary hi)
  obtain ⟨b,hb⟩ := h.opt.run.blocking_cut h.grant.inst (coordinateEvaluation_boolLinear _)
    (h.reads i hi).2 hp ho hg hc gi
  obtain ⟨m,hr,hm,hj'⟩ := h.opt.run.join h.basic (List.mem_of_mem_erase hi) hj ne
    (h.single hi hg hc gi) dj hg gi gj
  let τ := cut11 σ (input11 (a i)) p b
  have hv := h.large
  have hc' : phi11 σ - phi11 τ = 4 := h.four hi hp ho b
  have hs : Sub σ τ := X11.netCutSub h.grant.inst (coordinateEvaluation_boolLinear _) hp ho b
  have hdim : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp b
  have ht := h.grant.sub hs
  have hmem : g.dst ∈ m.X := hj'.inputs.symm ▸ List.mem_cons_self
  have run := (hr.restrict hs.dom).target (sub_target h.grant.inst hs)
  obtain ⟨k,_,pr,hx,fee⟩ := run.fix_input hm (varies_large hs.inst (by omega)) hmem
    (by rw [Net.port,hj'.val];exact hb)
  have gh := ht.keep pr.run (by
    rw [hx,hj'.inputs,List.erase_cons_head]
    exact List.filter_sublist.subset) (by intro t _;rw [Net.port,pr.val,hj'.val];rfl)
  have hh := h.limit gh (by omega) (by omega)
  have hd : 1 ≤ m.d g.dst := List.count_pos_iff.mpr (hm.used _ hmem)
  have := hj'.price
  unfold bill at hh
  omega

#print axioms degree
#print axioms single
#print axioms no_pair

end Extra
end KnuthNet
