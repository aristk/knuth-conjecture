import KnuthConjecture.Network.ParityPrice

set_option autoImplicit false

/-! # Eliminating the paid input by an invertible exchange -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q i j p : Nat} {l t : Sig}
    {g : Box} {I J : Rows}

def Exchangeable (n : Net) (q i : Nat) : Prop :=
  ∃ Z, n.U.Perm ((i :: n.X.erase q) ++ Z) ∧ Square Z n.R

theorem Runs.exchangeable {D : Domain} {s : Sig} (hr : Runs D s n)
    (hq : q ∈ n.X) (hi : i ∈ n.Y) (hs : Isolates n.Y I i)
    (hp : n.R.Perm (I ++ J)) (hu : parityOver I.flatten (unitDir q) = true) :
    Exchangeable n q i := by
  refine ⟨_,?_,hr.lin.square.swap_col hi (hr.lin.avoid hq) hs hp hu⟩
  apply List.Perm.trans (((List.perm_cons_erase hi).append_left n.X).trans List.perm_middle)
  exact ((List.perm_cons_erase hq).append_right _ |>.trans List.perm_middle.symm).cons _

namespace Extra

variable (h : Extra σ n a q l)
include h

theorem exchange (hs : Sub σ τ) (hv : 10 < phi11 τ)
    (he : Exchangeable n q i) (hf : Fixed τ.Dom (n.port i)) :
    ∃ m f, Fit τ m ∧ m.price + 1 + n.d i + bonus f n.G n.o ≤ n.price ∧ Action f n.G ∧
      (∀ j ∈ n.U, f j = none ↔ j = i) ∧ Forced τ.Dom n.v f n.G := by
  obtain ⟨Z,hp,hz⟩ := he
  let k := {n with X := i :: n.X.erase q, Y := Z}
  have hr := (h.grant.sub hs).run
  have hk : Runs τ.Dom (target τ) k :=
    ⟨⟨hp.nodup_iff.mp hr.lin.names,fun _ e => hp.mem_iff.mp (hr.lin.rows _ e),
      fun _ e => (mem_ports.mp e).2,hz⟩,hr.holds,hr.wide,
      hr.chain.change (fun _ _ he => hp.mem_iff.mp he)
        (fun _ he => hr.chain.sep (hp.mem_iff.mpr he)),hr.sound,hr.result⟩
  have hik : i ∈ k.X := List.mem_cons_self
  obtain ⟨m,f,tr⟩ := hk.trace_inputs h.basic.live (varies_large hs.inst hv)
    (M := [i]) (by simp [hik]) (by simp) (by simpa) (fun _ hu => (single_width h.basic i _ hu).1)
  have hki : i ∈ k.U := List.mem_append_left _ hik
  have d : k.d i = n.d i := by rw [k.degree hki,n.degree (hp.mem_iff.mpr hki)]
  have v : k.price = n.price := by
    have := List.length_pos_of_mem h.input
    simp only [Net.price,k,List.length_cons,List.length_erase_of_mem h.input]
    change n.gates + _ = _
    omega
  refine ⟨m,f,⟨hs.inst,tr.run,?_⟩,?_,tr.action,fun j hj => by
    rw [tr.marks j (hp.mem_iff.mp hj),List.mem_singleton],tr.force⟩
  · intro j hj
    rw [tr.inputs] at hj
    obtain ⟨hj,ne⟩ := mem_omit.mp hj
    have hm : j ∈ n.X.erase q := (List.mem_cons.mp hj).resolve_left (by simpa using ne)
    rw [tr.val]
    exact hs.atoms _ (atom_iff.mpr (.inr ⟨_,h.primary hm,(h.reads _ hm).2⟩))
  · have := tr.price
    rw [v] at this
    simpa [d,k] using this

theorem no_release (hl : BoolLinearForm t) (hp : p ∈ σ.Fp) (ho : t (σ.dir p) = true)
    (b : Bool) (hc : cost11 σ t p b ≤ 6)
    (hm : ∀ d, cost11 σ t p d ≤ 6 → ∃ m, Fit (cut11 σ t p d) m ∧ m.price + 2 ≤ n.price)
    {k : Net} (hk : Fit (cut11 σ t p b) k)
    (hv : (k.price : Int) + cost11 σ t p b ≤ n.price + 2) : False := by
  have hd := cut_dim11 t hp b
  have hbig := h.big
  have bad := h.bad
  have hab := cost_avg11 h.grant.inst t hp b
  unfold cost11 at hc hv
  have hv' : phi11 (cut11 σ t p b) ≤ 14 := by
    apply Classical.byContradiction
    intro ht
    have := h.below.large hk (by omega) (by omega)
    omega
  have eq : phi11 σ = 20 := by omega
  have hi := h.index_five
  have aux := h.inst.noAux
  have hb := nodup_length_le145 _ _ h.inst.normal.chart.nodup h.inst.normal.pivotsSub
  have hf : σ.Fp.length = 5 ∧ σ.Re.length = 5 := by unfold phi11 aux145 at eq aux; omega
  have he : Same σ.Dom t (parityOver σ.Re) := by
    apply Classical.byContradiction
    intro hn
    have safe : SafeCut σ t := .inr ⟨hf.1,hf.2,hn⟩
    have hh := safe.bound h.inst hbig h.below hk (by omega) hc (by
      intro i hi'
      have hn := (mem_reps145 (sect145 σ t p b) i).mp (hk.inst.pre.realSub i hi')
      exact real_of_mem h.inst ((mem_nz145 _ i).mp hn.1).1)
      (fun hh => (show Affine σ.Dom (parityOver σ.Re) from ⟨_,parityOver_boolLinear _,Same.refl _ _⟩).on_half hl h.grant.inst hp ho hh)
    omega
  obtain ⟨d,hd'⟩ := Five.parity_bound h.inst hf.2 hf.1 hl hp ho he
  have he' : cost11 σ t p d ≤ 6 := by
    cases b <;> cases d <;> unfold cost11 at * <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  obtain ⟨m,fit,lo⟩ := hm d he'
  unfold cost11 at he'
  have := hd' _ fit (by omega)
  omega

theorem exchange_limit (hi : i ∈ n.U) (he : Exchangeable n q i)
    (hl : BoolLinearForm t) (hs : Same σ.Dom (n.port i) t)
    (hp : p ∈ σ.Fp) (ho : t (σ.dir p) = true) (b : Bool) (hc : cost11 σ t p b ≤ 6) :
    ∃ f, n.d i + bonus f n.G n.o ≤ 2 ∧ Action f n.G ∧
      (∀ j ∈ n.U, f j = none ↔ j = i) ∧ Forced (cut11 σ t p b).Dom n.v f n.G := by
  have big := h.big
  have di : 1 ≤ n.d i := by
    rcases List.mem_append.mp hi with hx | hy
    · exact List.count_pos_iff.mpr (h.basic.used _ hx)
    exact Nat.le_trans (by decide : 1 ≤ 2) (h.basic.normal.paid _ hy)
  have ex (d : Bool) (hd : cost11 σ t p d ≤ 6) :=
    let sub := X11.netCutSub h.grant.inst hl hp ho d
    h.exchange sub (by unfold cost11 at hd; omega) he ((hs.restrict sub.dom).fixed
      ⟨d,fun x hx => ((cut_dom11 h.grant.inst hl hp ho d x).mp hx).2⟩)
  obtain ⟨m,f,hm,fee,rest⟩ := ex b hc
  refine ⟨f,?_,rest⟩
  apply Nat.le_of_not_gt
  intro hn
  apply h.no_release hl hp ho b hc _ hm (by omega)
  intro d hd
  obtain ⟨k,_,hk,hv,_⟩ := ex d hd
  exact ⟨_,hk,by omega⟩

theorem exchange_degree (hi : i ∈ n.U) (he : Exchangeable n q i) :
    n.d i ≤ 2 ∧ (2 ≤ n.d i → ¬AndInput n i) := by
  obtain ⟨t,hl,hs⟩ := h.grant.affine i hi
  have hv : ¬Fixed σ.Dom t := by
    intro ht
    rcases List.mem_append.mp hi with hx | hy
    · exact h.opt.nonconstant h.varies _ hx (hs.fixed ht)
    exact h.opt.aux_varies h.varies h.basic hy (hs.fixed ht)
  obtain ⟨p,hp,ho⟩ := affine_pivot hl hv
  have hc (b) := cost_avg11 h.grant.inst t hp b
  have lim (b) (hb : cost11 σ t p b ≤ 6) := h.exchange_limit hi he hl hs hp ho b hb
  have bound (b) (hb : cost11 σ t p b ≤ 6) : n.d i ≤ 2 := by
    obtain ⟨_,h',_⟩ := lim b hb
    omega
  constructor
  · have := hc true
    by_cases h' : cost11 σ t p true ≤ 6
    · exact bound _ h'
    exact bound (!true) (by omega)
  rintro di ⟨g,hg,hc',hr⟩
  obtain ⟨b,hb⟩ := h.opt.run.blocking_cut h.grant.inst hl hs hp ho hg hc' hr
  by_cases hu : cost11 σ t p b ≤ 6
  · obtain ⟨f,fee,act,marks,force⟩ := lim b hu
    have := force g hg (hr.marked ((marks _ hi).mpr rfl)) hb
    obtain ⟨block,_⟩ := h.opt.solo_block h.varies hi act marks (by omega) hg this
    have := bonus.block hg block n.o
    omega
  have hh := cost_even11 σ t p b
  have := hc b
  have cheap : cost11 σ t p (!b) ≤ 4 := by omega
  have big := h.big
  have sub := X11.netCutSub h.grant.inst hl hp ho (!b)
  obtain ⟨m,_,hm,fee,_⟩ := h.exchange sub (by unfold cost11 at cheap; omega) he
    ((hs.restrict sub.dom).fixed ⟨!b,fun x hx => ((cut_dom11 h.grant.inst hl hp ho (!b) x).mp hx).2⟩)
  have hd := cut_dim11 t hp (!b)
  unfold cost11 at cheap
  have := h.below.large hm (by omega) (by omega)
  have := h.bad
  omega

theorem paid_degree : n.d q ≤ 2 ∧ (2 ≤ n.d q → ¬AndInput n q) :=
  h.exchange_degree (List.mem_append_left _ h.input)
    ⟨_,(List.perm_cons_erase h.input).append_right _,h.opt.run.lin.square⟩

#print axioms exchange_degree
#print axioms paid_degree



end Extra
end KnuthNet
