import KnuthConjecture.Network.ForkProjection

set_option autoImplicit false

/-! # Fixing a cancelled sign in the projected basis -/

namespace KnuthNet

open KnuthMatrix KnuthChart

structure AfterAux (σ τ ρ : State145) (n : Net) (a : Nat → Nat) (q : Nat) :
    Prop extends Narrow σ τ n a where
  input : q ∈ n.X
  aux : a q ∉ τ.Re
  sub : Sub τ ρ
  zero : Fixed ρ.Dom (n.port q)
  erases : ρ.S ⊆ τ.S.erase (a q)
  lift : ∀ z, Shift τ z → z (a q) = false → Shift ρ z
  clean : Inst37 ρ
  rank : ρ.Fp.length + 1 = τ.Fp.length
  pot : phi11 ρ = phi11 τ
  index : phi11 τ = 2 * (τ.Fp.length : Int) + 4
  saving : ∃ m, Fit ρ m ∧ m.X = n.X.erase q ∧ m.v = n.v ∧ (m.price : Int) + 6 ≤ phi11 ρ

variable {σ τ ρ : State145} {n m : Net} {a d : Nat → Nat} {q i j : Nat}

namespace Fork

theorem after {g : Box} {G : Program} {p : Nat} {b : Bool} (h : Fork σ n a g G p)
    (ht : Narrow σ (side σ a g p b) m d)
    (hx : m.X = n.X.erase g.b) (hv : m.v = n.v)
    (hz : d g.a ∉ (side σ a g p b).Re) :
    ∃ ρ, AfterAux σ (side σ a g p b) ρ m d g.a := by
  let τ := side σ a g p b
  let t := d g.a
  have hq : g.a ∈ m.X := hx.symm ▸ h.kept
  obtain ⟨hu,he⟩ := ht.reads _ hq
  have hi : Inst11 τ := ht.fit.inst
  obtain ⟨i,hip,hio,e,hcost⟩ := fix_aux11 hi hu hz
  let ρ := cut11 τ (input11 t) i e
  have hs : Sub τ ρ := X11.netCutSub hi (coordinateEvaluation_boolLinear t) hip hio e
  have hd : ρ.Fp.length + 1 = τ.Fp.length := cut_dim11 _ hip e
  have hf : Fixed ρ.Dom (m.port g.a) := (he.restrict hs.dom).fixed
    ⟨e,fun x he => ((cut_dom11 hi (coordinateEvaluation_boolLinear t) hip hio e x).mp he).2⟩
  have hf' := hf
  rw [Net.port,hv] at hf'
  have cost : phi11 τ - phi11 ρ ≤ 0 := hcost
  have dim : τ.Fp.length < σ.Fp.length := ht.dim
  have lp : 14 ≤ phi11 τ := ht.large
  have hp : 10 < phi11 ρ := by omega
  obtain ⟨k,hk,hx',hv',_,hc,_⟩ := h.fix_pair hs hp hf'
  have hg : phi11 σ - phi11 τ = 6 := h.cost b
  have hh := h.price
  have hle := h.lowerIH.bound hk (hs.inst.accepts hp) (by omega) (by omega)
  have heq : phi11 ρ = phi11 τ := by omega
  have hind : phi11 τ = 2 * (τ.Fp.length : Int) + 4 := (h.pot b).1
  have hcl : Inst37 ρ := by
    by_cases h4 : ρ.Fp.length ≤ 4
    · exact clean_four hs.inst (by omega) h4
    exact h.lowerIH.clean_of_separates hk (by omega) (by omega) (by omega)
      (h.separates_fixed hs hf' hx' hv')
  refine ⟨ρ,⟨ht,hq,hz,hs,hf,?_,fun z hz' h0 => hz'.restrict hi
    (coordinateEvaluation_boolLinear t) hip hio e h0,hcl,hd,heq,hind,⟨k,hk,?_,hv'.trans hv.symm,by omega⟩⟩⟩
  · intro j hj
    have hu := (mem_nz145 _ _).mp ((mem_reps145 (sect145 τ (input11 t) i e) _).mp hj).1
    apply hi.pre.Snodup.mem_erase_iff.mpr
    refine ⟨fun h => ?_,hu.1⟩
    subst j
    exact Bool.false_ne_true (hu.2.symm.trans (cut_zero11 hio))
  · rw [hx,hx']

end Fork

namespace AfterAux

variable (h : AfterAux σ τ ρ n a q)
include h

theorem lists : ρ.Re.Perm (τ.S.erase (a q)) ∧ τ.Re.Perm (τ.S.erase (a q)) := by
  have hr := h.clean.normal.realSub
  have sub (j) (hj : j ∈ ρ.Re) := h.erases (hr j hj)
  have sub' (j) (hj : j ∈ τ.Re) : j ∈ τ.S.erase (a q) :=
    (List.mem_erase_of_ne (show j ≠ a q from fun e => h.aux (e ▸ hj))).mpr
      (h.fit.inst.pre.realSub _ hj)
  have hl := nodup_length_le145 _ _ h.clean.normal.Renodup sub
  have hl' := nodup_length_le145 _ _ h.fit.inst.pre.Renodup sub'
  have ht := (h.reads _ h.input).1
  have le := List.length_erase_of_mem ht
  have hh := List.length_pos_of_mem ht
  have he := h.pot
  rw [phi11,phi11,h.clean.noAux,aux145] at he
  have := h.rank
  exact ⟨perm_of_nodup_subset145 _ _ h.clean.normal.Renodup sub (by omega),
    perm_of_nodup_subset145 _ _ h.fit.inst.pre.Renodup sub' (by omega)⟩

theorem real : ρ.Re.Perm τ.Re := h.lists.1.trans h.lists.2.symm

theorem stays (hi : i ∈ n.X.erase q) : a i ∈ ρ.Re := by
  have hx := List.mem_of_mem_erase hi
  apply h.lists.1.mem_iff.mpr
  have hn := (h.fit.run.lin.inputs.mem_erase_iff.mp hi).1
  exact (List.mem_erase_of_ne (show a i ≠ a q from fun e =>
    hn (h.distinct hx h.input (by rw [e]; exact Same.refl _ _)))).mpr (h.reads _ hx).1

theorem size_three : ρ.Re.length + 3 = 2 * ρ.Fp.length := by
  have := h.pot.trans h.index
  rw [phi11,h.clean.noAux] at this
  have := h.rank
  omega

theorem paired (hd : 6 ≤ τ.Fp.length) : PairedReads ρ ((n.X.erase q).map a) := by
  obtain ⟨m,hm,hx,hv,hp⟩ := h.saving
  have hq := h.pot.trans h.index
  have hl := h.dim
  have hr := h.rank
  have hdim : ρ.Fp.length < σ.Fp.length := by omega
  have he : phi11 ρ = (m.price : Int) + 6 := by
    have := h.ih.large hm (by omega) hdim
    omega
  have ho := h.ih.same hm (by omega) hdim he
  obtain ⟨k,hk,hb,hl',hx',hv'⟩ := ho.basic_same (nonconstant h.clean (by omega))
  have ih : Below Lower ρ := fun _ hi hd => h.ih _ hi (Nat.lt_trans hd hdim)
  have heq : Equality ρ k a := by
    refine ⟨h.clean,by omega,by omega,hk,hb,?_,ih,ih.fullRank⟩
    intro j hj
    rw [hx',hx] at hj
    rw [Net.port,hv',hv]
    exact ⟨h.clean.normal.realSub _ (h.stays hj),
      (h.reads _ (List.mem_of_mem_erase hj)).2.restrict h.sub.dom⟩
  rw [← hx,← hx']
  exact heq.three_paired h.size_three

#print axioms paired

end AfterAux
end KnuthNet
