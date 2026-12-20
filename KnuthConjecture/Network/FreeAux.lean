import KnuthConjecture.Network.AuxParity

set_option autoImplicit false

/-! # The common bit of a cancelled bottom pair is free -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n : Net} {a : Nat → Nat} {q i j u : Nat} {L : List Nat}

theorem Narrow.no_short_labels (h : Narrow σ τ n a) (hq : q ∈ n.X) (hz : a q ∉ τ.Re)
    (hu : u ∈ τ.S) (hne : u ≠ a q) (hl : L ⊆ (n.X.erase q).map a) (hlen : L.length ≤ 3)
    (he : ∀ z, Shift τ z → z (a q) = xor (z u) (parityOver L z)) : False := by
  obtain ⟨K,hk,rfl⟩ : ∃ K, K ⊆ n.X.erase q ∧ K.map a = L := by
    clear he hlen
    induction L with
    | nil => exact ⟨[],by simp,rfl⟩
    | cons l L ih =>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (hl List.mem_cons_self)
      obtain ⟨K,hk,rfl⟩ := ih (fun _ hj => hl (List.mem_cons_of_mem _ hj))
      exact ⟨i :: K,List.cons_subset.mpr ⟨hi,hk⟩,rfl⟩
  apply h.no_short hq hz hu hne hk (by simpa using hlen)
  intro z hz
  rw [he z hz,par_map]; rfl

namespace AfterAux

variable (h : AfterAux σ τ ρ n a q)
include h

theorem basis :
    let B := (n.X.erase q).map a
    B.Nodup ∧ B.length = ρ.Fp.length ∧ FreeOn ρ B ∧
    ∀ z, Shift ρ z → (∀ j ∈ B, z j = false) → z = fun _ => false := by
  intro B
  have hn := h.fit.run.lin.inputs
  have nd : B.Nodup := nodup_map_on145 _ _ (hn.erase _) fun _ hi _ hj e =>
    h.distinct (List.mem_of_mem_erase hi) (List.mem_of_mem_erase hj)
      (by rw [e];exact Same.refl _ _)
  have hl : B.length = ρ.Fp.length := by
    simp only [B,List.length_map,List.length_erase_of_mem h.input]
    have := h.size
    have := h.rank
    omega
  obtain ⟨m,hm,hx,hv,_⟩ := h.saving
  have hr : Reads ρ m a := by
    intro i hi
    rw [hx] at hi
    rw [Net.port,hv]
    exact ⟨h.clean.normal.realSub _ (h.stays hi),
      (h.reads _ (List.mem_of_mem_erase hi)).2.restrict h.sub.dom⟩
  have hs : Separates ρ.Dom m := by
    intro x h1 y h2 he
    rw [hx,hv] at he
    apply h.sep _ (h.sub.dom _ h1) _ (h.sub.dom _ h2)
    intro i hi
    by_cases e : i = q
    · subst i; exact h.zero.eq h1 h2
    exact he _ ((List.mem_erase_of_ne e).mpr hi)
  have ha := (hr.separates_iff hm.inst).mp hs
  unfold Spans at ha
  rw [hx] at ha
  refine ⟨nd,hl,freeOn_of_ann (by simpa only [B,List.map_map,Function.comp_def] using ha)
    hl,fun z hz hf => hr.invisible_iff.mp hs _ ⟨hz,?_⟩⟩
  intro i hi
  rw [hx] at hi
  exact hf _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem product (hu : u ∈ ρ.Re) (hn : u ∉ (n.X.erase q).map a) :
    let B := (n.X.erase q).map a
    ∃ L, L ⊆ B ∧ (∀ z, Shift ρ z → z u = parityOver L z) ∧
      (L.length ≤ 3 ∨ τ.Fp.length = 5 ∧ L.Perm B ∧ τ.Re.Perm (u :: B)) := by
  intro B
  by_cases hd : 6 ≤ τ.Fp.length
  · obtain ⟨i,hi,j,hj,hp⟩ := h.paired hd u hu hn
    refine ⟨[i,j],by simp [List.cons_subset, B,hi,hj],?_,.inl (by simp)⟩
    intro z hz
    simpa [parityOver,input11] using (hp.dir (coordinateEvaluation_boolLinear _) hz).symm
  have hf : τ.Fp.length = 5 := by
    have := h.index
    have := h.large
    omega
  obtain ⟨nd,hl,hf',hz⟩ := h.basis
  have sub (j) (hj : j ∈ B) : j ∈ ρ.Re := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact h.stays hi
  obtain ⟨L,hr,hs⟩ := hf'.expansion nd sub hz hu hn
  refine ⟨L,fun _ hi => hs _ hi,fun z hz =>
    bxor_false145 (show xor (z u) (parityOver L z) = false from hr.direction hz),?_⟩
  by_cases ht : L.length ≤ 3
  · exact .inl ht
  change B.length = ρ.Fp.length at hl
  have rk := h.rank
  have sz := h.size_three
  refine .inr ⟨hf,perm_of_nodup_subset145 _ _ (List.nodup_cons.mp hr.nd).2 hs (by omega),
    h.real.symm.trans (perm_of_nodup_subset145 _ _ (List.nodup_cons.mpr ⟨hn,nd⟩) ?_ ?_).symm⟩
  · intro j hj
    exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hu) (sub _)
  change ρ.Re.length ≤ (u :: B).length
  rw [List.length_cons]; omega

theorem free : ∃ z, Shift τ z ∧ z (a q) = true ∧ ∀ j ∈ τ.Re, z j = false := by
  obtain ⟨z,hz,hz'⟩ := h.unit q
  have hq : z (a q) = true := by simp [hz' _ h.input,unitDir]
  refine ⟨z,hz,hq,fun u hu => Bool.eq_false_iff.mpr fun he => ?_⟩
  have zero (j) (hj : j ∈ (n.X.erase q).map a) : z j = false := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hne,hi'⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hi
    simp [hz' _ hi',unitDir,hne]
  have hn : u ∉ (n.X.erase q).map a := fun e => Bool.false_ne_true ((zero u e).symm.trans he)
  obtain ⟨L,hl,hrel,hs⟩ := h.product (h.real.mem_iff.mpr hu) hn
  have eq (w) (hw : Shift τ w) : w (a q) = xor (w u) (parityOver L w) := by
    cases e : w (a q)
    · rw [hrel w (h.lift _ hw e),Bool.xor_self]
    have ht := hrel _ (h.lift _ (hw.add hz) (by simp [xorDir,hq,e]))
    have hh := par_zero (r := L) (z := z) (fun j hj => zero _ (hl hj))
    unfold xorDir at ht
    rw [he,parityOver_xor,hh,Bool.xor_false] at ht
    rw [← ht,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  rcases hs with hs | ⟨hd,hp,hb⟩
  · exact h.no_short_labels h.input h.aux (h.fit.inst.pre.realSub _ hu)
      (fun e => h.aux (e ▸ hu)) hl hs eq
  have hg : n.G.length ≤ 5 := by
    have := h.index
    have := h.size
    have hp := h.price
    simp only [Net.price,Net.gates,h.rows,List.flatten_nil,List.length_nil] at hp
    omega
  apply h.no_parity h.input hd hg hb
  intro w hw
  rw [eq w hw,par_perm (hb.trans (hp.symm.cons _))]; rfl

#print axioms free

end AfterAux
end KnuthNet
