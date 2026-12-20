import KnuthConjecture.Network.FreeAux

set_option autoImplicit false

/-! # A bottom XOR cannot branch at index four -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ ν : State145} {n m : Net} {a : Nat → Nat} {q : Nat}

namespace AfterAux

variable (h : AfterAux σ τ ρ n a q)
include h

theorem translate (x) (hx : τ.Dom x) :
    ∃ y, τ.Dom y ∧ target τ x = target τ y ∧ ∀ i ∈ n.X, n.v x i ≠ n.v y i ↔ i = q := by
  obtain ⟨z,hz,hq,hr⟩ := h.free
  have hy := dom_translate hx hz
  refine ⟨_,hy,?_,?_⟩
  · have eq : τ.Re.map (term τ (xorDir x z)) = τ.Re.map (term τ x) :=
      List.map_congr_left fun j hj => by simp [term,signBit,xorDir,hr j hj]
    rw [Bool.eq_iff_iff,target_iff h.fit.inst,target_iff h.fit.inst,eq]
  intro i hi
  rw [← bne_iff_ne,show (n.v x i != n.v (xorDir x z) i) = z (a i) from
    ((h.reads _ hi).2.diff hx hy).trans (by simp [coord,xorDir])]
  by_cases e : i = q
  · simp [e,hq]
  simp [hr _ (h.real.mem_iff.mp (h.stays ((List.mem_erase_of_ne e).mpr hi))),e]

theorem relation (he : Exceptional ρ) (w) (hw : Shift τ w) : parityOver τ.Re w = false := by
  have hr : Relates ρ ρ.Re := ⟨h.clean.normal.Renodup,fun _ e => e,he.relation⟩
  rw [← par_perm h.real]
  cases e : w (a q)
  · exact hr.direction (h.lift _ hw e)
  obtain ⟨z,hz,hq,hf⟩ := h.free
  have hh := hr.direction (h.lift _ (hw.add hz) (by simp [xorDir,hq,e]))
  have ht := par_zero (z := z) (r := ρ.Re) (fun j hj => hf j (h.real.mem_iff.mp hj))
  unfold xorDir at hh
  rwa [parityOver_xor,ht,Bool.xor_false] at hh

/-- On the opposite side the other cancelled name would be the
    product of the missing real name and just three remaining reads. -/
theorem opposite (he : Exceptional ρ) (hh : Narrow σ ν m a) (hx : m.X = n.X)
    (hs : ν.S = τ.S) (hs' : ∀ z, Shift ν z → Shift τ z)
    (hlen : ν.Re.length = τ.Re.length) (ht : a q ∈ ν.Re) : False := by
  obtain ⟨j,hj,hz⟩ : ∃ j ∈ τ.Re, j ∉ ν.Re := by
    apply Classical.byContradiction
    intro hn
    exact h.aux (mem_of_length145 _ _ h.fit.inst.pre.Renodup
      (fun j hj => Classical.byContradiction fun e => hn ⟨j,hj,e⟩)
      (Nat.le_of_eq hlen) _ ht)
  obtain ⟨i,hi,rfl⟩ := hh.read (hs.symm ▸ h.fit.inst.pre.realSub _ hj) hz
  rw [hx] at hi
  let R := n.X.erase q
  have hi' : i ∈ R := (List.mem_erase_of_ne (show i ≠ q from fun e => h.aux (e ▸ hj))).mpr hi
  let B := R.map a
  obtain ⟨hn,hl,_⟩ := h.basis
  have h4 : B.length = 4 := hl.trans he.rank
  have h5 : τ.Re.length = 5 := h.real.length_eq.symm.trans he.length
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ τ.Re, u ∉ B := by
    apply Classical.byContradiction
    intro hno
    have := nodup_length_le145 _ B h.fit.inst.pre.Renodup
      (fun u he => Classical.byContradiction fun e => hno ⟨u,he,e⟩)
    omega
  have hp : (u :: B).Perm τ.Re := by
    refine perm_of_nodup_subset145 _ _ (List.nodup_cons.mpr ⟨hu',hn⟩) ?_ (by simp [h4,h5])
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact h.real.mem_iff.mp (h.stays hi)
  have hp' : B.Perm (a i :: (R.erase i).map a) := (List.perm_cons_erase hi').map a
  have hnd := (h.fit.run.lin.inputs.erase q)
  have sub : R.erase i ⊆ m.X.erase i := by
    intro k hk
    obtain ⟨hne,hk⟩ := hnd.mem_erase_iff.mp hk
    exact (List.mem_erase_of_ne hne).mpr (hx.symm ▸ List.mem_of_mem_erase hk)
  apply hh.no_short (u := u) (hx.symm ▸ hi) hz (hs.symm ▸ h.fit.inst.pre.realSub _ hu)
    (fun e => hu' (e.symm ▸ List.mem_map.mpr ⟨i,hi',rfl⟩)) sub
  · rw [List.length_erase_of_mem hi']
    rw [show B = R.map a from rfl,List.length_map] at h4
    omega
  intro w hw
  have eq := h.relation he w (hs' _ hw)
  rw [← par_perm hp,par_perm (hp'.cons _)] at eq
  have := bxor_false145 (show xor (w u) (xor (w (a i)) (parityOver ((R.erase i).map a) w))
    = false from eq)
  rw [this,par_map]
  simp [Function.comp_def]

#print axioms opposite

end AfterAux

namespace Fork

theorem impossible {g : Box} {G : Program} {p : Nat} (h : Fork σ n a g G p) : False := by
  obtain ⟨b,hz⟩ := h.cancellation
  let τ := side σ a g p b
  let ν := side σ a g p (!b)
  obtain ⟨m,hm,hx,hv⟩ := h.narrow b
  obtain ⟨ρ,ha⟩ := h.after hm hx hv hz
  have hp := ha.large
  have hd := ha.dim
  have hr := ha.rank
  have he := ha.pot
  have hc : phi11 σ - phi11 (side σ a g p b) = 6 := h.cost b
  have hf := ha.zero
  rw [Net.port,hv] at hf
  obtain ⟨k,hk,hk'⟩ := h.free_pair ha.sub (by omega) hf (by
    intro x h'
    have h1 := ha.sub.dom _ h'
    obtain ⟨y,h2,eq,hh⟩ := ha.translate _ h1
    rw [hv,hx] at hh
    refine ⟨_,h2,eq,fun i hi => ?_⟩
    by_cases e : i = g.b
    · subst i
      refine iff_of_true ?_ (by simp)
      exact fun he => (hh g.a h.kept).mpr rfl ((h.clash b).agree h1 h2 he)
    rw [hh i ((List.mem_erase_of_ne e).mpr hi)]
    simp [e])
  have ex := (h.lowerIH ρ ha.clean (by omega) k hk).resolve_left (by have := h.price; omega)
  obtain ⟨l,hl,hx',_⟩ := h.narrow (!b)
  have heq : ν.Re.length = τ.Re.length := by
    have same : phi11 ν = phi11 τ := (h.pot (!b)).1.trans (h.pot b).1.symm
    rw [phi11,phi11,aux145,aux145] at same
    have len (s : State145) (hi : Inst11 s) : s.Re.length ≤ s.S.length :=
      nodup_length_le145 _ _ hi.pre.Renodup hi.pre.realSub
    have lt : τ.Re.length ≤ τ.S.length := len τ hm.fit.inst
    have lu : ν.Re.length ≤ ν.S.length := len ν hl.fit.inst
    rw [show ν.S = τ.S from rfl,show ν.Fp = τ.Fp from rfl] at same
    rw [show ν.S = τ.S from rfl] at lu
    omega
  exact ha.opposite ex.1 hl (hx'.trans hx.symm) rfl (fun _ hz => hz) heq
    (opposite_real h.inst h.pivot (hm.reads _ ha.input).1 hz)

end Fork

theorem Fourth.single_bottom {g : Box} {G : Program} (h : Fourth σ n a)
    (hg : n.G = g :: G) (hl : g.conj = false) : (refs G n.o).count g.dst = 1 := by
  have shape : Chain n.X (g :: G) n.o := hg ▸ h.chain
  have hne := h.opt.different h.varies g (by rw [hg];exact List.mem_cons_self)
  have hn := fun e => hne (h.reads.injective h.opt h.varies shape.1 shape.2.1 e)
  obtain ⟨p,hp,ho⟩ := h.fit.inst.distinct _ (h.reads _ shape.1).1 _ (h.reads _ shape.2.1).1 hn
  have hlt : ¬2 ≤ (refs G n.o).count g.dst :=
    fun he => Fork.impossible ⟨h,hg,hl,he,hp,ho⟩
  have live : Live (g :: G) n.o := hg ▸ h.basic.live
  have hm := live.first shape
  have := List.count_pos_iff.mpr hm
  omega

#print axioms Fourth.single_bottom

end KnuthNet
