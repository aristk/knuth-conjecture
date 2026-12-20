import KnuthConjecture.Network.PortStep

set_option autoImplicit false

/-! # Balance and actual AND gates at index three -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {u i j : Nat} {c : Nat → Int}

theorem Direct.weights (h : Direct σ u i j) (hi : Inst37 σ)
    (hc : ∀ t ∈ σ.Re, Adjustment σ t (c t)) :
    c u = signZ (triple σ u i j) ∧ c i = signZ (triple σ u i j) ∧
      c j = signZ (triple σ u i j) := by
  have eq t (ht : t ∈ [u,i,j]) :=
    (hc t (h.rel.real _ ht)).unique (h.adjust hi ht) hi (h.rel.real _ ht)
  exact ⟨eq u (by simp),eq i (by simp),eq j (by simp)⟩

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {G : Program}
  {o i j r s d t u v w : Nat} {V : Values}

theorem Unfolded.locate (h : Unfolded σ n a G V o) (he : Equality σ n a)
    (hk : σ.Re.length + 3 = 2 * σ.Fp.length) (hg : Three.Group σ n.X a G o u i j)
    (ht : t ∈ [u,i,j]) : Located σ n a t := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg.first
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg.second
  have sib := hg.gate _ hp _ hq rfl rfl
  obtain ⟨hd,hf,_⟩ := he.three_size hk
  exact ⟨u,p,q,⟨hp,hq,hg.direct,hg.unread,(h.degree p hp).symm.trans sib.1,
    (h.degree q hq).symm.trans sib.2.1,h.and_pair he hd (by omega) (by omega) hp hq sib⟩,ht⟩

theorem Equality.three_balance (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length) :
    Aligned σ ∧ Ports σ n a := by
  obtain ⟨hd,hf,hb,hp⟩ := h.three_size hk
  obtain ⟨G,V,o,H⟩ := h.unfolded (by omega)
  have he := h.price
  unfold Net.price at he
  have read : Three.Reading σ n a G V o := ⟨h.inst,h.free hd,fun _ => h.read_real,
    H.active,by rw [H.length]; omega,H.value⟩
  obtain ⟨u,v,i,j,r,s,hu,hv,case⟩ := read.classify h hk
  rcases case with ⟨t,perm,inputs,bal⟩ | ⟨w,d,t,perm,inputs,hw,bal⟩
  · have all (k) (hm : k ∈ σ.Re) : k ∈ [u,i,j] ∨ k ∈ [v,r,s] ∨ k = t := by
      simp only [perm.mem_iff,List.mem_cons,inputs.mem_iff,List.mem_nil_iff,or_false] at hm ⊢
      grind only
    obtain ⟨z,hz,hz'⟩ := read.free.unit t
    have solo : Solo σ t z := by
      have nd := inputs.nodup_iff.mp (h.reads.nd h.opt (nonconstant h.inst (by omega)))
      simp at nd
      have ht := inputs.mem_iff.mpr (by simp : t ∈ [i,j,r,s,t])
      refine ⟨h.read_real ht,hz,by simp [hz' t ht,unitDir],?_⟩
      intro k hm ne
      have zero (l) (hl : l ∈ [i,j,r,s,t]) (hn : l ≠ t) : z l = false := by
        simp [hz' l (inputs.mem_iff.mpr hl),unitDir,hn]
      rcases List.mem_cons.mp (perm.mem_iff.mp hm) with rfl | hm
      · have := hu.direct.rel.direction hz
        simpa [parityOver,zero i (by simp) (by omega),zero j (by simp) (by omega)] using this
      rcases List.mem_cons.mp hm with rfl | hm
      · have := hv.direct.rel.direction hz
        simpa [parityOver,zero r (by simp) (by omega),zero s (by simp) (by omega)] using this
      exact zero _ (inputs.mem_iff.mp hm) ne
    have ports : Ports σ n a := by
      intro k hm hn
      rcases all k hm with hh | hh | rfl
      · exact H.locate h hk hu hh
      · exact H.locate h hk hv hh
      exact (hn (solo.isolated h.inst)).elim
    obtain ⟨c,hc⟩ := ports.adjustments h.inst
    refine ⟨⟨⟨z,hz,?_⟩,c,hc,?_⟩,ports⟩
    · intro k hm hl
      rcases all k hm with hh | hh | rfl
      · exact (hu.direct.linked hh hl).elim
      · exact (hv.direct.linked hh hl).elim
      exact solo.flip
    obtain ⟨eu,ei,ej⟩ := hu.direct.weights h.inst hc
    obtain ⟨ev,er,es⟩ := hv.direct.weights h.inst hc
    have et := (hc t solo.real).1 (solo.isolated h.inst)
    rw [sum_map_perm_int145 c perm,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      sum_map_perm_int145 c inputs]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have all (k) (hm : k ∈ σ.Re) : k ∈ [u,i,j] ∨ k ∈ [v,r,s] ∨ k ∈ [w,d,t] := by
    simp only [perm.mem_iff,List.mem_cons,inputs.mem_iff,List.mem_nil_iff,or_false] at hm ⊢
    grind only
  have ports : Ports σ n a := by
    intro k hm _
    rcases all k hm with hh | hh | hh
    · exact H.locate h hk hu hh
    · exact H.locate h hk hv hh
    exact H.locate h hk hw hh
  obtain ⟨c,hc⟩ := ports.adjustments h.inst
  obtain ⟨z,hz,_⟩ := read.free.unit t
  refine ⟨⟨⟨z,hz,?_⟩,c,hc,?_⟩,ports⟩
  · intro k hm hl
    rcases all k hm with hh | hh | hh
    · exact (hu.direct.linked hh hl).elim
    · exact (hv.direct.linked hh hl).elim
    exact (hw.direct.linked hh hl).elim
  obtain ⟨eu,ei,ej⟩ := hu.direct.weights h.inst hc
  obtain ⟨ev,er,es⟩ := hv.direct.weights h.inst hc
  obtain ⟨ew,ed,et⟩ := hw.direct.weights h.inst hc
  rw [sum_map_perm_int145 c perm,List.map_cons,List.map_cons,List.map_cons,
    List.sum_cons,List.sum_cons,List.sum_cons,sum_map_perm_int145 c inputs]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

#print axioms Equality.three_balance

end KnuthNet
