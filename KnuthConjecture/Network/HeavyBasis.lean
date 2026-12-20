import KnuthConjecture.Network.SharedShift

set_option autoImplicit false

/-! # The exterior basis of a linked triangle at potential twenty -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {W : List Nat} {u i j : Nat}

theorem FreeOn.of_span (hi : Inst37 σ) (hl : W.length = σ.Fp.length)
    (hs : ∀ z, Shift σ z → (∀ j ∈ W, z j = false) → z = fun _ => false) :
    FreeOn σ W := by
  apply freeOn_of_ann _ hl
  intro v hv zero
  let z := spanShift (chartDirs σ.Fp σ.dir) v
  have hz : Shift σ z := ⟨v, by funext t; simp [z]⟩
  have he := hs z hz fun i hm => (spanShift_chart37 _ _ _ _).trans
    (zero _ (List.mem_map.mpr ⟨i,hm,rfl⟩))
  apply full (inst11_of_inst37 hi) hi.noAux v hv
  intro t ht
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ((mem_freq (inst11_of_inst37 hi) _).mp ht)
  exact (spanShift_chart37 _ _ _ _).symm.trans (congrFun he k)

theorem Merged.parity (h : Merged σ τ W u i j) (hn : ¬HasDirect σ)
    (hf : FlipPair σ i j) (hb : Balanced τ)
    (hl : W.length = 5) (hd : τ.Fp.length = 5) :
    ∃ L, Relates τ (j :: L) ∧ L ⊆ W ∧ (L.length = 3 ∨ L.length = 5) := by
  have span (z) (hz : Shift τ z) := h.determined hn hf (h.cut.shift.mp hz).1 (h.cut.shift.mp hz).2
  have free := FreeOn.of_span h.clean (hl.trans hd.symm) span
  obtain ⟨ne,nd⟩ := List.nodup_cons.mp (h.real ▸ h.clean.normal.Renodup : (j :: W).Nodup)
  obtain ⟨L,hr,sub⟩ := free.expansion nd (fun _ hm => h.new hm) span
    (show j ∈ τ.Re by rw [h.real]; simp) ne
  obtain ⟨z,hz,flip⟩ := balanced_flip (inst11_of_inst37 h.clean) hb
  have eq := hr.direction hz
  rw [parityOver_filter145,List.filter_eq_self.mpr (fun k hk => flip k (hr.real _ hk)),
    List.length_cons,decide_eq_false_iff_not] at eq
  have := hr.three_le h.clean (by simp)
  have := nodup_length_le145 _ W (List.nodup_cons.mp hr.nd).2 sub
  rw [List.length_cons] at *
  exact ⟨L,hr,sub,by omega⟩

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {W L : List Nat}
  {u q s i : Nat} {f : Wiring}

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

theorem misses (hs : Merged σ τ W u (a q) (a s))
    (p : Projected τ n m k a q f) (hr : Relates τ (a s :: L))
    (hd : n.X.length = σ.Fp.length) : ∃ t ∈ L, t ∉ n.X.map a := by
  have len := length_omit_sub (M := [q]) (by simp [h.left] : [q] ⊆ n.X)
    (by simp) h.fit.run.lin.inputs
  have free := p.eq.free (by
    rw [p.inputs,p.trace.inputs]
    have := hs.rank
    simp only [List.length_cons,List.length_nil] at len
    omega)
  apply Classical.byContradiction
  intro hn
  obtain ⟨z,hz,eq⟩ := free.unit (a s)
  have sub (j) (hj : j ∈ a s :: L) : j ∈ k.X.map a := by
    have hm : j ∈ n.X.map a := by
      rcases List.mem_cons.mp hj with rfl | hj
      · exact List.mem_map_of_mem h.right
      exact Classical.byContradiction (fun e => hn ⟨_,hj,e⟩)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have ne : i ≠ q := by
      rintro rfl
      have hh := hr.real _ hj
      rw [hs.real] at hh
      have nd := h.perm.nodup_iff.mp h.inst.normal.Renodup
      exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 hh
    rw [p.inputs,p.trace.inputs]
    exact List.mem_map.mpr ⟨_,mem_omit.mpr ⟨hi,by simp [ne]⟩,rfl⟩
  have he := hr.direction hz
  rw [par_congr (fun _ hm => eq _ (sub _ hm)),count_unit,count_once hr.nd List.mem_cons_self] at he
  contradiction

theorem order (hs : Merged σ τ W u (a q) (a s)) (hr : Relates τ (a s :: L))
    (hl : L ⊆ W) (hlen : W.length + 1 = σ.Fp.length) :
    let R := ((n.X.erase q).erase s).map a
    ∃ T, W.Perm T ∧ L.Perm (T.take L.length) ∧
      (R.Perm T ∨ R.Perm T.tail) := by
  intro R
  have left := h.left
  have right := (List.mem_erase_of_ne h.ne).mpr h.right
  have hp := (List.perm_cons_erase left).trans ((List.perm_cons_erase right).cons _)
  have nd := h.reads.nd h.opt (nonconstant h.inst (by have := h.big; omega))
  have nr : R.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp ((hp.map a).nodup_iff.mp nd)).2).2
  have sub (t) (ht : t ∈ R) : t ∈ W := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    obtain ⟨ns,hi⟩ := (h.fit.run.lin.inputs.erase q).mem_erase_iff.mp hi
    obtain ⟨nq,hi⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hi
    exact h.outside_mem _ hi nq ns
  have le := nodup_length_le145 _ W nr sub
  have len : R.length + 2 = n.X.length := by simpa [R] using hp.length_eq.symm
  have span := h.span.length
  have nw : W.Nodup := (List.nodup_cons.mp (hs.real ▸ hs.clean.normal.Renodup :
    (a s :: W).Nodup)).2
  have nL := (List.nodup_cons.mp hr.nd).2
  obtain ⟨P,hP⟩ := split_subset nw nL hl
  by_cases hv : W.length ≤ R.length
  · exact ⟨_,hP,by rw [List.take_left],.inl ((perm_of_nodup_subset145 _ _ nr sub hv).trans hP)⟩
  obtain ⟨_,_,_,p⟩ := h.project hs
  obtain ⟨t,ht,nt⟩ := h.misses hs p hr (by omega)
  let A := t :: L.erase t
  have ha : L.Perm A := List.perm_cons_erase ht
  have perm := hP.trans (ha.append_right P)
  change W.Perm (t :: (L.erase t ++ P)) at perm
  refine ⟨_,perm,?_,.inr ?_⟩
  · change L.Perm ((A ++ P).take L.length)
    rw [ha.length_eq,List.take_left]
    exact ha
  have ntr : t ∉ R := fun e => nt ((hp.map a).mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
  apply perm_of_nodup_subset145 _ _ nr
  · exact fun _ hm => (List.mem_cons.mp (perm.mem_iff.mp (sub _ hm))).resolve_left
      (fun e => ntr (e ▸ hm))
  have := perm.length_eq
  rw [List.length_cons] at this
  rw [List.tail_cons]
  omega

end ReadTriangle

#print axioms Merged.parity
#print axioms ReadTriangle.order

end KnuthNet
