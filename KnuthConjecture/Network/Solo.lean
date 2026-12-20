import KnuthConjecture.Network.TwinProjection

set_option autoImplicit false

/-! # A freely variable sign is sensitive on every parallel hyperplane -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i p : Nat} {b : Bool} {z x : Bits} {l : Signal11}

structure Solo (σ : State145) (i : Nat) (z : Bits) : Prop where
  real : i ∈ σ.Re
  shift : Shift σ z
  flip : z i = true
  rest : ∀ j ∈ σ.Re, j ≠ i → z j = false

theorem Solo.isolated (h : Solo σ i z) (hi : Inst37 σ) : Isolated σ i := by
  intro j hj k hk
  apply Classical.byContradiction
  intro hn
  have hp : PairAt σ (input11 i) j k :=
    ⟨hj,hk,fun t ht => Classical.byContradiction (fun he => hn ⟨_,ht,he⟩)⟩
  have := hp.dir (coordinateEvaluation_boolLinear _) h.shift
  simp [input11,h.flip,h.rest _ hj (hp.primary_ne hi),h.rest _ hk (hp.swap.primary_ne hi)] at this

theorem Solo.exclusive (h : Solo σ i z) (hi : Inst37 σ)
    (ht : target σ x = true) : target σ (xorDir x z) ≠ true := by
  intro he
  rw [target_iff (inst11_of_inst37 hi),sum_map_perm_int145 _ (List.perm_cons_erase h.real),
    List.map_cons,List.sum_cons] at he ht
  have eq (j) (hj : j ∈ σ.Re.erase i) : term σ (xorDir x z) j = term σ x j := by
    obtain ⟨hn,hm⟩ := hi.normal.Renodup.mem_erase_iff.mp hj
    exact congrArg signZ ((signBit_eq σ j).mpr (by simp [xorDir,h.rest _ hm hn]))
  rw [List.map_congr_left eq] at he
  have ei : term σ (xorDir x z) i = -term σ x i := by
    simp [term,signBit,xorDir,h.flip,signZ]
    split <;> simp_all
  rw [ei] at he
  have : term σ x i = 1 ∨ term σ x i = -1 := by unfold term signZ; split <;> simp
  omega

/-- A rank-one restriction leaves potential at least three times
    the old index minus six, even if many pairs cancel. -/
theorem cut_index (hi : Inst37 σ) (l : Signal11) (hp : p ∈ σ.Fp) (b : Bool) :
    3 * (2 * (σ.Fp.length : Int) - σ.Re.length) - 6 + (cut11 σ l p b).Re.length ≤
      phi11 (cut11 σ l p b) := by
  have hh := inst11_of_inst37 hi
  obtain ⟨hc,he⟩ := section_counts_distinct145 hh.pre hh.distinct (ell := l) hp b
  have hm := hi.noAux
  have hr := cut_dim11 l hp b
  unfold phi11 aux145
  unfold aux145 at hm
  unfold cut11 at *
  omega

theorem Solo.section (h : Solo σ i z) (hi : Inst37 σ)
    (hl : BoolLinearForm l) (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true)
    (hz : l z = false) (b : Bool) : Solo (cut11 σ l p b) i z := by
  let P := sect145 σ l p b
  let τ := cut11 σ l p b
  have hσ := inst11_of_inst37 hi
  have hτ := cut_inst11 hσ l hp b
  have ht := h.shift.restrict hσ hl hp ho b hz
  have old (j) (hj : j ∈ τ.Re) := real_of_mem hi
    ((mem_nz145 P _).mp ((mem_reps145 P _).mp (hτ.pre.realSub _ hj)).1).1
  refine ⟨?_,ht,h.flip,fun j hj => h.rest j (old _ hj)⟩
  have hn : zeroCol145 P.Fp P.dir i = false := Bool.eq_false_iff.mpr fun e =>
    Bool.false_ne_true ((ht.zero_col e).symm.trans h.flip)
  have he (j) (hj : j ∈ σ.Re) : rep145 P j = i ↔ j = i := by
    have hh := rep_colEq145 P (hi.normal.realSub j hj)
    have eq := ht.col hh.2
    constructor
    · intro e
      apply Classical.byContradiction
      intro ne
      rw [e,h.flip,h.rest _ hj ne] at eq
      contradiction
    rintro rfl
    apply Classical.byContradiction
    intro ne
    rw [h.flip,h.rest _ (real_of_mem hi hh.1) ne] at eq
    contradiction
  have hr := (he i h.real).mpr rfl
  have hm : mem145 P i = [i] := by
    apply filter_single37 _ _ i hi.normal.Renodup h.real (by simp [hn,hr])
    intro j hj hn'
    simp [he _ hj,hn']
  refine List.mem_filter.mpr ⟨(mem_reps145 P i).mpr
    ⟨(mem_nz145 P i).mpr ⟨hi.normal.realSub _ h.real,hn⟩,hr⟩,decide_eq_true ?_⟩
  change mcoef145 P i % 3 ≠ 0
  simpa [mcoef145,hm] using gam_ne145 P i

theorem Solo.sensitive (h : Solo σ i z) (hi : Inst37 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (hl : BoolLinearForm l)
    (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) (hz : l z = false) (b : Bool) :
    ∃ x, σ.Dom x ∧ l x = b ∧ target σ x ≠ target σ (xorDir x z) := by
  have ht := h.section hi hl hp ho hz b
  have hσ := inst11_of_inst37 hi
  have hs := X11.netCutSub hσ hl hp ho b
  have := cut_index hi l hp b
  obtain ⟨x,hx,hy,he⟩ := free_sensitive hs.inst (by omega) ht.real ht.shift ht.flip ht.rest
  obtain ⟨hx',hb⟩ := (cut_dom11 hσ hl hp ho b x).mp hx
  rw [(restriction_of_sub hσ hs x hx).2,(restriction_of_sub hσ hs _ hy).2] at he
  exact ⟨x,hx',hb,he⟩

#print axioms Solo.sensitive

end KnuthChart
