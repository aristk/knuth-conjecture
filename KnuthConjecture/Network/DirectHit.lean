import KnuthConjecture.Network.FiveBalance

set_option autoImplicit false

/-! # A direct triangle forces both primary reads into AND gates -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {L K : List Nat}

theorem Relates.single_sub (h : Relates σ L) (hi : Inst37 σ)
    (hd : σ.Re.length = σ.Fp.length + 1) (hk : Relates σ K) (hn : K ≠ []) : L ⊆ K := by
  intro i hm
  have hr := h.real _ hm
  have hf := (h.perm (List.perm_cons_erase hm)).basis hi (List.perm_cons_erase hr)
    (by rw [List.length_erase_of_mem hr]; omega)
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨z,hz,he⟩ := hf.unit j
  have eq := hk.direction hz
  have ha (k) (ht : k ∈ K) := he k ((List.mem_erase_of_ne (show k ≠ i from
    fun e => ne (e ▸ ht))).mpr (hk.real _ ht))
  rw [par_congr ha,count_unit,count_once hk.nd hj] at eq
  contradiction

theorem Aligned.no_five (h : Aligned σ) (hi : Inst37 σ)
    (hd : σ.Re.length = σ.Fp.length + 1) (hl : L.length = 5) : ¬Relates σ L := by
  intro hr
  obtain ⟨z,hz,hf⟩ := h.even
  have eq (i) (hm : i ∈ L) : z i = true := by
    apply hf _ (hr.real _ hm)
    apply Classical.byContradiction
    intro hn
    obtain ⟨_,_,ht⟩ := triangle_of_linked hi (hr.real _ hm) hn
    have := nodup_length_le145 _ _ hr.nd (fun _ hm => hr.single_sub hi hd ht (by simp) hm)
    simp [hl] at this
  have := hr.direction hz
  rw [parityOver_filter145,List.filter_eq_self.mpr eq,hl] at this
  contradiction

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n : Net} {a : Nat → Nat} {W : List Nat}
  {i j u : Nat}

def BalanceStep (σ : State145) : Prop := ∀ n a, Equality σ n a → Aligned σ

theorem BalanceStep.strict (h : BalanceStep σ) (hi : Inst37 σ)
    (hl : Lower σ) (ih : Below Lower σ) (hp : 16 ≤ phi11 σ) (hn : ¬Aligned σ) : Strict σ := by
  intro n ht
  apply Int.le_of_not_gt
  intro he
  obtain ⟨m,ho,hb,le⟩ := ht.best (nonconstant hi (by omega))
  obtain ⟨a,ha⟩ := ho.src.reads
  rcases hl m (ho.toOpt.fit ht.inst) with low | ⟨ex,_⟩
  · exact hn (h m a ⟨hi,hp,by omega,ho.toOpt,hb,ha,ih,ih.fullRank⟩)
  have := ex.phi hi
  omega

theorem BalanceStep.sharp (h : BalanceStep σ) (hi : Inst37 σ)
    (hl : Lower σ) (ih : Below Lower σ) : Sharp σ :=
  fun hp ht hn => h.strict hi hl ih hp (fun ha => hn (ha.balanced hi ht))

namespace DirectRead

variable (h : DirectRead σ n a W u i j)
include h

theorem small_balance (ih : Below BalanceStep σ)
    (hs : Slice σ τ W u (a i) (a j) (triple σ u (a i) (a j))) : Aligned τ := by
  obtain ⟨m,hm,_⟩ := h.smaller hs
  exact ih τ hs.clean (by have := hs.rank; omega) m a hm

theorem aligned (ih : Below BalanceStep σ) : Aligned σ := by
  obtain ⟨τ,hs⟩ := h.direct.slice h.inst (by have := h.big; omega) h.perm (triple σ u (a i) (a j))
  exact hs.aligned h.inst h.direct h.perm (h.small_balance ih hs)

theorem strict (ih : Below BalanceStep σ) (hp : 20 ≤ phi11 σ)
    (hs : Slice σ τ W u (a i) (a j) (triple σ u (a i) (a j)))
    {b : Bool} (he : Exterior σ ρ W u (a i) (a j) b) : Strict ρ := by
  have ha := h.small_balance ih hs
  have hn := he.not_aligned hs h.inst h.direct h.perm ha
  have hd := he.rank
  have hh := he.price
  by_cases hv : 16 ≤ phi11 ρ
  · exact (ih ρ he.clean (by omega)).strict he.clean (h.lowerIH _ he.clean (by omega))
      (fun _ hi _ => h.lowerIH _ hi (by omega)) hv hn
  have eq := phi_even11 ρ
  have hq : phi11 σ = 20 := by omega
  have hm := h.index
  have bound := phi_le h.fit.inst
  have ne : σ.Re.length ≠ σ.Fp.length := fun e => h.direct.rel.not_free (independent_free h.inst e)
  rw [phi11,h.inst.noAux] at hq
  have hf := h.perm.length_eq
  simp only [List.length_cons] at hf
  have len : W.length = 5 := by omega
  have hp' := hs.rank
  have rel : ¬Relates ρ ρ.Re := by
    rw [he.real]
    intro hr
    have ho := (he.view.relation (List.Subset.refl _)).mp hr
    exact ha.no_five hs.clean (by rw [hs.real,List.length_cons]; omega) len
      ((hs.view.relation (List.Subset.refl _)).mpr ho)
  exact Classical.byContradiction fun ht => hn
    (aligned_fourteen he.clean (by omega) (by rw [he.real,len]) rel ht)

theorem and_input (ih : Below BalanceStep σ) (hp : 20 ≤ phi11 σ) : AndInput n i := by
  obtain ⟨τ,hs⟩ := h.direct.slice h.inst (by omega) h.perm (triple σ u (a i) (a j))
  obtain ⟨η,ht⟩ := h.direct.slice h.inst (by omega) h.perm (!triple σ u (a i) (a j))
  obtain ⟨ρ,he⟩ := ht.exterior h.inst (by omega) h.direct.rel h.perm
  exact h.and_of_strict hs ht he (h.strict ih hp hs he)

theorem hit (ih : Below BalanceStep σ) (hp : 20 ≤ phi11 σ) : HitTriangle σ n a :=
  ⟨_,h.left,_,h.right,_,h.direct,h.unread,h.and_input ih hp,h.swap.and_input ih hp⟩

end DirectRead

#print axioms DirectRead.hit
#print axioms DirectRead.aligned

end KnuthNet
