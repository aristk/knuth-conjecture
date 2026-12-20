import KnuthConjecture.LowerBound.Price9

namespace C9
set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
open X11
variable {σ τ : State145} {m d e q t u i j : Nat} {a b c : Bool} {w : Wire}

theorem Fork.drop9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.gate q) (.gate t)) (lt : t < q)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (hj : referencesInput σ.c j = false)
    (reads : ∀ g (hg : g < σ.c.length), Reads σ.c[g] (.inp i) → g = q ∨ g = e ∨ g = u)
    (s : Slice σ τ) (fix : ∀ v, τ.Dom v → gv11 σ.c d v = a)
    (atoms : ∀ l, referencesInput σ.c l = true → l ≠ i → l ≠ j → Atom τ (input11 l))
    (cost : phi11 σ - phi11 τ ≤ 2) : False := by
  let H := fun z : Wire => z = .gate e ∨ z = .gate u ∨ z = .inp i
  have hm := f.hm
  have dm := f.dm
  have em := f.em
  have de := f.ne
  have qd : q < d := pd.ok h.inst.pre.wf
  have ue : u < e := pe.ok h.inst.pre.wf
  have du : d ≠ u := by
    intro eq
    subst u
    exact Nat.ne_of_lt em (f.sole f.swap.dl pe.read)
  have noU (v : Nat) (r : Reads (σ.c[d]'f.dl) (.gate v)) : v ≠ u := by
    intro eq
    subst v
    exact de (only f.swap.dl f.dl pe.read pu r)
  have qu := noU q pd.read
  have tu := noU t pd.swap.read
  have qe : q ≠ e := fun eq => f.noE pd.read (congrArg Wire.gate eq)
  have te : t ≠ e := fun eq => f.noE pd.swap.read (congrArg Wire.gate eq)
  refine save h s H [m,d,e,u,q] ((used σ).erase i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp; omega
  · intro l hl
    simp at hl; omega
  · intro l hl
    have ref := (used_iff h l).mp (List.mem_of_mem_erase hl)
    have ne : l ≠ i := by
      rintro rfl
      have nd : (used σ).Nodup := h.inst.pre.Snodup.filter _
      exact nd.not_mem_erase hl
    exact atoms l ref ne (by rintro rfl; simp [hj] at ref)
  · intro l ref nh
    have ne : l ≠ i := fun e => nh (.inr (.inr (congrArg Wire.inp e)))
    exact .inr ⟨l,(List.mem_erase_of_ne ne).mpr ((used_iff h l).mpr ref),phaseId _ _⟩
  · have le : ((used σ).erase i).length ≤ reads145 σ := List.erase_sublist.length_le
    simp; omega
  · intro k hk
    simp [H] at hk; omega
  · intro k hk nh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨c,fun v hv => by simp [f.eval h,fix v hv]⟩
    · exact .inl ⟨_,fix⟩
    · exact (nh (.inl rfl)).elim
    · exact (nh (.inr (.inl rfl))).elim
    · exact f.freePred h fix pd lt (by simp [H,te,tu])
  · intro k hk nk z read hz
    apply nk
    simp only [List.mem_cons]
    rcases hz with rfl | rfl | rfl
    · exact .inl (f.swap.sole hk read)
    · exact .inr (.inr (.inl (only f.swap.dl hk pe.read pu read)))
    · have := reads k hk read; grind

end C9
