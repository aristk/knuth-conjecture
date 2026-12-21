import KnuthConjecture.Network.Cancelling

set_option autoImplicit false

/-! # Eliminating the exceptional section by a translated paid test -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {F : Int} {W : List Nat}

theorem FiveSection.erase (h : FiveSection σ τ t F W) (hj : j ∈ τ.Re) :
    Coordinates τ (τ.Re.erase j) := by
  have hc := Coordinates.real h.clean
  refine ⟨hc.nd.erase _,?_,fun i hi => hc.nz i (List.mem_of_mem_erase hi),
    fun i hi k hk => hc.sep i (List.mem_of_mem_erase hi) k (List.mem_of_mem_erase hk)⟩
  intro z hz h0
  apply hc.span _ hz
  have other (i) (hi : i ∈ τ.Re) (ne : i ≠ j) := h0 i ((List.mem_erase_of_ne ne).mpr hi)
  intro i hi
  by_cases ne : i = j
  · exact ne ▸ par_left h.relation.nd hj (h.relation.direction hz) other
  exact other i hi ne

/-- On the translated chart the cancelled group can still be read as
one paid linear form. The other four signs now have potential sixteen. -/
theorem FiveSection.impossible (h : FiveSection σ τ t F W) (guard : Guarded σ τ W t) : False := by
  obtain ⟨U,rep,hg⟩ := h.fixed.grouping h.inst h.clean h.trail
  have gain := (h.basis hg guard.1).1
  obtain ⟨A,j,hj⟩ := hg.cancelling (h.redundant hg guard)
  obtain ⟨z,hz,ht,hc⟩ := h.change hg guard.1 A.contains
  let w := xorDir z A.contains
  obtain ⟨ρ,hr⟩ := (h.erase hj.real).present h.sub.inst (xorDir τ.sign w) (movedBias σ τ W w)
  have he : phi11 ρ = 16 := by
    rw [hr.phi,h.four,List.length_erase_of_mem hj.real,h.five]
    rfl
  have test (x) (hx : τ.Dom x) : target ρ x = translated σ z x := by
    apply Bool.eq_iff_iff.mpr
    rw [hr.test,translated,target_iff (inst11_of_inst37 h.inst)]
    have eq := hj.remove h.inst h.clean h.trail h.fixed hx hc
    have eg : (fun i => signZ (xor (xorDir τ.sign w i) (x i))) = term τ (xorDir x w) := by
      funext i
      simp [term,signBit,xorDir,Bool.xor_comm,Bool.xor_left_comm]
    rw [eg]
    exact (congrArg (· = (0 : Int)) eq.symm).to_iff
  obtain ⟨m,run,ha,_,fee⟩ := h.run hr.inst hr.points hz ht (by omega) test
  have paid : Grant ρ m (coord j) := by
    refine ⟨hr.inst,run,coordinateEvaluation_boolLinear _,fun i hi => ?_⟩
    have sub (x) := (hr.points x).mp
    rcases atom_iff.mp (ha i hi) with e | ⟨k,hk,hk'⟩
    · exact .inl (atom_iff.mpr (.inl (e.restrict sub)))
    by_cases ne : k = j
    · subst k
      exact .inr (hk'.restrict sub)
    exact .inl (atom_iff.mpr (.inr ⟨k,by rw [hr.names]; exact (List.mem_erase_of_ne ne).mpr (real_of_mem h.clean hk),
      hk'.restrict sub⟩))
  have := h.below.lower.extra_input ρ (hr.clean (by omega)) (by rw [hr.rank];exact h.rank) m _ paid
  have := h.price
  omega

theorem Family.ordinary (h : Family σ τ t F) (hf : Frozen σ τ W)
    (many : 3 ≤ W.length) (guard : Guarded σ τ W t) (he : phi11 τ = 14) :
    ¬Relates τ τ.Re := by
  intro hr
  have hs := (h.residual.small (Int.le_of_eq he)).2.1
  have ex : FiveSection σ τ t F W := ⟨h,hf,many,by omega,by omega,hr⟩
  exact ex.impossible guard

theorem Family.exact (h : Family σ τ t F) (hf : Frozen σ τ W)
    (many : 3 ≤ W.length) (guard : Guarded σ τ W t) : F = 0 :=
  h.binding (h.ordinary hf many guard)

#print axioms Family.exact

end KnuthNet
