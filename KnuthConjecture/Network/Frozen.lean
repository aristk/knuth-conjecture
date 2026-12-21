import KnuthConjecture.Network.ProjectedSum

set_option autoImplicit false

/-! # Translating the constant contribution of a restriction -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {w y : Bits} {H : Prop}

/-- Exactly the old signs that have become constants. -/
structure Frozen (σ τ : State145) (W : List Nat) : Prop where
  nd : W.Nodup
  sub : W ⊆ σ.Re
  mem : ∀ i ∈ σ.Re, i ∈ W ↔ Fixed τ.Dom (coord i)

/-- The translation keeps all relative phases within a nonconstant group. -/
def Coherent (σ τ : State145) (z : Bits) : Prop :=
  ∀ i ∈ σ.S, ∀ j ∈ τ.S, Same τ.Dom (coord i) (coord j) → z i = z j

def offset (σ τ : State145) (W : List Nat) : Int :=
  bias τ - (W.map (term σ τ.x0)).sum

def movedBias (σ τ : State145) (W : List Nat) (z : Bits) : Int :=
  offset σ τ W + (W.map (term σ (xorDir τ.x0 z))).sum

theorem Coordinates.real (h : Inst37 σ) : Coordinates σ σ.Re := by
  have hi := inst11_of_inst37 h
  refine ⟨h.normal.Renodup,fun _ hz => hz.zero_of_real h,?_,?_⟩
  · intro i he
    obtain ⟨p,hp,ho⟩ := hi.nonzero i (h.normal.realSub i he)
    exact ⟨_,generator σ hp,ho⟩
  intro i he j hj ne
  obtain ⟨p,hp,ho⟩ := hi.distinct i (h.normal.realSub i he) j (h.normal.realSub j hj) ne
  exact ⟨_,generator σ hp,ho⟩

namespace Frozen

theorem exists_list (hi : Inst11 σ) (τ : State145) : ∃ W, Frozen σ τ W := by
  classical
  exact ⟨σ.Re.filter fun i => decide (Fixed τ.Dom (coord i)),hi.pre.Renodup.filter _,
    List.filter_sublist.subset,fun i he => by simp [he]⟩

variable (h : Frozen σ τ W)
include h

theorem absent (ht : Inst11 τ) (he : i ∈ W) : i ∉ τ.S :=
  fun hi => varying_coord ht hi ((h.mem _ (h.sub he)).mp he)

theorem unfixed (ht : Inst11 τ) (hj : j ∈ τ.S) (hs : Same τ.Dom (coord i) (coord j)) :
    i ∉ W :=
  fun he => varying_coord ht hj (hs.symm.fixed ((h.mem _ (h.sub he)).mp he))

theorem choose (hi : Inst11 σ) (ht : Inst11 τ) (sub : τ.S ⊆ σ.S)
    (hp : Phases σ τ) (w : Bits) :
    ∃ z, Shift σ z ∧ Coherent σ τ z ∧ ∀ i ∈ W, z i = w i := by
  let x := fun i => if i ∈ W then w i else false
  obtain ⟨z,hz,he⟩ := hp x
  refine ⟨z,hz,?_,?_⟩
  · intro i hi j hj hs
    have := he.same ht hi (sub hj) hs
    simpa [xorDir,x,h.unfixed ht hj hs,show j ∉ W from fun e => h.absent ht e hj] using this
  intro i hm
  have he := he.fixed ht (hi.pre.realSub i (h.sub hm)) ((h.mem _ (h.sub hm)).mp hm)
  simpa [xorDir,x,hm] using (bxor_false145 he).symm

theorem score_eq (hi : Inst37 σ) (ht : X11.Trail H σ τ) (hz : Coherent σ τ z) (hv : τ.Dom v) :
    score σ (xorDir v z) % 3 =
      (movedBias σ τ W z + (τ.Re.map (term τ (xorDir v z))).sum) % 3 := by
  let w := fun i => if i ∈ W then false else z i
  have hs := ht.sub (inst11_of_inst37 hi)
  have hw : Projects σ τ w := by
    intro i he
    have ha : Atom σ (coord i) := atom_iff.mpr (.inr ⟨i,he,.refl _ _⟩)
    rcases atom_iff.mp (hs.atoms _ ha) with hf | ⟨j,hj,hij⟩
    · exact .inl ⟨hf,by simp [w,(h.mem i (real_of_mem hi he)).mpr hf]⟩
    have nj : j ∉ W := fun e => h.absent hs.inst e hj
    exact .inr ⟨j,hj,hij,by simp [w,h.unfixed hs.inst hj hij,nj,hz i he j hj hij]⟩
  have e := hw.sum ht (inst11_of_inst37 hi) hv
  obtain ⟨R,hr⟩ := split_subset hi.normal.Renodup h.nd h.sub
  have hrw := (List.nodup_append.mp (hr.nodup_iff.mp hi.normal.Renodup)).2.2
  have right : τ.Re.map (term τ (xorDir v w)) = τ.Re.map (term τ (xorDir v z)) := by
    apply List.map_congr_left
    intro i he
    have out : i ∉ W := fun e => h.absent hs.inst e (hs.inst.pre.realSub _ he)
    simp [term,signBit,xorDir,w,out]
  have rest : R.map (term σ (xorDir v w)) = R.map (term σ (xorDir v z)) := by
    apply List.map_congr_left
    intro i he
    have out : i ∉ W := fun e => hrw i e i he rfl
    simp [term,signBit,xorDir,w,out]
  have const : W.map (term σ (xorDir v w)) = W.map (term σ τ.x0) := by
    apply List.map_congr_left
    intro i he
    have eq : v i = τ.x0 i := ((h.mem _ (h.sub he)).mp he).eq hv (base τ)
    simp [term,signBit,xorDir,w,eq,he]
  have shifted : W.map (term σ (xorDir v z)) = W.map (term σ (xorDir τ.x0 z)) := by
    apply List.map_congr_left
    intro i he
    have eq : v i = τ.x0 i := ((h.mem _ (h.sub he)).mp he).eq hv (base τ)
    simp [term,signBit,xorDir,eq]
  rw [score,score,sum_map_perm_int145 _ hr,List.map_append,List.sum_append,const,right,rest] at e
  rw [score,sum_map_perm_int145 _ hr,List.map_append,List.sum_append,shifted,movedBias,offset]
  omega

end Frozen

end KnuthChart
