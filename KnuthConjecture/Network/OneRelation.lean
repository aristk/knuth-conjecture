import KnuthConjecture.Network.SixFrame
import KnuthConjecture.Network.Solo

set_option autoImplicit false

/-! # Shifts when there is a unique relation -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {u v : Nat} {W : List Nat}

theorem Relates.move (h : Relates σ W) (hi : Inst37 σ)
    (len : σ.Re.length = σ.Fp.length + 1)
    (hu : u ∈ W) (hv : v ∈ σ.Re) (ne : u ≠ v) :
    ∃ z, Shift σ z ∧ z v = true ∧ z u = W.contains v ∧
      ∀ t ∈ σ.Re, t ≠ u → t ≠ v → z t = false := by
  have pm := List.perm_cons_erase hu
  have rel := h.perm pm
  have perm := List.perm_cons_erase (h.real _ hu)
  have free := rel.basis hi perm (by rw [List.length_erase_of_mem (h.real _ hu)];omega)
  obtain ⟨x,hx,h0⟩ := free (fun _ => false)
  obtain ⟨y,hy,h1⟩ := free (unitDir v)
  let z := xorDir x y
  have hz : Shift σ z := difference_direction hx hy
  have on_erase {t} (ht : t ∈ σ.Re.erase u) : z t = unitDir v t := by
    simp [z,xorDir,h0 _ ht,h1 _ ht]
  refine ⟨z,hz,by rw [on_erase ((List.mem_erase_of_ne ne.symm).mpr hv)];simp [unitDir],?_,?_⟩
  · have eq := rel.direction hz
    change xor (z u) (parityOver (W.erase u) z) = false at eq
    rw [bxor_false145 eq,par_congr (fun t ht => on_erase (t := t) (by
      obtain ⟨ht',ht⟩ := h.nd.mem_erase_iff.mp ht
      exact (List.mem_erase_of_ne ht').mpr (h.real _ ht))),count_unit]
    by_cases mem : v ∈ W
    · rw [count_once (h.nd.erase u) ((List.mem_erase_of_ne ne.symm).mpr mem)]
      simp [mem]
    rw [List.count_eq_zero.mpr (fun e => mem (List.mem_of_mem_erase e))]
    simp [mem]
  intro t ht nt nv
  rw [on_erase ((List.mem_erase_of_ne nt).mpr ht)]
  simp [unitDir,nv]

theorem Relates.outside_solo (h : Relates σ W) (hi : Inst37 σ)
    (len : σ.Re.length = σ.Fp.length + 1) (hw : W ≠ []) (hv : v ∈ σ.Re)
    (no : v ∉ W) : ∃ z, Solo σ v z := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hw
  obtain ⟨z,hz,vz,uz,off⟩ := h.move hi len hu hv (fun he => no (he ▸ hu))
  refine ⟨_,hv,hz,vz,?_⟩
  intro t ht ne
  by_cases eq : t = u
  · rw [eq,uz];simp [no]
  exact off t ht eq ne

end KnuthChart
