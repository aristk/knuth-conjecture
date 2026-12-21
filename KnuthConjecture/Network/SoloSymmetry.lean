import KnuthConjecture.Network.SwitchGate

set_option autoImplicit false

/-! # An independent sign rules out answer-complementing translations -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

theorem _root_.KnuthChart.Solo.no_anti {v : Bits} (h : Solo σ i v) (hi : Inst37 σ)
    (hp : 16 ≤ phi11 σ) : ¬Anti σ := by
  obtain ⟨τ,ht,hr,_,pt,view,_,hb⟩ := h.drop hi (by omega) (List.perm_cons_erase h.real)
    false (bias σ)
  obtain ⟨x,hx,yes⟩ := (accepts_point (inst11_of_inst37 ht)).mp ((inst11_of_inst37 ht).accepts (by omega))
  have zero := (target_iff (inst11_of_inst37 ht) x).mp yes
  rw [hr] at zero
  have deny (y : Bits) (he : ∀ t ∈ σ.Re.erase i, y t = x t) : target σ y ≠ true := by
    intro hy
    rw [target_iff (inst11_of_inst37 hi),sum_map_perm_int145 _ (List.perm_cons_erase h.real),
      List.map_cons,List.sum_cons] at hy
    have eq (t) (ht : t ∈ σ.Re.erase i) : term σ y t = term τ x t := by
      simp only [term,signBit,xorDir,view.signs _ ht,he _ ht]
    rw [List.map_congr_left eq] at hy
    cases hm : signBit σ y i <;> simp [term,signZ,hm] at hy <;> omega
  have t1 := Bool.eq_false_iff.mpr (deny x (fun _ _ => rfl))
  have t2 := Bool.eq_false_iff.mpr (deny (xorDir x v) (by
    intro t ht
    obtain ⟨ne,mem⟩ := hi.normal.Renodup.mem_erase_iff.mp ht
    simp [xorDir,h.rest _ mem ne]))
  rintro ⟨w,hw,ha⟩
  have dx := view.sub _ hx
  have eq := ha _ dx
  have eq' := ha _ (dom_translate dx h.shift)
  rw [t1,Bool.false_xor] at eq
  rw [t2,Bool.false_xor,show xorDir (xorDir x v) w = xorDir (xorDir x w) v by
    funext j;simp [xorDir,Bool.xor_comm,Bool.xor_left_comm]] at eq'
  exact h.exclusive hi eq eq'

theorem Equality.smaller_symmetry (h : Equality σ n a) (ih : Below RankClaims σ) (step : SymmetryStep σ)
    (hb : Balanced σ) (hp : 18 ≤ phi11 σ) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length)
    (hs : ∃ t v, Solo σ t v) (ha : AndPorts n) : Symmetry σ n a := by
  by_cases hh : 22 ≤ phi11 σ
  · exact step hh (balanced_free h.fit.inst hb) n a h ha
  have := phi_le h.fit.inst
  have := phi_even11 σ
  by_cases hf : 6 ≤ σ.Fp.length
  · rw [phi11,h.inst.noAux] at hp hh
    exact h.symmetry_four (by rw [phi11,h.inst.noAux];omega) (balanced_free h.fit.inst hb) (by omega)
  by_cases he : σ.Re.length = 5
  · exact h.five_inputs ih.sharp (by omega) he hb
  obtain ⟨t,v,hs⟩ := hs
  have h5 : 5 ≤ σ.Fp.length := by omega
  have : σ.Fp.length ≤ σ.Re.length := Nat.le_trans h.span.length h.read_count
  rw [phi11,h.inst.noAux] at hp
  exact h.six_inputs (by omega) (by omega) hb hs ha

end KnuthNet
