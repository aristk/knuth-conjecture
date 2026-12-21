import KnuthConjecture.Network.LiftAux

set_option autoImplicit false

/-! # Exchanging an input and an auxiliary using a witnessed change -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

theorem Lin.swap_bit (h : Lin X Y R P) (hi : i ∈ X) (he : e ∈ Y)
    (hr : ∀ r ∈ R, parityOver r z = false) (hz : z i = true) (hv : z e = true)
    (hu : ∀ l ∈ X, l ≠ i → z l = false) :
    Lin (e :: X.erase i) (i :: Y.erase e) R P := by
  have hp : (X ++ Y).Perm ((e :: X.erase i) ++ (i :: Y.erase e)) := by
    refine ((((List.perm_cons_erase he).append_left X).trans List.perm_middle).trans ?_)
    exact ((List.perm_cons_erase hi).append_right _ |>.trans List.perm_middle.symm).cons _
  refine ⟨hp.nodup_iff.mp h.names,fun _ hl => hp.mem_iff.mp (h.rows _ hl),
    fun _ hl => hp.mem_iff.mp (h.ports _ hl),⟨(List.nodup_append.mp (hp.nodup_iff.mp h.names)).2.1,
      h.square.size.trans (List.perm_cons_erase he).length_eq,?_⟩⟩
  intro w hw hr'
  have out (l) (hl : l ∈ X) (ne : l ≠ i) : w l = false :=
    hw _ (fun hf => h.avoid hl (List.mem_of_mem_erase ((List.mem_cons.mp hf).resolve_left ne)))
  cases eq : w i with
  | false =>
    apply h.square.det _ _ hr'
    intro l hl
    by_cases ne : l = i
    · exact ne.symm ▸ eq
    exact hw _ (fun hm => hl (List.mem_of_mem_erase ((List.mem_cons.mp hm).resolve_left ne)))
  | true =>
    have same := h.unique (x := w) (y := z) (fun l hl => by
      by_cases ne : l = i
      · rw [ne,eq,hz]
      rw [out _ hl ne,hu _ hl ne]) (fun r he => (hr' _ he).trans (hr _ he).symm)
      e (List.mem_append_right _ he)
    exact (Bool.false_ne_true ((hw _ (by simp [(h.sep hi he).symm,
      h.square.cols.not_mem_erase])).symm.trans (same.trans hv))).elim

theorem split_single_column (hr : R.flatten.count i = 1) :
    ∃ r S, R.Perm (r::S) ∧ i ∈ r ∧ i ∉ S.flatten := by
  obtain ⟨r,he,hi⟩ := List.mem_flatten.mp (List.count_pos_iff.mp (show 0 < R.flatten.count i by omega))
  have hp := List.perm_cons_erase he
  rw [hp.flatten.count_eq,List.flatten_cons,List.count_append] at hr
  have := List.count_pos_iff.mpr hi
  exact ⟨_,_,hp,hi,List.count_eq_zero.mp (by omega)⟩

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

theorem change_aux (pack : Packed n) (hz : σ.Dom z) :
    n.v z e ≠ n.v (xorDir z x) e := by
  have hu : e ∈ n.U := List.mem_append_right _ (h.auxiliary pack)
  obtain ⟨hv,ei,ej⟩ := (h.equal.dom _).mp (base ρ)
  intro eq
  exact h.varies hv ei ej ((h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ hu).steady
    h.first.shift hz eq _ hv)

theorem exchange (pack : Packed n) :
    Lin (c::e::(n.X.erase i).erase j) (j::i::(n.Y.erase e).erase c) n.R [] := by
  have hl : Lin n.X n.Y n.R [] := ⟨h.fit.run.lin.names,h.fit.run.lin.rows,
    by simp,h.fit.run.lin.square⟩
  have swapped := hl.swap_bit h.input (h.auxiliary pack)
    (z := xorDir (n.v σ.x0) (n.v (xorDir σ.x0 x)))
    (fun _ hr => h.fit.run.holds.diff (base σ) (dom_translate (base σ) h.first.shift) hr)
    (bne_iff_ne.mpr (h.changed (base σ))) (bne_iff_ne.mpr (h.change_aux pack (base σ)))
    (fun _ hl he => by simp [xorDir,h.stays (base σ) hl he])
  have ji := h.ne.symm
  have ce := h.sep.symm
  have je := h.fit.run.lin.sep h.swap.input (h.auxiliary pack)
  have ci := (h.fit.run.lin.sep h.input (h.swap.auxiliary pack)).symm
  have hh := swapped.swap_bit (i := j) (e := c)
    (List.mem_cons_of_mem _ ((List.mem_erase_of_ne ji).mpr h.swap.input))
    (List.mem_cons_of_mem _ ((List.mem_erase_of_ne ce).mpr (h.swap.auxiliary pack)))
    (z := xorDir (n.v σ.x0) (n.v (xorDir σ.x0 y)))
    (fun _ hr => h.fit.run.holds.diff (base σ) (dom_translate (base σ) h.second.shift) hr)
    (bne_iff_ne.mpr (h.swap.changed (base σ))) (bne_iff_ne.mpr (h.swap.change_aux pack (base σ)))
    (by
      intro q hq ne
      rcases List.mem_cons.mp hq with rfl | hm
      · simp [xorDir,h.swap.fixed_right _ (base σ)]
      simp [xorDir,h.swap.stays (base σ) (List.mem_of_mem_erase hm) ne])
  simpa [List.erase_cons,je.symm,ci.symm] using hh

end LiftCore
end KnuthNet
