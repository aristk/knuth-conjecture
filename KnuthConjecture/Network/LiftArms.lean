import KnuthConjecture.Network.IdentifyAux

set_option autoImplicit false

/-! # Recovering the two private corrections of a lifted AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {s : Row} {K : Rows}

namespace LiftRows
variable (h : LiftRows σ τ n a m d f u i j x y g e c ρ W H L r s K)
include h

theorem stable_aux (hq : q ∈ n.U) (qi : q ≠ i) (qe : q ≠ e) : Steady σ n x q := by
  rcases List.mem_append.mp hq with hx | hy
  · exact fun _ hz => h.stays hz hx qi
  by_cases eq : q = c
  · exact eq.symm ▸ h.fixed_right
  have hm := (List.mem_erase_of_ne eq).mpr ((List.mem_erase_of_ne qe).mpr hy)
  exact fun _ hz => h.quiet (h.lin.square.det.mem hm) hz

theorem together {a' : Row} (hr : a' ∈ n.R) : i ∈ a' ↔ e ∈ a' := by
  have hk (t) (ht : t ∈ a') (ne : t ≠ i) (nd : t ≠ e) :
      n.v σ.x0 t = n.v (xorDir σ.x0 x) t :=
    h.stable_aux (h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,hr,ht⟩)) ne nd _ (base σ)
  have he (t) (ht : t ∈ a') (hv : n.v σ.x0 t ≠ n.v (xorDir σ.x0 x) t)
      (hs : ∀ l ∈ a', l ≠ t → n.v σ.x0 l = n.v (xorDir σ.x0 x) l) : False := by
    have eq : parityOver a' (n.v σ.x0) = parityOver a' (n.v (xorDir σ.x0 x)) :=
      (h.fit.run.holds _ hr).eq (base σ) (dom_translate (base σ) h.first.shift)
    have hh : parityOver (a'.erase t) (n.v σ.x0) =
        parityOver (a'.erase t) (n.v (xorDir σ.x0 x)) :=
      par_congr (fun _ hl => hs _ (List.mem_of_mem_erase hl)
        (((h.basic.normal.distinct _ hr).mem_erase_iff.mp hl).1))
    rw [par_perm (List.perm_cons_erase ht),par_perm (List.perm_cons_erase ht) (n.v (xorDir σ.x0 x))] at eq
    change xor _ (parityOver (a'.erase t) (n.v σ.x0)) = xor _ _ at eq
    rw [hh] at eq
    exact hv (Bool.xor_left_inj.mp eq)
  constructor
  · intro hi
    apply Classical.byContradiction
    exact fun hn => he i hi (h.changed (base σ)) (fun l hl ne => hk l hl ne (fun q => hn (q ▸ hl)))
  intro hx
  apply Classical.byContradiction
  exact fun hn => he e hx (h.change_aux h.pack (base σ))
    (fun l hl ne => hk l hl (fun q => hn (q ▸ hl)) ne)

theorem private_end : PrivateEnd n e r := by
  have he := h.auxiliary h.pack
  have er := (h.together h.row).mp h.ir
  refine ⟨he,h.row,er,?_,?_⟩
  · have ne : e ∉ s := fun hm => h.ij ((h.together h.swap.row).mpr hm)
    rw [h.rows.flatten.count_eq,List.flatten_cons,List.flatten_cons,List.count_append,
      List.count_append,count_once (h.basic.normal.distinct _ h.row) er,
      List.count_eq_zero.mpr ne,List.count_eq_zero.mpr h.thin.2]
  have no : e ∉ refs H n.o := fun hm => h.absent hm h.ei
  rw [Net.P,count_ports (show e ∈ n.U from List.mem_append_right _ he),(refs_perm h.perm _).count_eq,h.empty h.pack,
    List.nil_append,refs,List.count_cons,List.count_cons,List.count_eq_zero.mpr no]
  rcases Box.inputs h.ge h.gc h.sep with ⟨ea,eb⟩ | ⟨ea,eb⟩ <;> simp [ea,eb,h.sep.symm]

theorem arm : ∃ q, q ∈ n.U ∧ PrivateShift n q i e r ∧
    Same σ.Dom (n.port q) (fun z => xor (n.v z e) (n.v z i)) := by
  obtain ⟨q,hq⟩ := three_perm h.thin.1 h.private_end.mem h.ir
    (h.fit.run.lin.sep h.input h.private_end.aux).symm
  have pr : r.Perm [q,e,i] := hq.trans (by grind)
  have hu := h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,h.row,pr.mem_iff.mpr (by simp : q ∈ [q,e,i])⟩)
  exact ⟨_,hu,⟨h.private_end,h.input,pr,h.budget.1⟩,h.fit.run.row_xor h.row pr⟩

theorem lift : ∃ q, Conditional σ ρ n a W u i j q e c g r s K := by
  obtain ⟨q,hq,hl,el⟩ := h.arm
  obtain ⟨p,hp,hr,er⟩ := h.swap.arm
  have same : Same σ.Dom (n.port q) (n.port p) := by
    refine el.trans (Same.trans ?_ er.symm)
    obtain ⟨b,hb⟩ := h.matched h.pack
    exact ⟨b,fun z hz => (xor_exchange _ _ _ _).trans (hb _ hz)⟩
  have eq := h.opt.distinct_wires h.nonzero h.basic hq hp same
  subst p
  have form : FirstAnd n g := by
    have he : e ∈ n.U := List.mem_append_right _ hl.end'.aux
    have hc : c ∈ n.U := List.mem_append_right _ hr.end'.aux
    refine ⟨h.gate,h.conj,?_,?_⟩ <;>
      rcases Box.inputs h.ge h.gc h.sep with ⟨ea,eb⟩ | ⟨ea,eb⟩ <;> simp [ea,eb,he,hc]
  refine ⟨_,h.toMainCase,hl,hr,⟨hl.end',hr.end',form,h.ge,h.gc,h.sep,h.rows⟩,
    h.unread,h.group,⟨_,h.mobile⟩,h.equal,?_,?_⟩
  · refine (el.restrict h.equal.sub).trans (Same.trans ?_
      ((h.reads _ h.input).2.restrict h.equal.sub))
    obtain ⟨b,hb⟩ := h.toLiftPair.swap.fixed h.equal.flip
    exact Same.of_phase (b := b) fun v hv => congrArg (fun t => xor t (n.v v i)) (hb _ hv)
  refine (er.restrict h.equal.sub).trans (Same.trans ?_
    ((h.reads _ h.swap.input).2.restrict h.equal.sub))
  obtain ⟨b,hb⟩ := h.fixed h.equal
  exact Same.of_phase (b := b) fun v hv => congrArg (fun t => xor t (n.v v j)) (hb _ hv)

end LiftRows

theorem LiftPair.conditional (h : LiftPair σ τ n a m d f u i j x y g e c) (pack : Packed n) :
    ∃ ρ W q r s K, Conditional σ ρ n a W u i j q e c g r s K ∧ Balanced ρ := by
  obtain ⟨ρ,W,H,L,hc⟩ := h.prune
  obtain ⟨r,s,K,hr⟩ := hc.rows pack
  obtain ⟨q,hq⟩ := hr.lift
  exact ⟨_,_,_,_,_,_,hq,hc.budget.2.2.2.2⟩

#print axioms LiftPair.conditional
end KnuthNet
