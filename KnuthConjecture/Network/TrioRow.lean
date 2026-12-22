import KnuthConjecture.Network.TrioConflict

set_option autoImplicit false

/-! # The surviving positions of a four-term row -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace Trio
variable (h : Trio σ n a q i j u r)
include h

theorem rows : SupportRows n q [r] (n.R.erase r) := by
  refine ⟨h.turn.aux,List.perm_cons_erase h.turn.row,?_⟩
  intro z hz
  have off (l) (hl : l ∈ n.X) : z l = false :=
    hz _ (fun e => h.fit.run.lin.out e hl)
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,par_perm h.row]
  simp [parityOver,off _ h.left,off _ h.right,off _ h.third]

theorem none : n.soleInputs r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l hl
  obtain ⟨hr,hx,hd⟩ := privateInputs.mem.mp hl
  have := hd.symm.trans (h.heavy l hr hx)
  omega

theorem savings : saving n q r = n.d q + 1 := by
  have len : r.length = 4 := h.row.length_eq
  have ne := h.basic.normal.distinct _ h.turn.row
  have cnt := count_once ne (h.row.mem_iff.mpr List.mem_cons_self)
  have pos : 0 < n.d q := List.count_pos_iff.mpr
    (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,h.turn.row,h.row.mem_iff.mpr List.mem_cons_self⟩))
  change (r.length - 2) + (n.d q - r.count q) + (n.soleInputs r).length = _
  rw [h.none,len,cnt];simp;omega

theorem odd : ¬EvenPort σ n q := by
  rintro ⟨z,hz,all,steady⟩
  have eq := (h.label.trans (((h.reads _ h.left).2.xor
    (h.reads _ h.right).2).xor (h.reads _ h.third).2)).symm.agree (base σ)
      (dom_translate (base σ) hz) (steady _ (base σ))
  simp [coord,xorDir,all _ h.real,all _ h.swap.real,all _ h.rotate.swap.real] at eq

theorem staged_x (after : AfterGate σ n a g H L) :
    omitNames [q,g.dst] (n.staged q g r H).X = n.X := by
  have off : omitNames [q,g.dst] n.X = n.X := by
    refine List.filter_eq_self.mpr fun i hi => ?_
    have ne : i ≠ g.dst := fun e => h.fit.run.chain.sep (List.mem_append_left _ hi)
      (mem_ids.mpr ⟨_,after.gate,e.symm⟩)
    simp [h.fit.run.lin.sep hi h.turn.aux,ne]
  change omitNames [q,g.dst] (g.dst :: q :: omitNames (n.soleInputs r) n.X) = _
  rw [h.none]
  simpa [omitNames] using off

theorem staged_d (after : AfterGate σ n a g H L) (nil : L = []) (hw : w ∈ r)
    (hx : w ∈ n.X) (off : ¬g.reads w) : (n.staged q g r H).d w = 1 := by
  have hx' := mem_omit.mp (show w ∈ omitNames [q,g.dst] (n.staged q g r H).X by
    rw [h.staged_x after];exact hx)
  rw [Net.degree _ (List.mem_append_left _ hx'.1)]
  have he := h.turn.one h.basic _ (List.mem_append_left _ hx) hw
  rw [h.heavy w hw hx,Net.degree _ (List.mem_append_left _ (List.mem_cons_of_mem _ hx))] at he
  change 2 = (n.R.erase r).flatten.count w + (refs n.G n.o).count w + 1 at he
  rw [(refs_perm after.perm _).count_eq,nil,List.nil_append,refs,List.count_cons,List.count_cons] at he
  simp only [beq_iff_eq,ite_eq_right (Ne.symm (fun e => off (.inl e) : w ≠ g.a)),
    ite_eq_right (Ne.symm (fun e => off (.inr e) : w ≠ g.b)),Nat.add_zero] at he
  change (n.R.erase r).flatten.count w + (refs H n.o).count w = 1
  omega

end Trio
end KnuthNet
