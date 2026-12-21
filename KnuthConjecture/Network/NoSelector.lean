import KnuthConjecture.Network.OneReader

set_option autoImplicit false

/-! # Eliminating selectors by installing the unshifted sum -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem ControlLink.impossible (h : ControlLink σ n a q e x y) : False := by
  have low : n.d e ≤ 2 := by
    apply Classical.byContradiction
    intro hn
    exact (show FunctionalPair σ n a e x y from ⟨h.toMainCase,h.aux,by omega,h.left,h.right,
      h.ne,h.val⟩).no_and h.reader
  obtain ⟨A,ha,ac,ae⟩ := h.reader
  have pos := List.count_pos_iff.mpr (ae.refs ha n.o)
  rw [n.degree (List.mem_append_right _ h.aux)] at low
  have high : 2 ≤ n.d e := by
    rw [n.degree (List.mem_append_right _ h.aux)]
    have := List.count_pos_iff.mpr (h.fit.run.lin.square.det.mem h.aux)
    omega
  obtain ⟨L,hl,el,ql⟩ := h.shared
  have unique (s) (hs : s ∈ n.R) (ne : s ≠ L) : e ∉ s := by
    intro mem
    rw [(List.perm_cons_erase hl).flatten.count_eq,List.flatten_cons,List.count_append] at low
    have := List.count_pos_iff.mpr el
    have := List.count_pos_iff.mpr (List.mem_flatten.mpr
      ⟨_,(List.mem_erase_of_ne ne).mpr hs,mem⟩)
    omega
  obtain ⟨I,J,sup⟩ := h.fit.run.support h.aux
  have member : L ∈ I := by
    obtain ⟨s,hs,es⟩ := List.mem_flatten.mp (sup.iso.mem h.aux)
    have eq : s = L := Classical.byContradiction (fun ne => unique _ (sup.row hs) ne es)
    exact eq ▸ hs
  have cnt := sup.iso.two h.other (List.mem_flatten.mpr ⟨_,member,ql⟩) h.diff
  rw [(List.perm_cons_erase member).flatten.count_eq,List.flatten_cons,List.count_append,
    count_once (h.basic.normal.distinct _ hl) ql] at cnt
  obtain ⟨s,hs,_⟩ := List.mem_flatten.mp (List.count_pos_iff.mp
    (by omega : 0 < (I.erase L).flatten.count q))
  have hs' := List.mem_of_mem_erase hs
  have nd := (h.fit.run.lin.square.rows.perm sup.perm).sublist (List.sublist_append_left I J)
  have ne := (nd.mem_erase_iff.mp hs).1
  obtain ⟨k,run,hx,hv,hg,he,_,hp,hy,_,up,_⟩ :=
    (sup.pivot h.fit.run hs').install h.fit.run h.basic h.left h.right h.val
  have := up (unique _ (sup.row hs') ne)
  obtain ⟨m,hm,mv,gl⟩ := h.redesign run hx hv hg he hp
  have ey := gl.keep _ hy (by omega)
  have mx := gl.inputs.trans hx
  have pair : FunctionalPair σ m a e x y := ⟨hm,ey,by
    rw [gl.degree (List.mem_append_right _ ey)];omega,mx.symm ▸ h.left,mx.symm ▸ h.right,h.ne,
    by rw [Net.port,mv];exact h.val⟩
  exact pair.no_and ⟨A,by rw [gl.gates,hg];exact ha,ac,ae⟩


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem no_selector (pack : Packed n) (hs : VisibleSelector τ k a u x y z' c A B)
    (hy : c ∈ k.Y) : False := by
  obtain ⟨_,_,hl⟩ := (h.selector_link pack hs hy).2
  exact hl.impossible

theorem paired_gate (pack : Packed n) : ¬SeparateAnd k := by
  intro sep
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := h.smaller.visible_selector sep h.obstruction
  exact h.no_selector pack hs (h.row_mixer pack hs.input hs.left hs.qi hs.mixer (hs.not_aux sep)).1

end PairTrace

#print axioms PairTrace.paired_gate
end KnuthNet
