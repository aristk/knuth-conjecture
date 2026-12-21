import KnuthConjecture.Network.StageDrop

set_option autoImplicit false

/-! # The private defining row and its unused primary readings -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def Net.unpaired (n : Net) (q : Nat) (g : Box) (r : Row) (H : Program) (e : Nat) (s : Row) :=
  let k := n.staged q g r H
  {k with Y := k.Y.erase e,R := k.R.erase s}

theorem SupportRows.apart (hs : SupportRows n q I J) (run : Lin n.X n.Y n.R n.P)
    (hr : r ∈ I) (pe : PrivateEnd n e r₂) (ne : e ≠ q) : r ≠ r₂ := fun eq =>
  (List.nodup_append.mp (hs.perm.nodup_iff.mp run.square.rows)).2.2 _ hr _ (hs.other pe ne) eq

namespace AfterGate
variable (h : AfterGate σ n a g H L)
include h

theorem staged_end (hs : SupportRows n q I J) (hr : r ∈ I) (gq : g.reads q)
    (ge : g.reads e) (ne : e ≠ q) (pe : PrivateEnd n e r₂) :
    let k := n.unpaired q g r H e r₂
    Stage σ n q g H k ∧ Earns n k q (saving n q r + L.length + (r₂.length - 2)) := by
  let k := n.staged q g r H
  have pv := hs.pivot h.fit.run hr
  have st := h.staged pv
  have nr := hs.apart h.fit.run.lin hr pe ne
  have he : e ∈ k.Y := (List.mem_erase_of_ne ne).mpr pe.aux
  have row : r₂ ∈ k.R := (List.mem_erase_of_ne nr.symm).mpr pe.row
  have off : e ∉ (k.R.erase r₂).flatten := by
    intro hm
    obtain ⟨s,hk,es⟩ := List.mem_flatten.mp hm
    obtain ⟨diff,hk⟩ := st.run.lin.square.rows.mem_erase_iff.mp hk
    exact diff (pe.only (List.mem_of_mem_erase hk) es)
  have no := h.omit_gate ge (show PrivateWire n e from .inl ⟨_,pe⟩).once
  apply st.drop_row he row (h.private_partner pe h.gate h.conj gq ge ne.symm) off
    (fun e => no (mem_ports.mp e).1)
  unfold Earns
  rw [← Nat.add_assoc]
  exact Nat.le_of_eq (h.staged_price pv gq)

theorem omit_end (hs : SupportRows n q I J) (hr : r ∈ I) (gq : g.reads q)
    (ge : g.reads e) (ne : e ≠ q) (pe : PrivateEnd n e r₂) :
    ∃ k, Stage σ n q g H k ∧ Earns n k q (saving n q r + L.length + (rowWeight n r₂ - 2)) := by
  let k := n.unpaired q g r H e r₂
  obtain ⟨st,fee⟩ := h.staged_end hs hr gq ge ne pe
  have wide := h.basic.normal.wide _ pe.row
  by_cases none : n.soleInputs r₂ = []
  · exact ⟨_,st,fee.mono (by change _ + (_ + (n.soleInputs r₂).length - 2) ≤ _;rw [none];simp)⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ none
  obtain ⟨im,ix,id⟩ := privateInputs.mem.mp hi
  change n.d i = 1 at id
  have eq := n.degree (List.mem_append_left _ ix)
  rw [(List.perm_cons_erase pe.row).flatten.count_eq,List.flatten_cons,List.count_append,id] at eq
  have := List.count_pos_iff.mpr im
  have zero := List.count_eq_zero.mp (show (n.R.erase r₂).flatten.count i = 0 by omega)
  have nr := hs.apart h.fit.run.lin hr pe ne
  have hx : i ∈ k.X := by
    have off : i ∉ n.soleInputs r := fun e => zero (List.mem_flatten.mpr
      ⟨_,(List.mem_erase_of_ne nr).mpr (hs.row hr),(privateInputs.mem.mp e).1⟩)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_omit.mpr ⟨ix,off⟩))
  have hi' : i ∉ k.L := by
    intro mem
    rcases List.mem_append.mp mem with row | port
    · obtain ⟨s,hk,si⟩ := List.mem_flatten.mp row
      obtain ⟨diff,hk⟩ := (h.fit.run.lin.square.rows.erase r).mem_erase_iff.mp hk
      exact zero (List.mem_flatten.mpr
        ⟨_,(List.mem_erase_of_ne diff).mpr (List.mem_of_mem_erase hk),si⟩)
    exact List.count_eq_zero.mp (show (refs n.G n.o).count i = 0 by omega)
      (h.covers (mem_ports.mp port).1)
  obtain ⟨l,hl,f⟩ := st.paid h hx ix hs.aux hi' fee
  have := h.sole_count pe.row
  refine ⟨_,hl,f.mono ?_⟩
  change _ + (_ + (n.soleInputs r₂).length - 2) ≤ _
  omega

end AfterGate
end KnuthNet
