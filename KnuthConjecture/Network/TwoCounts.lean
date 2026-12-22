import KnuthConjecture.Network.TwinOrigins

set_option autoImplicit false

/-! # Counting the original and the shifted copy of an input together -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {f : Wiring} {e o w : Nat} {G : Program}

private theorem slot {x y : Nat} (ne : i ≠ e)
    (hf : x = i ∨ x = e → y = i) :
    (if (x == i) = true then 1 else 0) + (if (x == e) = true then 1 else 0) ≤
      if (y == i) = true then 1 else 0 := by
  simp only [beq_iff_eq]
  split <;> split <;> split <;> first | decide | grind

theorem count_pair_rewrite (ne : i ≠ e) (out : f o = some w) (hi : f i = some i) (he : f e = some i)
    (keep : ∀ g ∈ G, g.reads i ∨ g.reads e → g.image f ≠ none) :
    (refs G o).count i + (refs G o).count e ≤ (refs (rewrite f G) w).count i := by
  have step (x y) (eq : f x = some y) := slot (x := x) (y := y) ne (by
    rintro (rfl | rfl) <;> exact Option.some.inj (eq.symm.trans (by assumption)))
  induction G with
  | nil => simpa [refs,rewrite,List.count_cons] using step _ _ out
  | cons g G ih =>
    have hh := ih (fun _ hm => keep _ (List.mem_cons_of_mem _ hm))
    cases eq : g.image f with
    | none =>
      have miss := not_or.mp (mt (keep _ List.mem_cons_self) (fun e => e eq))
      have ha := not_or.mp miss.1
      have hb := not_or.mp miss.2
      simpa [refs,rewrite,eq,List.count_cons,Ne.symm ha.1,Ne.symm ha.2,
        Ne.symm hb.1,Ne.symm hb.2] using hh
    | some A =>
      obtain ⟨ea,eb,_⟩ := Box.of_image eq
      have := step _ _ ea
      have := step _ _ eb
      rw [show rewrite f (g :: G) = A :: rewrite f G by simp [rewrite,eq]]
      simp only [refs,List.count_cons]
      omega

private theorem row_count {d : Nat → Nat} (ne : i ≠ e)
    (sum : ∀ s ∈ R, ∀ x ∈ s, x = i ∨ x = e → d x = i)
    (short : ∀ s ∈ R, (omitNames [q] s).length < 3 → i ∉ s ∧ e ∉ s)
    (nq : i ≠ q) (eq : e ≠ q) :
    R.flatten.count i + R.flatten.count e ≤ (((R.map (omitNames [q])).filter
      (fun r : Row => decide (3 ≤ r.length))).map (fun r => r.map d)).flatten.count i := by
  have le (s : Row) (hs : s ∈ R) :
      s.count i + s.count e ≤ ((omitNames [q] s).map d).count i := by
    have hm := sum s hs
    clear hs
    induction s with
    | nil => simp [omitNames]
    | cons l s ih =>
      have lo := ih (fun _ h => hm _ (List.mem_cons_of_mem _ h))
      have hh := slot ne (hm l List.mem_cons_self)
      by_cases el : l = q
      · simpa [el,omitNames,List.count_cons,Ne.symm eq,Ne.symm nq] using lo
      simp only [omitNames,List.filter_cons,List.contains_cons,List.contains_nil,Bool.or_false,
        Bool.not_eq_true',beq_eq_false_iff_ne,el,ne_eq,not_false_eq_true,ite_true,List.map_cons,List.count_cons] at *
      omega
  clear sum
  induction R with
  | nil => simp
  | cons s R ih =>
    have hh := ih (fun _ e => short _ (List.mem_cons_of_mem _ e))
      (fun _ e => le _ (List.mem_cons_of_mem _ e))
    simp only [List.flatten_cons,List.count_append,List.map_cons,List.filter_cons]
    split
    · simp only [List.map_cons,List.flatten_cons,List.count_append]
      have := le _ List.mem_cons_self
      omega
    rename_i hn
    obtain ⟨hi,he⟩ := short _ List.mem_cons_self (by simpa using hn)
    simpa [List.count_eq_zero.mpr hi,List.count_eq_zero.mpr he] using hh

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u : Nat}
variable {c d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

theorem kept (pack : Packed n) (hu : e ∈ n.U) (ne : e ≠ q)
    (hg : g ∈ n.G) (he : g.reads e) : g.image f ≠ none := by
  obtain ⟨x,y,hx,hy,_⟩ := h.trace.image h.run.chain h.distinct h.zero hg
    (fun hr => h.packed_at pack hg hr he hu ne)
  simp [Box.image,hx,hy]

theorem counts (pack : Packed n) (hi : i ∈ k.X) (hc : Correction n q r i e)
    (ef : f e = some i) :
    n.d i + n.d e ≤ k.d i + r.count i + r.count e + 2 := by
  obtain ⟨hy,eq⟩ := hc.aux h.row h.opt.run.lin
  have ne := h.opt.run.lin.sep hc.input hy
  have nq := h.opt.run.lin.sep hc.input h.aux
  have ui : i ∈ n.U := List.mem_append_left _ hc.input
  have ue : e ∈ n.U := List.mem_append_right _ hy
  have cnt := count_pair_rewrite (G := n.G) ne h.output (h.identity hi) ef (fun _ hg hr =>
    hr.elim (h.kept pack ui nq hg) (h.kept pack ue eq hg))
  rw [← h.gates] at cnt
  obtain ⟨L,hL,pL⟩ := hc.row
  have Lq := pL.mem_iff.mpr (by simp : q ∈ [q,e,i])
  have Li := pL.mem_iff.mpr (by simp : i ∈ [q,e,i])
  have Le := pL.mem_iff.mpr (by simp : e ∈ [q,e,i])
  let R := (n.R.erase r).erase L
  have perm : (n.R.erase r).Perm (L :: R) := List.perm_cons_erase hL
  have nd := h.basic.normal.distinct _ (List.mem_of_mem_erase hL)
  have short : (omitNames [q] L).length = 2 := by
    have := length_omit_sub (M := [q]) (by simp [Lq]) (by simp) nd
    simpa [pL.length_eq] using this
  have rest (s) (hs : s ∈ R) := (h.opt.run.lin.square.rows.erase r).mem_erase_iff.mp hs
  obtain ⟨d,hd,hd'⟩ := h.trace.reduction
  have red := (hd.shape.trans (((perm.map (omitNames [q])).filter
    (fun r : Row => decide (3 ≤ r.length))).map (List.map d)))
  simp only [List.map_cons,List.filter_cons,short,show decide (3 ≤ 2) = false by decide,
    Bool.false_eq_true,ite_false] at red
  have fee : R.flatten.count i + R.flatten.count e ≤ m.R.flatten.count i := by
    rw [red.flatten.count_eq]
    refine row_count ne ?_ ?_ nq eq
    · intro s hs x hx he
      have hu := h.run.lin.rows _ (List.mem_flatten.mpr ⟨s,(rest _ hs).2,hx⟩)
      have nx : x ≠ q := he.elim (fun ex => ex.symm ▸ nq) (fun ex => ex.symm ▸ eq)
      apply Option.some.inj
      rw [← hd' x hu (by simp [nx])]
      exact he.elim (fun ex => ex.symm ▸ h.identity hi) (fun ex => ex.symm ▸ ef)
    intro s hs hlen
    obtain ⟨ns,sm⟩ := rest _ hs
    have hw := single_width h.basic q _ (List.mem_of_mem_erase sm)
    have sq := (hw.2 (by omega)).2
    have uniq := h.no_pair _ (List.mem_of_mem_erase sm) _ (List.mem_of_mem_erase hL)
      ns q sq Lq
    exact ⟨fun si => nq (uniq _ si Li).symm,fun se => eq (uniq _ se Le).symm⟩
  have uk : i ∈ k.U := List.mem_append_left _ hi
  rw [← h.glue.count _ uk] at fee
  have rr := (List.perm_cons_erase h.row.row).trans (perm.cons r)
  rw [n.degree ui,n.degree ue,k.degree uk,rr.flatten.count_eq,rr.flatten.count_eq,
    List.flatten_cons,List.flatten_cons,List.count_append,List.count_append,List.count_append,List.count_append,
    count_once nd Li,count_once nd Le]
  omega

end TwinPivot
#print axioms TwinPivot.counts
end KnuthNet
