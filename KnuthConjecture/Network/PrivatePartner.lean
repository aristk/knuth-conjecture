import KnuthConjecture.Network.ExactStop

set_option autoImplicit false

/-! # The other AND operand cannot occur in a private defining row -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem MainCase.private_partner (h : MainCase σ n a) (pe : PrivateEnd n e r)
    (hg : g ∈ n.G) (hc : g.conj = true) (gq : g.reads q) (ge : g.reads e) (ne : q ≠ e) :
    q ∉ r := by
  intro qr
  have large := h.opt.private_width pe.aux pe.single pe.port hg gq ge ne pe.row pe.mem qr
  let S := (r.erase e).erase q
  let J := n.R.erase r
  let v : Values := extend n.v e (fun x => xor (n.v x q) (n.v x e))
  let m := {n with v := v, R := (e::S)::J}
  have eq (l) (hl : l ≠ e) : wire v l = n.port l := by
    funext x;simp [wire,v,extend,Net.port,hl]
  have pv := pe.pivot h.fit.run
  have perm : r.Perm (e::q::S) := (List.perm_cons_erase pe.mem).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr qr)).cons _)
  have tail : e ∉ S := fun he => (List.nodup_cons.mp
    (perm.nodup_iff.mp (h.basic.normal.distinct _ pe.row))).1 (List.mem_cons_of_mem _ he)
  have sq := pv.minor.prepend
    (fun hx => (h.fit.run.lin.square.cols.mem_erase_iff.mp hx).1 rfl) tail pe.outside
  have rows : m.R.flatten ⊆ n.R.flatten := by
    rw [(show m.R = (e::S)::J by rfl),List.flatten_cons]
    intro t ht
    rcases List.mem_append.mp ht with hr | hr
    · exact List.mem_flatten.mpr ⟨_,pe.row,perm.mem_iff.mpr (by simp at hr ⊢;grind)⟩
    obtain ⟨s,hs,hh⟩ := List.mem_flatten.mp hr
    exact List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,hh⟩
  have pre := h.fit.run
  have hold : Holds σ.Dom v m.R := by
    intro s hs
    rcases List.mem_cons.mp hs with eq' | hs
    · subst s
      apply Fixed.of_eq
      have hh (x : Bits) : par v (e::S) x = par n.v r x := by
        have agree := par_congr (x := v x) (y := n.v x) (r := S)
          (fun l hl => congrFun (eq l (fun e => tail (e ▸ hl))) x)
        unfold par
        rw [par_perm perm]
        change xor (v x e) (parityOver S (v x)) =
          xor (n.v x e) (xor (n.v x q) (parityOver S (n.v x)))
        rw [agree]
        simp [v,extend,Bool.xor_comm]
      intro x hx y hy
      rw [hh,hh]
      exact (pre.holds _ pe.row).eq hx hy
    have old : Holds σ.Dom n.v J := pre.holds.subset (fun _ t => List.mem_of_mem_erase t)
    exact old.congr
      (w := v) (fun l hl => Same.of_eq (fun _ _ =>
        congrFun (eq _ (fun t => pe.outside (t ▸ hl))) _)) s hs
  have eu : e ∈ n.U := List.mem_append_right _ pe.aux
  have once := pe.port
  rw [Net.P,count_ports eu] at once
  have sole := sole_of_count hg ge once
  have never (C) (hh : C ∈ n.G) : C.dst ≠ e :=
    fun ex => pre.chain.sep eu (mem_ids.mpr ⟨_,hh,ex⟩)
  have op := Box.and_shift (n := n) (t := wire v e) (pre.sound _ hg) hc gq ge ne
    (Same.of_eq (fun _ _ => by simp [v,extend,Net.port,wire]))
  have sound : Sound σ.Dom v n.G := by
    intro C hh
    by_cases same : C = g
    · subst C
      rw [Box.ok,hc,eq _ (never g hg)]
      rcases Box.inputs gq ge ne with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb,eq _ ne]
      · exact op
      exact op.swap
    have off : ¬C.reads e := fun t => same (sole.only _ hh t)
    have no := not_or.mp off
    exact (pre.sound _ hh).change (fun x _ => congrFun (eq _ (Ne.symm no.1)) x)
      (fun x _ => congrFun (eq _ (Ne.symm no.2)) x) (fun x _ => congrFun (eq _ (never _ hh)) x)
  have len := perm.length_eq
  simp only [List.length_cons] at len
  have run : Runs σ.Dom (target σ) m := by
    refine ⟨⟨pre.lin.names,fun _ e => pre.lin.rows _ (rows e),pre.lin.ports,
      sq.permCols (List.perm_cons_erase pe.aux).symm⟩,hold,?_,pre.chain,sound,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [List.length_cons];omega
      exact pre.wide _ (List.mem_of_mem_erase hs)
    change Same _ _ (wire v n.o)
    rw [eq _ sole.out.symm];exact pre.result
  have src : Sources σ.Dom (Input σ) m := by
    constructor
    intro i hi
    change ∃ t, Input σ t ∧ Same σ.Dom (wire v i) t
    rw [eq _ (pre.lin.sep hi pe.aux)]
    exact h.opt.src.input _ hi
  have fee := h.opt.low m run src
  have pr := List.perm_cons_erase pe.row
  have := pr.flatten.length_eq
  have := pr.length_eq
  have := pre.price
  have cost := run.price
  simp only [m,J,List.length_cons,List.flatten_cons,List.length_append] at *
  omega

end KnuthNet
