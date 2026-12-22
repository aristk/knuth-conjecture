import KnuthConjecture.Network.PostponeXor

set_option autoImplicit false

/-! # Postponement decreases the total distance of the two uses -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


theorem Box.reads.distinct (hg : g.reads q) (h : (KnuthNet.refs (g::G) o).count q = 1) :
    g.a ≠ g.b ∧ q ∉ KnuthNet.refs G o := by
  rw [KnuthNet.refs,List.count_cons,List.count_cons] at h
  rcases hg with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at h
  all_goals
    refine ⟨fun e => ?_,List.count_eq_zero.mp (by omega)⟩
    simp [e] at h

theorem Chain.postpone (h : Chain U (g::G) o) (hs : Sound D v (g::G))
    (hg : g.conj = false) (hq : g.reads q) (hi : g.reads i) (ne : q ≠ i)
    (one : (refs G o).count g.dst = 1) (once : (refs G o).count q ≤ 1)
    (ha : A ∈ G) (hc : A.reads g.dst) (hx : A.conj = false) (off : ¬A.reads q) :
    ∃ H w, Later D v w U (g::G) H o q g.dst := by
  induction G generalizing U with
  | nil => contradiction
  | cons B G ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨diff,tail⟩ := hc.distinct one
      obtain ⟨j,hj,nj⟩ := hc.other diff
      exact h.adjacent_xor hs hg hq hi ne hx hc hj nj.symm
        (fun e => off (e ▸ hj)) tail
    have ns : ¬B.reads g.dst := fun e => h.2.2.2.2.2.2.sep List.mem_cons_self
      (mem_ids.mpr ⟨_,ha,congrArg Box.dst ((sole_of_count
        (List.mem_cons_of_mem _ ha) hc one).only _ List.mem_cons_self e).symm⟩)
    have hd := And.intro (Ne.symm (not_or.mp ns).1) (Ne.symm (not_or.mp ns).2)
    have swap := h.swap (bottom_iff.mpr ⟨(List.mem_cons.mp h.2.2.2.1).resolve_left hd.1,
      (List.mem_cons.mp h.2.2.2.2.1).resolve_left hd.2⟩)
    have tail : Sound D v (g::G) := fun _ e => hs _ (List.mem_cons.mpr
      ((List.mem_cons.mp e).imp_right (List.mem_cons_of_mem _)))
    have eq : (refs G o).count g.dst = 1 := by simpa [refs,List.count_cons,hd.1,hd.2] using one
    have fewer : (refs G o).count q ≤ 1 := by
      rw [refs,List.count_cons,List.count_cons] at once
      omega
    obtain ⟨H,w,hl⟩ := ih swap.2.2.2 tail eq fewer ha
    have bd : B.dst ≠ g.dst := fun e => h.2.2.2.2.2.1 (List.mem_cons.mpr (.inl e))
    have bs := hs.tail.head.change (w := w)
      (fun x _ => congrFun (hl.unchanged _ hd.1) x)
      (fun x _ => congrFun (hl.unchanged _ hd.2) x)
      (fun x _ => congrFun (hl.unchanged _ bd) x)
    refine ⟨B::H,w,⟨swap.1,swap.2.1,swap.2.2.1,hl.chain⟩,fun l he =>
      (List.mem_cons.mp he).elim (fun e => e.symm ▸ bs) (hl.sound _),
      hl.unchanged,by simp [hl.size],(hl.names.cons _).trans (.swap _ _ _),
      ((hl.uses.cons _).cons _).trans (refs_perm (.swap _ _ _) o),
      by simp [List.filter_cons,hl.gates,hg],?_⟩
    have le := hl.earlier
    rw [refs,List.count_cons,List.count_cons] at once
    simp only [beq_iff_eq] at once
    rcases Box.inputs hq hi ne with ⟨u,l⟩ | ⟨u,l⟩ <;>
      simp only [waitCost,hl.size,u,l,List.length_cons,ne.symm,ite_true,ite_false] at * <;>
      split <;> split <;> simp_all <;> omega

end KnuthNet
