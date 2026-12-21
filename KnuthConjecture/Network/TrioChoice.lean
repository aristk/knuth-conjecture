import KnuthConjecture.Network.TrioBalanced

set_option autoImplicit false

/-! # At least one of the three positions remains linear -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Stop.one_continuation (h : Stop σ τ n a q t p b g H m f)
    (hi : Continuation g H f i) (hj : Continuation g H f j) : i = j := by
  obtain ⟨A,ha,ag,ai⟩ := hi
  obtain ⟨B,hb,bg,bj⟩ := hj
  rw [(h.sole ha ag).only _ (h.subG hb) bg] at bj
  exact Option.some.inj (ai.symm.trans bj)

namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem no_old (ha : A ∈ n.G) (hc : A.conj = true) (hu : A.reads u)
    (hb : B ∈ m.G) (bu : B.reads u) (eq : A.dst = B.dst) : False := by
  obtain ⟨c,hs,fix⟩ := h.primary_block h.third ha hc hu (.inl h.rotate.swap.twice)
  have ex := hs.unique h.block
  apply h.mark.kept hb
  apply h.trace.force _ hb (bu.marked h.mark.marked)
  rw [h.res.value,← eq]
  exact fix.restrict fun _ hx => ⟨h.face.sub.dom _ (h.cut.sub _ hx),
    by rw [ex,← h.rotate.swap.sign];exact ((h.cut _).mp hx).2⟩

end TrioProjection

namespace TrioPlane
variable (h : TrioPlane σ τ n a q i j u r t b)
include h

theorem altered (res : TrioResidue σ τ n a q r t b m) (st : Stop σ τ n a q t p b g H m f)
    (old : ∀ w ∈ r, w ∈ n.X → ∀ l ∈ n.U, l ∈ refs H n.o → f l = some w → l = w)
    (hit : AndInput m u) : Spare σ n q H f u ∨ Continuation g H f u := by
  obtain ⟨B,hb,hc,bu⟩ := hit
  obtain ⟨A,ha,im⟩ := List.mem_filterMap.mp (show B ∈ rewrite f H from st.prog ▸ hb)
  obtain ⟨e,ae,eu⟩ := Box.reads.preimage im bu
  have ref := ae.refs ha n.o
  rcases st.path (res.inputs.symm ▸ h.third) ref eu with he | ⟨C,hc,eq,cq|cg⟩
  · have eq := old _ h.rotate.swap.in_row h.third _ he ref eu
    have hh := Box.of_image im
    obtain ⟨_,_,_,_,pr|pr⟩ := h.all res <;>
      exact (pr.no_old (st.subG ha) (hh.2.2.2.trans hc) (eq ▸ ae) hb bu hh.2.2.1).elim
  · exact .inl (.inr ⟨_,hc,cq,by rw [eq];exact eu⟩)
  exact .inr ⟨_,hc,cg,by rw [eq];exact eu⟩

theorem choice (res : TrioResidue σ τ n a q r t b m) :
    ¬AndInput m u ∨ ¬AndInput m i ∨ ¬AndInput m j := by
  obtain ⟨p,g,H,f,st,_,old⟩ := res.stop
  apply Classical.or_iff_not_imp_right.mpr
  intro no hu
  have hi := Classical.byContradiction fun e => no (.inl e)
  have hj := Classical.byContradiction fun e => no (.inr e)
  have uniq {i j} (ne : i ≠ j) (h1 : Spare σ n q H f i ∨ Continuation g H f i)
      (h2 : Spare σ n q H f j ∨ Continuation g H f j) :
      Spare σ n q H f i ↔ ¬Spare σ n q H f j := by
    refine ⟨fun a b => ne (st.one_extra a b),fun b => Classical.byContradiction fun a =>
      ne (st.one_continuation (h1.resolve_left a) (h2.resolve_left b))⟩
  have ai := h.swap.rotate.altered res st old hi
  have aj := h.rotate.altered res st old hj
  have au := h.altered res st old hu
  have := uniq h.distinct.1 ai aj
  have := uniq h.distinct.2.1 ai au
  have := uniq h.distinct.2.2 aj au
  grind only

theorem linear (res : TrioResidue σ τ n a q r t b m) :
    ∃ i j u ρ k l f, TrioProjection σ τ ρ n a q i j u r t b m k l f ∧ ¬AndInput m u := by
  have step {i j u} (h : TrioPlane σ τ n a q i j u r t b) (no : ¬AndInput m u) :
      ∃ i j u ρ k l f, TrioProjection σ τ ρ n a q i j u r t b m k l f ∧ ¬AndInput m u := by
    obtain ⟨_,_,_,_,pr|pr⟩ := h.all res <;> exact ⟨_,_,_,_,_,_,_,pr,no⟩
  rcases h.choice res with no | no | no
  · exact step h no
  · exact step h.swap.rotate no
  exact step h.rotate no

end TrioPlane
end KnuthNet
