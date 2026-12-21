import KnuthConjecture.Network.ComparisonOrigins

set_option autoImplicit false

/-! # Which primary AND arguments must be corrected -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem Correction.unique (h : Correction n q r x e) (hr : RowPair σ n a q i j r p)
    (hy : Correction n q r y α) (he : e = α ∨ x = y) : x = y ∧ e = α := by
  obtain ⟨s',hs,es⟩ := h.row
  obtain ⟨t',ht,et⟩ := hy.row
  have se := h.aux hr.turn hr.fit.run.lin
  have sa := hy.aux hr.turn hr.fit.run.lin
  have no := hr.opt.no_pair (nonconstant hr.inst (by have := hr.big;omega)) hr.basic.normal
  have eq : s' = t' := by
    apply Classical.byContradiction
    intro ne
    have same := no _ (List.mem_of_mem_erase hs) _ (List.mem_of_mem_erase ht) ne
      _ (es.mem_iff.mpr (by simp : q ∈ [q,e,x])) (et.mem_iff.mpr (by simp))
    rcases he with rfl | rfl
    · exact se.2.symm (same e (es.mem_iff.mpr (by simp)) (et.mem_iff.mpr (by simp)))
    exact hr.fit.run.lin.sep h.input hr.turn.aux (same x (es.mem_iff.mpr (by simp)) (et.mem_iff.mpr (by simp))).symm
  subst t'
  have ee : e = α := by
    have := (es.symm.trans et).mem_iff.mp (by simp : e ∈ [q,e,x])
    simpa [se.2,Ne.symm (hr.fit.run.lin.sep hy.input se.1)] using this
  subst α
  exact ⟨List.mem_singleton.mp ((es.symm.trans et).cons_inv.cons_inv.mem_iff.mp List.mem_cons_self),rfl⟩

def Corrected (n : Net) (q : Nat) (r : Row) (x : Nat) := ∃ e, Correction n q r x e


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem old_position (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads x) (hx : x ∈ n.X) :
    x ≠ i ∧ x ≠ j ∧ ¬Contact (n.turn q r) q x := by
  have hd := (h.ports h.balanced g hg hc _ hx hr).1
  obtain ⟨abs,sole⟩ := Net.private_reader hx hd hg hr
  have xr : x ∉ r := fun e => abs (List.mem_flatten.mpr ⟨_,h.turn.row,e⟩)
  refine ⟨fun e => xr (e ▸ h.ir),fun e => xr (e ▸ h.jr),?_⟩
  rintro (⟨s,hs,_,_,sx⟩ | ⟨C,hC,hq,cx⟩)
  · exact abs (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,sx⟩)
  exact h.internal hg hc ((sole.only _ hC cx) ▸ hq) hr hx

theorem primary_route (pack : Packed n) (hc : C ∈ n.G) (im : C.image (merged f i j) = some A)
    (ha : A ∈ k.G) (ac : A.conj = true) (he : C.reads e) (hx : x ∈ k.X)
    (ex : merged f i j e = some x) :
    x ≠ i ∧ ((e = x ∧ k.d x = 1) ∨ Correction n q r x e) := by
  have cc := (Box.of_image im).2.2.2.trans ac
  rcases h.pre_primary pack (h.fit.run.chain.cover _ (he.refs hc _)) hx ex with
    ⟨hu,eq⟩ | ⟨ne,corr⟩
  · obtain ⟨ni,nj,hn⟩ := h.old_position hc cc he hu
    obtain rfl := eq.resolve_right (fun e => nj e.2)
    exact ⟨ni,.inl ⟨rfl,(h.original ha ac hx (Box.reads.push im he ex) ni hn).1⟩⟩
  exact ⟨ne,.inr corr⟩

theorem primary_not_merged (pack : Packed n) (hx : x ∈ k.X) (hi : AndInput k x) : x ≠ i := by
  obtain ⟨A,ha,ac,ax⟩ := hi
  obtain ⟨C,hc,im⟩ := h.origin ha
  obtain ⟨e,he,ex⟩ := Box.reads.preimage im ax
  exact (h.primary_route pack hc im ha ac he hx ex).1

theorem repeated_corrected (pack : Packed n) (hx : x ∈ k.X) (hi : AndInput k x) (hd : k.d x ≠ 1) :
    Corrected n q r x := by
  obtain ⟨A,ha,ac,ax⟩ := hi
  obtain ⟨C,hc,im⟩ := h.origin ha
  obtain ⟨e,he,ex⟩ := Box.reads.preimage im ax
  exact ⟨_,(h.primary_route pack hc im ha ac he hx ex).2.resolve_left (fun e => hd e.2)⟩

theorem pair_corrected (pack : Packed n) (ha : A ∈ k.G) (ac : A.conj = true)
    (hx : x ∈ k.X) (hy : y ∈ k.X) (ne : x ≠ y) (ax : A.reads x) (ay : A.reads y) :
    Corrected n q r x ∨ Corrected n q r y := by
  obtain ⟨C,hc,im⟩ := h.origin ha
  obtain ⟨e,he,ex⟩ := Box.reads.preimage im ax
  obtain ⟨l,hl,ly⟩ := Box.reads.preimage im ay
  rcases (h.primary_route pack hc im ha ac he hx ex).2 with ⟨rfl,_⟩ | hr
  · rcases (h.primary_route pack hc im ha ac hl hy ly).2 with ⟨rfl,_⟩ | hr
    · exact (ne ((h.ports h.balanced C hc ((Box.of_image im).2.2.2.trans ac)
        _ (h.before hy).1 hl).2 _ (h.before hx).1 he)).elim
    exact .inr ⟨_,hr⟩
  exact .inl ⟨_,hr⟩

end PairTrace
end KnuthNet
