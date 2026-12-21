import KnuthConjecture.Network.SparePort

set_option autoImplicit false

/-! # Realizing a correction without losing the other ports -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def Adjustable (σ : State145) (n : Net) (q e : Nat) : Prop :=
  e ≠ q ∧ (∃ r, PrivateEnd n e r) ∧
  ∃ i ∈ n.X, Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i))

theorem RowGlue.port (h : RowGlue n m) (hn : Chain n.U n.G n.o)
    (hm : Chain m.U m.G m.o) (he : e ∈ n.P) :
    e ∈ m.P ∧ m.P.count e = n.P.count e := by
  obtain ⟨hr,hu⟩ := mem_ports.mp he
  rw [h.gates,h.out] at hm
  have em := (List.mem_append.mp (hm.cover _ hr)).resolve_right (hn.sep hu)
  exact ⟨mem_ports.mpr ⟨by rw [h.gates,h.out];exact hr,em⟩,by
    rw [Net.P,Net.P,count_ports em,count_ports hu,h.gates,h.out]⟩

namespace MainCase
variable (h : MainCase σ n a) (pack : Packed n)
include h pack

theorem adjust (hq : q ∈ n.Y) (hp : q ∈ n.P)
    (pe : PrivateEnd n e r) (ne : e ≠ q) (hi : i ∈ n.X)
    (he : Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i))) (off : q ∉ r) :
    n.d q = 2 ∧ n.P.count q = 1 ∧ ∃ m, MainCase σ m a ∧ Packed m ∧
      q ∈ m.Y ∧ q ∈ m.P ∧ m.d q = 3 ∧ Adjustable σ m q e ∧
      ∀ w, Adjustable σ n q w → Adjustable σ m q w := by
  obtain ⟨_,m,hm,mv,gl,up⟩ := pe.grow h hq ne hi he
  obtain ⟨hy,deg⟩ := up (.inr off)
  rw [List.count_eq_zero.mpr off] at deg
  have pk : Packed m := fun g hg ha hb =>
    pack g (by rw [gl.gates] at hg;exact hg) (gl.sub ha) (gl.sub hb)
  have port : ∀ l ∈ n.P, l ∈ m.P ∧ m.P.count l = n.P.count l :=
    fun _ h' => gl.port h.fit.run.chain hm.fit.run.chain h'
  obtain ⟨qp,pq⟩ := port _ hp
  have xs : m.X = n.X := gl.inputs
  have keep {w s} (pw : PrivateEnd n w s) (nw : w ≠ q) : ∃ t, PrivateEnd m w t := by
    obtain ⟨hw,pc⟩ := port w (List.count_pos_iff.mp (by rw [pw.port];decide))
    have wy := (List.mem_append.mp (mem_ports.mp hw).2).resolve_left (by
      rw [xs];intro e;exact h.fit.run.lin.sep e pw.aux rfl)
    apply hm.private_end wy hw
    rw [Net.d,Net.L,List.count_append,gl.count _ (List.mem_append_right _ wy),pc,pw.port]
    change ([e,q,i]::n.R.erase r).flatten.count w + 1 ≤ 2
    have wi := (h.fit.run.lin.sep hi pw.aux).symm
    by_cases ee : e = w
    · subst w
      simp [List.count_eq_zero.mpr pe.outside,nw.symm,wi.symm]
    have cc := pw.single
    rw [(List.perm_cons_erase pe.row).flatten.count_eq,List.flatten_cons,List.count_append] at cc
    simp [nw.symm,ee,wi.symm]
    omega
  obtain ⟨s,pw⟩ := keep pe ne
  have mem : [e,q,i] ∈ m.R := by
    apply gl.retained _ List.mem_cons_self
    simp [Net.U,pw.aux,hy,xs,hi]
  have qr : q ∈ s := pw.only mem (by simp) ▸ (by simp : q ∈ [e,q,i])
  obtain ⟨hd,hp',_⟩ := hm.sole_port pk hy qp pw ne qr
  refine ⟨by omega,by omega,m,hm,pk,hy,qp,hd,⟨ne,⟨_,pw⟩,i,xs ▸ hi,?_⟩,?_⟩
  · unfold Net.port;rw [mv];exact he
  rintro w ⟨nw,⟨s,pw⟩,j,hj,hv⟩
  refine ⟨nw,keep pw nw,j,xs ▸ hj,?_⟩
  unfold Net.port;rw [mv];exact hv

theorem adjusted_three (hq : q ∈ n.Y) (hp : q ∈ n.P) (hd : n.d q = 3)
    (ae : Adjustable σ n q e) : ∃ r, PrivateEnd n e r ∧ q ∈ r := by
  obtain ⟨ne,⟨r,pe⟩,i,hi,he⟩ := ae
  refine ⟨r,pe,Classical.byContradiction fun off => ?_⟩
  have := (h.adjust pack hq hp pe ne hi he off).1
  omega

theorem single_adjustment (hq : q ∈ n.Y) (hp : q ∈ n.P)
    (ae : Adjustable σ n q e) :
    n.P.count q = 1 ∧ ∀ {w}, Adjustable σ n q w → e = w := by
  obtain ⟨ne,⟨r,pe⟩,i,hi,he⟩ := ae
  by_cases hr : q ∈ r
  · obtain ⟨hd,hp',one⟩ := h.sole_port pack hq hp pe ne hr
    refine ⟨hp',fun {_} aw => ?_⟩
    obtain ⟨_,pw,hw⟩ := h.adjusted_three pack hq hp hd aw
    exact one pw aw.1 hw
  obtain ⟨_,hp',m,hm,pk,hy,qp,hd,ae,keep⟩ := h.adjust pack hq hp pe ne hi he hr
  obtain ⟨_,pe,he'⟩ := hm.adjusted_three pk hy qp hd ae
  refine ⟨hp',fun {w} aw => ?_⟩
  obtain ⟨_,pw,hw⟩ := hm.adjusted_three pk hy qp hd (keep w aw)
  exact (hm.sole_port pk hy qp pe ne he').2.2 pw aw.1 hw

end MainCase
end KnuthNet
