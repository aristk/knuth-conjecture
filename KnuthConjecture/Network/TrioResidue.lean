import KnuthConjecture.Network.TrioTrace

set_option autoImplicit false

/-! # The three primary readings survive the blocking restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure TrioResidue (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (r : Row)
    (t : Sig) (b : Bool) (m : Net) : Prop where
  stop : ∃ p g H f, Stop σ τ n a q t p b g H m f ∧ FullStop n g H ∧
    ∀ w ∈ r, w ∈ n.X → ∀ l ∈ n.U, l ∈ refs H n.o → f l = some w → l = w
  inputs : m.X = n.X
  cost : m.price + 5 = n.price
  live : Live m.G m.o
  used : ∀ w ∈ r, w ∈ n.X → 0 < m.d w
  one : ∀ w ∈ r, w ∈ n.X → m.R.flatten.count w ≤ 1
  apart : ∀ w ∈ r, w ∈ n.X → ∀ v ∈ r, v ∈ n.X → w ≠ v → ApartRows m.R w [v]

namespace TrioResidue
variable (h : TrioResidue σ τ n a q r t b m)
include h

theorem run : Runs τ.Dom (target τ) m := by
  obtain ⟨_,_,_,_,st,_⟩ := h.stop
  exact st.run

theorem reads : Reads τ m a := by
  obtain ⟨_,_,_,_,st,_⟩ := h.stop
  exact st.reads_after

theorem value : m.v = n.v := by
  obtain ⟨_,_,_,_,st,_⟩ := h.stop
  exact st.value'

end TrioResidue

namespace TrioPlane
variable (h : TrioPlane σ τ n a q i j u r t b)
include h

theorem strict (side : BlockSide σ τ n a q t p b g)
    (run : Runs τ.Dom (target τ) m) (hv : m.v = n.v) (hx : m.X = n.X) :
    n.price ≤ m.price + 5 := by
  apply Nat.le_of_not_gt
  intro small
  have high := side.large'
  have := side.fee
  have := h.price
  have dim : τ.Fp.length < σ.Fp.length := by have := h.face.rank;omega
  obtain ⟨fee,opt⟩ := h.on_shadow h.face.sub h.face.clean (by omega) dim (by omega)
    run hv (by rw [hx];exact List.Subset.refl _) (by omega)
  have read : Reads τ m a := by
    intro l hl
    have old := hx ▸ hl
    rw [Net.port,hv]
    exact ⟨h.face.clean.normal.realSub _ (h.face.perm.mem_iff.mp
      (h.read_real (List.mem_map_of_mem old))),(h.reads _ old).2.restrict h.face.sub.dom⟩
  obtain ⟨_,ports⟩ := h.below.on_optimal h.face.clean (by omega) dim opt read fee (.inl high)
  obtain ⟨l,x,y,hm,hl⟩ := ports _ h.member h.rel.not_isolated
  have eq := hm.direct.overlap h.face.clean h.rel hl List.mem_cons_self
  apply hm.unread
  rw [hx]
  have sub : [a i,a j,a u] ⊆ n.X.map a := by
    simp [List.cons_subset,List.mem_map_of_mem h.left,List.mem_map_of_mem h.right,
      List.mem_map_of_mem h.third]
  exact sub (eq.mem_iff.mpr List.mem_cons_self)

theorem separate (hr : k.R ⊆ n.R.erase r) (hw : w ∈ r) (hv : e ∈ r) (ne : w ≠ e) :
    ApartRows k.R w [e] := by
  intro s hs ws l hl ls
  obtain ⟨neq,old⟩ := h.fit.run.lin.square.rows.mem_erase_iff.mp (hr hs)
  rw [List.mem_singleton.mp hl] at ls
  have no := h.opt.no_pair (nonconstant h.inst (by have := h.big;omega)) h.basic.normal
  exact ne (no _ old _ h.turn.row neq _ ws hw _ ls hv)

theorem away (side : BlockSide σ τ n a q t p b g) (hr : k.R ⊆ n.R.erase r)
    (hw : w ∈ r) (hx : w ∈ n.X) : ApartRows k.R w [q,g.dst] := by
  intro s hs ws l hl ls
  rcases List.mem_cons.mp hl with rfl | hl
  · have ne := (List.nodup_append.mp h.fit.run.lin.names).2.2 _ hx _ side.aux
    exact h.separate hr hw (h.row.mem_iff.mpr List.mem_cons_self) ne _ hs ws _ List.mem_cons_self ls
  rw [List.mem_singleton.mp hl] at ls
  exact h.fit.run.chain.sep (h.fit.run.lin.rows _ (List.mem_flatten.mpr
    ⟨_,List.mem_of_mem_erase (hr hs),ls⟩)) (mem_ids.mpr ⟨_,side.gate,rfl⟩)

end TrioPlane
end KnuthNet
