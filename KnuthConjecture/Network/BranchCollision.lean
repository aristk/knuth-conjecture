import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.CollisionRead

set_option autoImplicit false

/-! # No cheap collision at a branching column with an outgoing port -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem SupportRows.less (hs : SupportRows n q I J) (run : Lin n.X n.Y n.R n.P)
    (hr : r ∈ I) (hy : u ∈ n.Y) (hx : i ∈ n.X)
    (hp : r.Perm [q,i,u]) : SupportRows n u (I.erase r) (r::J) := by
  have perm := List.perm_cons_erase hr
  refine ⟨hy,hs.perm.trans ((perm.append_right _).trans List.perm_middle.symm),?_⟩
  intro z hz
  have e := hs.iso z hz
  rw [par_perm perm.flatten,List.flatten_cons,par_append,par_perm hp] at e
  change xor (xor (z q) (xor (z i) (xor (z u) false))) _ = z q at e
  rw [hz i (run.avoid hx)] at e
  simp only [Bool.xor_false,Bool.false_xor] at e
  exact xor_residual e

theorem MainCase.lone_wide (h : MainCase σ n a) (pack : Packed n)
    (hs : SupportRows n q I J) (hd : 3 ≤ n.d q) (hr : r ∈ I) (hw : 4 ≤ rowWeight n r)
    (hq : q ∈ r) (thin : ∀ s ∈ I.erase r, rowWeight n s ≤ 3) : 4 ≤ r.length := by
  apply Nat.le_of_not_gt
  intro small
  have := h.basic.normal.wide _ (hs.row hr)
  have he : r.length = 3 := by omega
  unfold rowWeight at hw
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (by omega :
    0 < (privateInputs n.X n.R n.P r).length)
  obtain ⟨ir,ix,_⟩ := privateInputs.mem.mp hi
  obtain ⟨u,perm⟩ := three_perm he hq ir (h.fit.run.lin.sep ix hs.aux).symm
  have ur : u ∈ r := perm.mem_iff.mpr (by simp)
  rcases List.mem_append.mp (h.fit.run.lin.rows u (List.mem_flatten.mpr
      ⟨_,hs.row hr,ur⟩)) with ux | uy
  · have ne : i ≠ u := by
      have hh := perm.nodup_iff.mp (h.basic.normal.distinct _ (hs.row hr))
      simp at hh;exact hh.2
    exact h.no_pair_sum hs.aux hd ix ux ne (h.fit.run.row_xor (hs.row hr) perm)
  have sup := hs.less h.fit.run.lin hr uy ix perm
  obtain ⟨s,hk,hv⟩ := h.selected pack sup
    (hs.degree h.basic hd uy (List.mem_flatten.mpr ⟨_,hr,ur⟩))
  have := thin s hk
  omega

namespace AuxFace
variable (h : AuxFace σ n a q t p)
include h

theorem expensive (pack : Packed n) (hd : 3 ≤ n.d q) (hp : q ∈ n.P)
    (pair : PairAt σ t i j) (b : Bool) : 6 ≤ cost11 σ t p b := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support h.aux
  obtain ⟨r,hr,hw⟩ := h.selected pack hs hd
  apply Int.le_of_not_gt
  intro low
  have := cost_even11 σ t p b
  have := hs.full h.basic hr hw
  have he := (h.direct (b := b) hs hr (by omega) (by omega)).1
  have := hs.count h.basic hr
  have hrq : q ∈ r := List.count_pos_iff.mp (by omega)
  have ct := count_once (h.basic.normal.distinct _ (hs.row hr)) hrq
  have odd := (hs.iso.odd h.aux).mpr rfl
  have ports := List.count_pos_iff.mpr hp
  have degree : n.d q = 3 := by omega
  rw [Net.d,Net.L,List.count_append,hs.perm.flatten.count_eq,
    List.flatten_append,List.count_append] at degree
  have pos := (h.prices hs hr (by omega) b).1
  apply h.wide hs hr hd _ pair
  apply h.lone_wide pack hs hd hr hw hrq
  intro s hv
  have one : q ∉ s := by
    intro hm
    have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨s,hv,hm⟩)
    have eq := (List.perm_cons_erase hr).flatten.count_eq (a := q)
    rw [List.flatten_cons,List.count_append] at eq
    omega
  have := hs.count h.basic (List.mem_of_mem_erase hv)
  have := List.count_eq_zero.mpr one
  apply Nat.le_of_not_gt
  intro high
  have := (h.direct (b := b) hs (List.mem_of_mem_erase hv) (by omega) (by omega)).1
  omega

theorem six_collision (pack : Packed n) (hd : 3 ≤ n.d q) (hp : q ∈ n.P)
    (pair : PairAt σ t i j) (b) : cost11 σ t p b = 6 := by
  have := h.expensive pack hd hp pair b
  have := h.expensive pack hd hp pair (!b)
  have := cost_avg11 h.fit.inst t h.pivot b
  omega

end AuxFace
#print axioms AuxFace.six_collision
end KnuthNet
