import KnuthConjecture.Network.BranchBlock

set_option autoImplicit false

/-! # Every branching column has a row of weight at least four -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem few (hs : SupportRows n i I J) (hi : 3 ≤ n.d i)
    (hw : ∀ r ∈ I, r.length = 3) : (places n.X I).length ≤ I.length := by
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨r,hr,u,hu,ux,v,hv,vx,ne⟩ := primary_pair
    (fun _ e => h.basic.normal.distinct _ (hs.row e)) hn
  obtain ⟨k,hk,hp⟩ := h.opt.run.row_pivot (hs.row hr)
  have ku := h.opt.run.lin.sep ux hp.aux
  have kv := h.opt.run.lin.sep vx hp.aux
  have perm : [k,u,v].Perm r := perm_of_nodup_subset145 _ _ (by simp [ku.symm,kv.symm,ne])
    (by intro t ht; simp at ht;rcases ht with rfl | rfl | rfl <;> assumption)
    (by rw [hw _ hr];exact Nat.le_refl _)
  exact h.no_pair_sum hp.aux (hs.degree h.basic hi hp.aux
    (List.mem_flatten.mpr ⟨_,hr,hk⟩)) ux vx ne (h.fit.run.row_xor (hs.row hr) perm.symm)

theorem selected (pack : Packed n) (hs : SupportRows n i I J) (hi : 3 ≤ n.d i) :
    ∃ r ∈ I, 4 ≤ rowWeight n r := by
  apply Classical.byContradiction
  intro hn
  have hw (r) (hr : r ∈ I) : r.length = 3 ∧ (privateInputs n.X n.R n.P r).length = 0 := by
    have := h.basic.normal.wide _ (hs.row hr)
    have hu : ¬4 ≤ rowWeight n r := fun e => hn ⟨_,hr,e⟩
    unfold rowWeight at hu
    omega
  obtain ⟨hl,hu⟩ := thin_rows hw
  have ht := h.few hs hi (fun _ e => (hw _ e).1)
  have lin := ((Simplifies.refl h.opt.run.lin h.opt.run.holds).perm hs.perm).lin
  obtain ⟨U,Z,hm,he⟩ := hs.iso.minor lin.square hs.aux
  have hc : (places n.X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count lin hs.iso hm he
  have ha := h.positive pack hs hi hm he (by rw [hs.allowance_eq];omega)
  rw [hs.allowance_eq] at ha
  omega

theorem four_aux (pack : Packed n) (hq : q ∈ n.Y) : n.d q ≤ 4 := by
  by_cases hd : 3 ≤ n.d q
  · obtain ⟨_,_,hs⟩ := h.fit.run.support hq
    obtain ⟨r,hr,hw⟩ := h.selected pack hs hd
    have := hs.full h.basic hr hw
    have := h.five_bound pack hs hr
    omega
  omega

theorem at_four (pack : Packed n) (hs : SupportRows n q I J) (hd : n.d q = 4) (hr : r ∈ I) :
    rowWeight n r ≤ 3 + r.count q ∧ r.count q ≤ 1 := by
  have := h.five_bound pack hs hr
  have := hs.count h.basic hr
  have := (h.basic.normal.distinct _ (hs.row hr)).count (a := q)
  split at this <;> omega

end MainCase

#print axioms MainCase.four_aux
end KnuthNet
