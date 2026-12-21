import KnuthConjecture.Network.TrioProject

set_option autoImplicit false

/-! # No consumption beyond the three saved units in the projected row -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

namespace TrioProject
variable (h : TrioProject σ τ n a q i j u r k m)
include h

theorem first_X : k.X = n.X := by simp [h.one.inputs,Net.turn]
theorem inputs : m.X = n.X.erase j := h.two.inputs.trans (by rw [h.first_X])
theorem val : m.v = n.v := h.two.values.trans h.one.values

theorem fee : m.price + 3 = n.price := by
  have := h.one.price
  have := h.two.price
  have := h.turn.price h.fit.run
  have le : r.length = 4 := h.row.length_eq
  omega

theorem after : Fit τ m := by
  refine ⟨h.sub.inst,h.run,?_⟩
  rw [h.val,h.inputs]
  exact fun _ e => (h.fit.sub h.sub).atoms _ (List.mem_of_mem_erase e)

theorem names : i ∈ m.X := h.inputs.symm ▸ (List.mem_erase_of_ne h.distinct.1).mpr h.left

theorem degree : m.d i = 2 := by
  have hi : i ∈ k.X := h.first_X.symm ▸ h.left
  have hj : j ∈ k.X := h.first_X.symm ▸ h.right
  rw [h.two.uses hi hj h.distinct.1,
    h.one.degree hi h.distinct.2.1 (h.fit.run.lin.sep h.left h.turn.aux),
    h.one.degree hj h.distinct.2.2 (h.fit.run.lin.sep h.right h.turn.aux),h.once,h.swap.once]

theorem live : Live m.G m.o :=
  h.two.live h.turned (h.one.live (h.turn.run h.fit.run) h.basic.live List.mem_cons_self)
    (h.first_X.symm ▸ h.right)

theorem normal : Normal m.Y m.R m.P := by
  have hi : i ∈ k.X := h.first_X.symm ▸ h.left
  have hj : j ∈ k.X := h.first_X.symm ▸ h.right
  have uq := h.fit.run.lin.sep h.third h.turn.aux
  have hq : q ∈ r := h.row.mem_iff.mpr (by simp)
  have no (s) (hs : s ∈ (n.turn q r).R) (hu : u ∈ s) (hmem : q ∈ s) :=
    uq (h.toTrio.apart hs h.rotate.swap.in_row hq hu hmem)
  have hn := h.one.normal (h.turn.run h.fit.run) h.turn_normal
    (List.mem_cons_of_mem _ h.third) List.mem_cons_self no
  apply h.two.normal h.turned hn hi hj
  intro l hl il jl
  rw [h.one.rows] at hl
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
  obtain ⟨w,ws,wi⟩ := List.mem_map.mp il
  obtain ⟨c,cs,cj⟩ := List.mem_map.mp jl
  exact h.distinct.1 (h.toTrio.apart hs h.in_row h.swap.in_row
    (((replaceName.eq h.distinct.2.1 _).mp wi).1 ▸ ws)
    (((replaceName.eq h.distinct.2.2 _).mp cj).1 ▸ cs))

theorem separates : Separates τ.Dom m := by
  unfold Separates
  rw [h.val,h.inputs]
  intro x hx y hy he
  apply h.applies h.sub x hx y hy
  intro l hl
  by_cases eq : l = j
  · subst l
    exact h.clash.symm.agree hx hy (he _ ((List.mem_erase_of_ne h.distinct.1).mpr h.left))
  exact he _ ((List.mem_erase_of_ne eq).mpr hl)

theorem linear (hi : ¬AndInput n i) (hj : ¬AndInput n j) :
    ∀ g ∈ m.G, g.reads i → g.conj = false := by
  apply h.two.linear
  · exact h.one.linear (fun g hg hr => Bool.eq_false_iff.mpr fun hc => hi ⟨g,hg,hc,hr⟩)
      (fun e => (h.distinct.2.1 e).elim)
  exact fun _ => h.one.linear (fun g hg hr => Bool.eq_false_iff.mpr fun hc => hj ⟨g,hg,hc,hr⟩)
    (fun e => (h.distinct.2.2 e).elim)

end TrioProject
end KnuthNet
