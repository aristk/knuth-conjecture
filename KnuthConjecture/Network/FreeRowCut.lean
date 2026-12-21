import KnuthConjecture.Network.FreeCancellation

set_option autoImplicit false

/-! # Deleting a fixed input alongside a private freely selectable input -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

/-- If the free name occurs in an equation, use it to set a pivot to
    zero. The row and at least one other position of the pivot vanish. -/
theorem Runs.free_row_move (h : Runs D u n) (hb : Basic n)
    (hi : i ∈ n.X) (hd : n.d i = 1) (hf : FreeAt D u n.v (n.X.erase i) i)
    (hr : i ∈ n.R.flatten) :
    ∃ E Z S P, (∀ x, E x → D x) ∧ Represents D E u n.v (n.X.erase i) ∧
      Move E n.v n.X n.Y n.R n.P (n.X.erase i) Z S P ∧
      cost (n.X.erase i) Z S P + 3 ≤ n.linearCost ∧
      ∀ t ∈ n.X, (∀ r ∈ n.R, i ∈ r → t ∉ r) → (S.flatten ++ P).count t = n.d t := by
  obtain ⟨r,hr,ir⟩ := List.mem_flatten.mp hr
  have hp := List.perm_cons_erase hr
  obtain ⟨b,hy,br,run,_,perm⟩ := h.promote hb.normal.distinct hi hd hp ir
  let k := {n with X := b :: n.X.erase i, Y := n.Y.erase b, R := n.R.erase r}
  change Runs D u k at run
  have pivot : PivotRow n b r := ⟨hy,hr,run.lin.square⟩
  have free : FreeAt D u n.v (n.X.erase i) b :=
    hf.pivot h hr ir (hb.normal.distinct _ hr) run perm rfl rfl
  let E x := D x ∧ n.v x b = false
  have rep : Represents D E u n.v (n.X.erase i) := free.select false
  have sub : ∀ x, E x → D x := fun _ hx => hx.1
  have hr' := h.restrict sub
  obtain ⟨S,P,mv,_,fee,cnt⟩ := pivot.clear hr' hb ⟨false,fun _ e => e.2⟩
  have ni : i ∉ S.flatten ++ P := by
    have := cnt i hi
    have := List.count_pos_iff.mpr ir
    exact List.count_eq_zero.mp (by omega)
  obtain ⟨lin,fee'⟩ := mv.lin.drop_inputs (U := [i]) (by simp) (by simpa) (by simpa using ni)
  have he : n.X.filter (fun t => ![i].contains t) = n.X.erase i := by
    rw [h.lin.inputs.erase_eq_filter]
    apply List.filter_congr
    intro j _; by_cases e : j = i <;> simp [e]
  rw [he] at lin fee'
  have m1 : Move E n.v n.X n.Y n.R n.P (n.X.erase i) (n.Y.erase b) S P :=
    ⟨lin,mv.holds,fun _ e => List.mem_of_mem_erase e,mv.names,mv.route⟩
  refine ⟨E,_,_,_,sub,rep,m1,?_,?_⟩
  · rw [count_once (hb.normal.distinct _ hr) br] at fee
    have : 2 ≤ n.d b := hb.normal.paid b hy
    have := h.wide _ hr
    change _ + 1 = _ at fee'
    omega
  intro t ht hn
  have := cnt t ht
  rw [List.count_eq_zero.mpr (hn _ hr ir)] at this
  omega

theorem Runs.free_row_cut (h : Runs D u n) (hb : Basic n) (ho : ¬Fixed D u)
    (hi : i ∈ n.X) (hd : n.d i = 1) (hq : q ∈ n.X) (ne : q ≠ i)
    (fixed : Fixed D (n.port q)) (hf : FreeAt D u n.v (n.X.erase i) i)
    (hr : i ∈ n.R.flatten) (hn : ∀ s ∈ n.R, i ∈ s → q ∉ s) :
    ∃ m, Runs D u m ∧ m.X ⊆ (n.X.erase i).erase q ∧
      (∀ j ∈ m.X, ∀ x, D x → m.v x j = n.v x j) ∧ m.price + n.d q + 4 ≤ n.price := by
  obtain ⟨E,Z,S,P,sub,rep,m1,fee,cnt⟩ := h.free_row_move hb hi hd hf hr
  have hr' := h.restrict sub
  obtain ⟨_,_,m2,fee''⟩ := m1.lin.fix m1.holds ((List.mem_erase_of_ne ne).mpr hq) (fixed.restrict sub)
  obtain ⟨m,_,tr,mx,hc⟩ := hr'.move hb (rep.varies ho) (m1.trans m2)
  have small : Represents D E u n.v m.X := by
    intro x hx
    obtain ⟨y,hy,eq,hw⟩ := rep _ hx
    exact ⟨y,hy,eq,fun _ e => hw _ (List.mem_of_mem_erase (mx ▸ e))⟩
  obtain ⟨t,rt,tx,tv,tg⟩ := small.lift tr.run rfl tr.val
  refine ⟨t,rt,by rw [tx,mx]; exact fun _ e => e,tv,?_⟩
  have := cnt _ hq hn
  rw [Net.price,tx,tg,← Net.price]
  omega

#print axioms Runs.free_row_cut

end KnuthNet
