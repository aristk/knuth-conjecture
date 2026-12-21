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
theorem Runs.free_row_cut (h : Runs D u n) (hb : Basic n) (ho : ¬Fixed D u)
    (hi : i ∈ n.X) (hd : n.d i = 1) (hq : q ∈ n.X) (ne : q ≠ i)
    (fixed : Fixed D (n.port q)) (hf : FreeAt D u n.v (n.X.erase i) i)
    (hr : i ∈ n.R.flatten) (hn : ∀ s ∈ n.R, i ∈ s → q ∉ s) :
    ∃ m, Runs D u m ∧ m.X ⊆ (n.X.erase i).erase q ∧
      (∀ j ∈ m.X, ∀ x, D x → m.v x j = n.v x j) ∧ m.price + n.d q + 4 ≤ n.price := by
  obtain ⟨r,hr,ir⟩ := List.mem_flatten.mp hr
  have hp := List.perm_cons_erase hr
  obtain ⟨b,hy,br,run,_,perm⟩ := h.promote hb hi hd hp ir
  let k := {n with X := b :: n.X.erase i, Y := n.Y.erase b, R := n.R.erase r}
  change Runs D u k at run
  have pivot : PivotRow n b r := ⟨hy,hr,run.lin.square⟩
  have free : FreeAt D u n.v (n.X.erase i) b := by
    intro x hx
    obtain ⟨y,hy,he,ht,hne⟩ := hf x hx
    refine ⟨y,hy,he,ht,?_⟩
    intro eq
    have same : ∀ j ∈ k.U, n.v x j = n.v y j := by
      apply run.lin.unique
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact eq
        exact ht _ hj
      exact fun _ e => (run.holds _ e).eq hx hy
    have hrest : parityOver (r.erase i) (n.v x) = parityOver (r.erase i) (n.v y) := by
      apply par_congr
      intro j hj
      obtain ⟨hn,hj'⟩ := (hb.normal.distinct _ hr).mem_erase_iff.mp hj
      exact same _ ((List.mem_cons.mp (perm.mem_iff.mp (h.lin.rows _
        (List.mem_flatten.mpr ⟨_,hr,hj'⟩)))).resolve_left hn)
    have hh : parityOver r (n.v x) = parityOver r (n.v y) := (h.holds r hr).eq hx hy
    rw [par_perm (List.perm_cons_erase ir),par_perm (List.perm_cons_erase ir)] at hh
    change xor (n.v x i) (parityOver (r.erase i) (n.v x)) =
      xor (n.v y i) (parityOver (r.erase i) (n.v y)) at hh
    rw [hrest] at hh
    exact hne (Bool.xor_left_inj.mp hh)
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
  obtain ⟨_,_,m2,fee''⟩ := lin.fix mv.holds ((List.mem_erase_of_ne ne).mpr hq) (fixed.restrict sub)
  obtain ⟨m,_,tr,mx,hc⟩ := hr'.move hb (rep.varies ho) (m1.trans m2)
  have small : Represents D E u n.v m.X := by
    intro x hx
    obtain ⟨y,hy,eq,hw⟩ := rep _ hx
    exact ⟨y,hy,eq,fun _ e => hw _ (List.mem_of_mem_erase (mx ▸ e))⟩
  obtain ⟨t,rt,tx,tv,tg⟩ := small.lift tr.run rfl tr.val
  refine ⟨t,rt,by rw [tx,mx]; exact fun _ e => e,tv,?_⟩
  have cq := cnt q hq
  rw [List.count_eq_zero.mpr (hn _ hr ir)] at cq
  rw [count_once (hb.normal.distinct _ hr) br] at fee
  have : 2 ≤ n.d b := hb.normal.paid b hy
  have := h.wide _ hr
  change _ + 1 = _ at fee'
  rw [Net.price,tx,tg,← Net.price]
  omega

#print axioms Runs.free_row_cut

end KnuthNet
