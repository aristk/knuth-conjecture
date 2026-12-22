import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.Branch

set_option autoImplicit false

/-! # The support of a private operand -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ ρ : State145} {a : Nat → Nat} {n : Net} {z : Bits} {Z : List Nat} {I J : Rows}
    {r : Row} {q i j e : Nat} {W : List Nat} {r₂ : Row} {U : List Nat} {α : Int}

def SmallSaving (n : Net) (q : Nat) :=
  ∀ ⦃I J⦄, SupportRows n q I J → ∀ r ∈ I, saving n q r ≤ 3

theorem large_saving (h : ¬SmallSaving n q) :
    ∃ I J, SupportRows n q I J ∧ ∃ r ∈ I, 4 ≤ saving n q r := by
  apply Classical.byContradiction
  intro hn
  exact h (fun _ _ hs _ he => Nat.le_of_not_gt (fun e => hn ⟨_,_,hs,_,he,e⟩))

namespace PrivateEnd
variable (pe : PrivateEnd n q r)
include pe

theorem supported (hs : SupportRows n q I J) : r ∈ I := by
  obtain ⟨s,h,he⟩ := List.mem_flatten.mp (hs.iso.mem pe.aux)
  exact pe.only (hs.row h) he ▸ h

theorem weight (h : MainCase σ n a) : saving n q r + 1 = rowWeight n r := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support pe.aux
  have hh := hs.count h.basic (pe.supported hs)
  rw [(h.basic.normal.distinct _ pe.row).count,ite_eq_left pe.mem,pe.degree] at hh
  omega

theorem low (h : MainCase σ n a) (sm : SmallSaving n q) : rowWeight n r ≤ 4 := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support pe.aux
  rw [← pe.weight h]
  have := sm hs r (pe.supported hs)
  omega

theorem thin (h : MainCase σ n a) (sm : SmallSaving n q)
    (hs : SupportRows n q I J) (he : r₂ ∈ I.erase r) :
    r₂.length = 3 ∧ (privateInputs n.X n.R n.P r₂).length = 0 := by
  have he' := List.mem_of_mem_erase he
  have nd := (List.nodup_append.mp (hs.perm.nodup_iff.mp h.fit.run.lin.square.rows)).1
  have off : q ∉ r₂ := fun e => (nd.mem_erase_iff.mp he).1 (pe.only (hs.row he') e)
  have hc := hs.count h.basic he'
  rw [pe.degree,List.count_eq_zero.mpr off] at hc
  have := sm hs _ he'
  have := h.basic.normal.wide _ (hs.row he')
  unfold rowWeight at hc
  omega

theorem branch (h : MainCase σ n a) (hy : i ∈ n.Y) (ne : q ≠ i) (hi : i ∈ r) :
    3 ≤ n.d i := by
  have mem := List.mem_flatten.mpr ⟨_,pe.row,hi⟩
  apply h.basic.normal.branch i hy
  have := List.count_pos_iff.mpr mem
  exact Nat.le_of_not_gt fun e => pe.separate h.fit.run hy (by omega) ne hi

theorem no_mixed (h : MainCase σ n a) (pack : Packed n) (sm : SmallSaving n q)
    (hy : j ∈ n.Y) (perm : r.Perm (q::j::W)) (hx : W ⊆ n.X) : False := by
  have nd := perm.nodup_iff.mp (h.basic.normal.distinct _ pe.row)
  have ne : q ≠ j := by simp at nd;exact nd.1.1
  obtain ⟨I,J,hs⟩ := h.fit.run.support pe.aux
  have hr := List.perm_cons_erase (pe.supported hs)
  have iso : Isolates n.Y (I.erase r) j := by
    intro z hz
    have e := hs.iso z hz
    rw [par_perm hr.flatten,List.flatten_cons,par_append,par_perm perm] at e
    change xor (xor (z q) (xor (z j) (parityOver W z))) _ = z q at e
    have hz' : parityOver W z = false :=
      par_zero (fun i hi => hz i (h.fit.run.lin.avoid (hx hi)))
    rw [hz'] at e
    simp only [Bool.xor_false] at e
    exact xor_residual e
  have supp : SupportRows n j (I.erase r) (r::J) :=
    ⟨hy,hs.perm.trans ((hr.append_right J).trans List.perm_middle.symm),iso⟩
  obtain ⟨s,he,hw⟩ := h.selected pack supp
    (pe.branch h hy ne (perm.mem_iff.mpr (by simp)))
  obtain ⟨_,_⟩ := pe.thin h sm hs he
  unfold rowWeight at hw
  omega

theorem two (h : MainCase σ n a) (pack : Packed n) (sm : SmallSaving n q)
    (len : r.length = 3) : ∃ i j, r.Perm [q,i,j] ∧
      ((i ∈ n.X ∧ j ∈ n.X) ∨ (i ∈ n.Y ∧ j ∈ n.Y)) := by
  have pos : 0 < (r.erase q).length := by rw [List.length_erase_of_mem pe.mem,len];decide
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨ne,mem⟩ := (h.basic.normal.distinct _ pe.row).mem_erase_iff.mp hi
  obtain ⟨j,hh⟩ := three_perm len pe.mem mem ne.symm
  have hu (l) (hl : l ∈ [q,i,j]) := h.fit.run.lin.rows l
    (List.mem_flatten.mpr ⟨_,pe.row,hh.mem_iff.mpr hl⟩)
  refine ⟨i,j,hh,?_⟩
  rcases List.mem_append.mp (hu i (by simp)) with ix | iy
  · exact .inl ⟨ix,(List.mem_append.mp (hu j (by simp))).resolve_right
      (fun jy => pe.no_mixed h pack sm jy (hh.trans ((List.Perm.swap _ _ []).cons q)) (by simpa))⟩
  exact .inr ⟨iy,(List.mem_append.mp (hu j (by simp))).resolve_left
    (fun jx => pe.no_mixed h pack sm iy hh (by simpa))⟩

end PrivateEnd

/-! ## The support of a private sum of two auxiliaries -/

theorem MainCase.hidden_pair (h : MainCase σ n a) (pv : PivotRow n q r) (off : q ∉ r)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j)
    (he : Same σ.Dom (n.port q) (fun v => xor (n.v v i) (n.v v j))) : False := by
  obtain ⟨k,run,hx,hv,hg,ho,_,fee,hy,_,more,_⟩ :=
    pv.install h.fit.run h.basic hi hj he
  obtain ⟨m,hm,mv,gl⟩ := h.redesign run hx hv hg ho fee
  have xd := gl.inputs.trans hx
  have hd : 3 ≤ k.d q := by
    have : 2 ≤ n.d q := h.opt.paid _ pv.aux
    have := more off
    omega
  have hq := gl.keep _ hy hd
  apply hm.no_pair_sum hq (by rw [gl.degree (List.mem_append_right _ hq)];exact hd)
    (xd.symm ▸ hi) (xd.symm ▸ hj) ne
  rw [Net.port,mv]
  exact he

namespace PrivateEnd
variable (pe : PrivateEnd n q r)
include pe

theorem enough (h : MainCase σ n a) (hs : SupportRows n q I J)
    (hi : i ∈ r) (hy : i ∈ n.Y) (ne : q ≠ i) :
    ∃ X, X ⊆ places n.X I ∧ X.Nodup ∧ 3 ≤ X.length := by
  have hp := List.perm_cons_erase (pe.supported hs)
  have hh := hs.iso.two hy (List.mem_flatten.mpr ⟨_,pe.supported hs,hi⟩) ne
  rw [hp.flatten.count_eq,List.flatten_cons,List.count_append,
    (h.basic.normal.distinct _ pe.row).count,ite_eq_left hi] at hh
  obtain ⟨s,hm,_⟩ := List.mem_flatten.mp (List.count_pos_iff.mp
    (by omega : 0 < (I.erase r).flatten.count i))
  have pv := hs.pivot h.fit.run (List.mem_of_mem_erase hm)
  have off : q ∉ s := fun e => ((List.nodup_append.mp
    (hs.perm.nodup_iff.mp h.fit.run.lin.square.rows)).1.mem_erase_iff.mp hm).1 (pe.only pv.row e)
  obtain ⟨X,hx,nd,eq⟩ := parity_support (places n.X I)
  have e : par n.v (places n.X I) = par n.v X := funext (fun z => eq (n.v z))
  have hv : Same σ.Dom (n.port q) (par n.v (places n.X I)) :=
    h.fit.run.lin.isolate h.fit.run.holds hs.aux hs.perm hs.iso
  rw [e] at hv
  have mem : X ⊆ n.X := fun _ e => (places.mem.mp (hx e)).2
  have nc := nonconstant h.inst (by have := h.big;omega)
  refine ⟨X,hx,nd,?_⟩
  match X with
  | [] => exact (h.opt.aux_varies nc h.basic pe.aux (hv.fixed ⟨false,fun _ _ => rfl⟩)).elim
  | [i] =>
    rw [show par n.v [i] = n.port i by funext x;exact Bool.xor_false _] at hv
    exact (h.opt.aux_not_input nc h.basic pe.aux (mem List.mem_cons_self) hv).elim
  | [i,j] =>
    rw [show par n.v [i,j] = fun x => xor (n.v x i) (n.v x j) by
      funext x;exact congrArg (xor _) (Bool.xor_false _)] at hv
    exact (h.hidden_pair pv off (mem List.mem_cons_self) (mem (by simp))
      (by simpa using nd) hv).elim
  | _::_::_::_ => simp

theorem cycle (h : MainCase σ n a) (pack : Packed n) (sm : SmallSaving n q)
    (hy : i ∈ n.Y) (hj : j ∈ n.Y) (perm : r.Perm [q,i,j]) (hs : SupportRows n q I J) :
    CycleBlock σ n a q I J := by
  have ne : q ≠ i := by
    have := perm.nodup_iff.mp (h.basic.normal.distinct _ pe.row)
    simp at this
    exact this.1.1
  have hr := pe.supported hs
  have len : r.length = 3 := perm.length_eq
  have aux (l) (hl : l ∈ r) : l ∈ n.Y := by
    have hm := perm.mem_iff.mp hl
    simp at hm
    rcases hm with rfl | rfl | rfl <;> first | exact pe.aux | assumption
  have eq : (places n.X I).Perm (places n.X (I.erase r)) := by
    have none : r.filter (fun i => n.X.contains i) = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun i hi => h.fit.run.lin.out (aux i
        (List.mem_filter.mp hi).1) (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
    have hh := (List.perm_cons_erase hr).flatten.filter (fun i => n.X.contains i)
    rw [List.flatten_cons,List.filter_append,none,List.nil_append] at hh
    exact hh
  obtain ⟨le,_⟩ := thin_rows (fun _ e => pe.thin h sm hs e)
  have := List.length_pos_of_mem hr
  have hl := List.length_erase_of_mem hr
  have hi := (List.perm_cons_erase hr).flatten.length_eq
  rw [List.flatten_cons,List.length_append] at hi
  refine ⟨h,pack,hs,by rw [pe.degree];omega,?_,?_,
    pe.enough h hs (perm.mem_iff.mpr (by simp)) hy ne⟩
  · rw [pe.degree,eq.length_eq]
    suffices (places n.X (I.erase r)).length ≤ (I.erase r).length by omega
    apply Nat.le_of_not_gt
    intro many
    obtain ⟨s,he,l,ls,lx,w,ws,wx,nw⟩ := primary_pair
      (fun _ e => h.basic.normal.distinct _ (hs.row (List.mem_of_mem_erase e))) many
    have hz := hs.row (List.mem_of_mem_erase he)
    obtain ⟨k,hk,hp⟩ := h.fit.run.row_pivot hz
    have kl := h.fit.run.lin.sep lx hp.aux
    have kw := h.fit.run.lin.sep wx hp.aux
    have width := (pe.thin h sm hs he).1
    have row : [k,l,w].Perm s := perm_of_nodup_subset145 _ _ (by simp [kl.symm,kw.symm,nw])
      (by simp [hk,ls,ws]) (by simp [width])
    have mem := List.mem_flatten.mpr ⟨s,List.mem_of_mem_erase he,hk⟩
    have kq : k ≠ q := by
      rintro rfl
      exact ((List.nodup_append.mp (hs.perm.nodup_iff.mp h.fit.run.lin.square.rows)).1.mem_erase_iff.mp
        he).1 (pe.only hz hk)
    have hd : 3 ≤ n.d k := by
      apply h.basic.normal.branch _ hp.aux
      rw [hs.perm.flatten.count_eq,List.flatten_append,List.count_append]
      have := hs.iso.two hp.aux mem kq.symm
      omega
    exact h.no_pair_sum hp.aux hd lx wx nw (h.fit.run.row_xor hz row.symm)
  intro k hk
  have hk := eq.mem_iff.mp hk
  obtain ⟨hm,hx⟩ := places.mem.mp hk
  obtain ⟨s,he,hk⟩ := List.mem_flatten.mp hm
  obtain ⟨_,zero⟩ := pe.thin h sm hs he
  have := h.degrees hx
  by_cases one : n.d k = 1
  · have := List.length_pos_of_mem (privateInputs.mem.mpr ⟨hk,hx,one⟩ :
        k ∈ privateInputs n.X n.R n.P s)
    omega
  omega

end PrivateEnd

/-! ## Deleting a private end outside the assigned rows -/

namespace SupportRows
variable (hs : SupportRows n q I J)
include hs

theorem private_out (pe : PrivateEnd n e r) (ne : e ≠ q) : e ∉ I.flatten := by
  intro hi
  have two := hs.iso.two pe.aux hi ne.symm
  have one := pe.single
  rw [hs.perm.flatten.count_eq,List.flatten_append,List.count_append] at one
  omega

theorem without_end (pe : PrivateEnd n e r) (ne : e ≠ q) :
    n.R.Perm (r :: (I ++ J.erase r)) :=
  hs.perm.trans (((List.perm_cons_erase (hs.other pe ne)).append_left I).trans List.perm_middle)

theorem minor_end (pe : PrivateEnd n e r) (ne : e ≠ q) (hm : Minor n.Y I J U Z) :
    Minor (n.Y.erase e) I (J.erase r) U (Z.erase e) ∧
      (boundary (Z.erase e) I).length = (boundary Z I).length := by
  have out := hs.private_out pe ne
  have he : e ∈ Z := (List.mem_append.mp (hm.1.mem_iff.mp pe.aux)).resolve_left
    (fun h => out (hm.2.2.1 e h))
  have perm : n.Y.Perm (e :: (U ++ Z.erase e)) :=
    hm.1.trans (((List.perm_cons_erase he).append_left U).trans List.perm_middle)
  have tail := List.Perm.cons_inv ((List.perm_cons_erase pe.aux).symm.trans perm)
  have eq := ((List.perm_cons_erase he).filter (fun i => I.flatten.contains i)).length_eq
  rw [List.filter_cons,ite_eq_right (by simpa only [List.contains_iff_mem] using out)] at eq
  refine ⟨⟨tail,hm.2.1,hm.2.2.1,?_⟩,eq.symm⟩
  have sq := hm.2.2.2
  obtain ⟨A,B,hp,hi⟩ := sq.inverse_rows he
  obtain ⟨s,hk,es⟩ := List.mem_flatten.mp (hi.mem he)
  have mem := hs.perm.mem_iff.mpr (List.mem_append_right _ (hp.mem_iff.mpr (List.mem_append_left _ hk)))
  rw [pe.only mem es] at hk
  exact sq.pivot_erase he hp hi hk

end SupportRows

namespace PrivateEnd
variable (pe : PrivateEnd n q r)
include pe

theorem left_over (h : MainCase σ n a) (hu : i ∈ r.erase q) :
    i ∈ n.U ∧ (i ∈ n.Y → 3 ≤ n.d i) := by
  obtain ⟨ne,mem⟩ := (h.basic.normal.distinct _ pe.row).mem_erase_iff.mp hu
  exact ⟨h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,pe.row,mem⟩),
    fun he => pe.branch h he ne.symm mem⟩

theorem depends (h : MainCase σ n a) (hu : i ∈ r.erase q)
    (fix : ∀ l ∈ (r.erase q).erase i, Fixed ρ.Dom (n.port l))
    (sub : Sub σ ρ) (hz : Shift ρ z) (st : Steady σ n z i) : Steady σ n z q := by
  have perm : r.Perm (q::i::(r.erase q).erase i) :=
    (List.perm_cons_erase pe.mem).trans ((List.perm_cons_erase hu).cons _)
  have hf := (h.fit.run.holds r pe.row).eq (sub.dom _ (base ρ))
    (sub.dom _ (dom_translate (base ρ) hz))
  have he : QuietOn n.v ρ.x0 (xorDir ρ.x0 z) ((r.erase q).erase i) :=
    fun l hl => (fix l hl).eq (base ρ) (dom_translate (base ρ) hz)
  apply (h.fit.atoms.affine h.fit.run.lin h.fit.run.holds q (List.mem_append_right _ pe.aux)).steady
    (hz.lift sub.dom) (sub.dom _ (base ρ))
  unfold par at hf
  rw [par_perm perm,par_perm perm] at hf
  let L := (r.erase q).erase i
  let x := ρ.x0
  let y := xorDir x z
  change xor (n.v x q) (xor (n.v x i) (parityOver L (n.v x))) =
    xor (n.v y q) (xor (n.v y i) (parityOver L (n.v y))) at hf
  rw [par_congr he,st _ (sub.dom _ (base ρ))] at hf
  exact Bool.xor_left_inj.mp hf

end PrivateEnd

end KnuthNet
