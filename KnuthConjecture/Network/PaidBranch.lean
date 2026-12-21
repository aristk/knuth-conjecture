import KnuthConjecture.Network.PivotPrice

set_option autoImplicit false

/-! # A ternary row on two ordinary inputs cannot branch -/

namespace KnuthNet

open KnuthMatrix KnuthChart RowPair

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k t : Nat}
    {l : Sig} {r : Row} {b : Bool}

theorem PaidPair.second_zero (h : PaidPair σ n a q l i j p)
    (hc : ∀ b, bill σ (side σ a i j p b) = 6) :
    ∃ b, ∃ t ∈ (side σ a i j p b).S, t ∉ (side σ a i j p b).Re ∧
      ¬Same (side σ a i j p b).Dom (n.port i) (coord t) := by
  obtain ⟨d,u,hu,hu',hv,_⟩ := h.cancel
  let τ := side σ a i j p (!d)
  have ht := (h.sub (!d)).inst
  have real := opposite_real h.inst h.pivot hu hu'
  have sub : τ.S ⊆ σ.Re := by
    intro w hw
    have hh := (mem_reps145 (sect145 σ _ p (!d)) w).mp hw
    exact real_of_mem h.inst ((mem_nz145 _ w).mp hh.1).1
  obtain ⟨v,hm,hn⟩ := collision_zero h.inst ht (h.rank _) sub (Int.le_of_eq (hc _).symm)
    (h.reads _ h.left).1 (h.reads _ h.right).1 (fun e => h.ne (h.injective h.left h.right e))
    (same_of_col ht (xor11_colEq h.different (!d)))
  refine ⟨!d,v,hm,hn,?_⟩
  intro he
  have eq := coord_equal (h.sub d).inst (((h.reads _ h.left).2.restrict (h.sub d).dom).symm.trans hv)
  have hs : Same τ.Dom (n.port i) (coord u) :=
    ((h.reads _ h.left).2.restrict (h.sub (!d)).dom).trans (same_of_col ht eq)
  exact hn ((hs.symm.trans he).name ht (ht.pre.realSub u real) hm ▸ real)

structure PaidBranch (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig)
    (i j p k : Nat) (r : Row) : Prop extends PaidPair σ n a q l i j p where
  turn : PivotRow n k r
  row : r.Perm [k,i,j]
  branch : 3 ≤ n.d k

namespace PaidBranch

variable (h : PaidBranch σ n a q l i j p k r)
include h

theorem fixed (b) : Fixed (side σ a i j p b).Dom (n.port k) := by
  have hx := h.opt.run.holds _ h.turn.row
  rw [show par n.v r = par n.v [k,i,j] from funext (fun x => par_perm h.row (n.v x))] at hx
  change Fixed σ.Dom (fun x => xor (n.v x k) (xor (n.v x i) (xor (n.v x j) false))) at hx
  simp only [Bool.xor_false] at hx
  exact ((show Same σ.Dom (n.port k) (fun x => xor (n.v x i) (n.v x j)) from hx).restrict
    (h.sub b).dom).fixed (h.clash b)

theorem clear (hs : Sub (side σ a i j p b) ρ) :
    ∃ S P, Move ρ.Dom n.v n.X n.Y n.R n.P n.X (n.Y.erase k) S P ∧
      cost n.X (n.Y.erase k) S P + 3 ≤ n.linearCost ∧
      ∀ t ∈ n.X, t ≠ i → t ≠ j → 1 ≤ (S.flatten ++ P).count t := by
  obtain ⟨S,P,hm,_,fee,counts⟩ := h.turn.clear
    (h.grant.sub (sub_trans (h.sub b) hs)).run h.basic ((h.fixed b).restrict hs.dom)
  have len : r.length = 3 := h.row.length_eq
  have one := count_once (h.basic.normal.distinct _ h.turn.row) (h.row.mem_iff.mpr (by simp : k ∈ [k,i,j]))
  have := h.branch
  refine ⟨_,_,hm,by omega,?_⟩
  intro t ht ni nj
  have hc := counts _ ht
  have nk := h.opt.run.lin.sep ht h.turn.aux
  rw [List.count_eq_zero.mpr (show t ∉ r by rw [h.row.mem_iff];simp [ni,nj,nk])] at hc
  have hd : 1 ≤ n.d t := List.count_pos_iff.mpr (h.basic.used t ht)
  omega

theorem project (b) (hc : bill σ (side σ a i j p b) ≤ 6) :
    let τ := side σ a i j p b
    ∃ m, Grant τ m l ∧ Separates τ.Dom m ∧ m.price + 4 ≤ n.price ∧
      m.X = n.X.erase j ∧ m.v = n.v := by
  intro τ
  have big := h.big
  have hp : 10 < phi11 τ := by unfold τ;unfold bill at hc;omega
  have ht := h.grant.sub (h.sub b)
  obtain ⟨_,_,mv,fee,_⟩ := h.clear (b := b) (sub_refl ht.inst)
  obtain ⟨_,_,mx,cost⟩ := mv.lin.join mv.holds h.rj h.li h.ne.symm (h.clash b).symm
  obtain ⟨m,_,hr,hx,he⟩ := ht.run.move h.basic (varies_large ht.inst hp) (mv.trans mx)
  refine ⟨m,ht.rebuilt hr,?_,by omega,hx,hr.val⟩
  intro x hs y hu eq
  rw [hr.val,hx] at eq
  apply h.separates _ ((h.sub b).dom x hs) _ ((h.sub b).dom y hu)
  intro w hw
  by_cases ne : w = j
  · subst w
    exact (h.clash b).symm.agree hs hu (eq _ ((List.mem_erase_of_ne h.ne).mpr h.li))
  exact eq _ ((List.mem_erase_of_ne ne).mpr hw)

theorem impossible : False := by
  have big := h.big
  have both := h.costs (by
    intro b hb
    obtain ⟨m,ht,_,hl,_⟩ := h.project b (by omega)
    have hd := h.rank b
    have := h.limit ht (by unfold bill at hb; omega) (by omega)
    omega)
  obtain ⟨b,t,ht,hz,hn⟩ := h.second_zero both
  have hc := both b
  obtain ⟨m,hm,sep,le,hx,hv⟩ := h.project b (by omega)
  unfold bill at hc
  have := h.bad
  have := h.rank b
  obtain ⟨u,hu,hu',_⟩ := h.zero hm sep (by omega) (by omega) (by omega) ht hz
  rw [Net.port,hv] at hu'
  rw [hx] at hu
  obtain ⟨nj,hm'⟩ := h.opt.run.lin.inputs.mem_erase_iff.mp hu
  have ni : u ≠ i := fun e => hn (e ▸ hu')
  obtain ⟨ρ,hs,_,hp,hd,hf⟩ := zero_section hm.inst (hm.inst.accepts (by omega)) (by omega) ht hz
  obtain ⟨_,_,mv,fee,count⟩ := h.clear hs
  have mem := count u hm' ni nj
  obtain ⟨_,_,mf,cf⟩ := mv.lin.fix mv.holds hm' ((hu'.restrict hs.dom).fixed hf)
  obtain ⟨_,_,mx,cx⟩ := mf.lin.join mf.holds ((List.mem_erase_of_ne nj.symm).mpr h.rj)
    ((List.mem_erase_of_ne ni.symm).mpr h.li) h.ne.symm ((h.clash b).symm.restrict hs.dom)
  have grant := h.grant.sub (sub_trans (h.sub b) hs)
  obtain ⟨_,_,hr,_,he⟩ := grant.run.move h.basic (varies_large hs.inst (by omega))
    (mv.trans (mf.trans mx))
  have := h.limit (grant.rebuilt hr) (by omega) (by omega)
  unfold bill at this
  omega

#print axioms impossible



end PaidBranch
theorem PaidFront.no_branch (h : PaidFront σ n a q l) (hr : r ∈ n.R)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hp : r.Perm [k,i,j]) :
    n.d k ≤ 2 := by
  have ir : i ∈ r := hp.mem_iff.mpr (by simp)
  have jr : j ∈ r := hp.mem_iff.mpr (by simp)
  have ne : i ≠ j := fun e => (List.nodup_cons.mp (List.nodup_cons.mp
    (hp.nodup_iff.mp (h.basic.normal.distinct _ hr))).2).1 (List.mem_singleton.mpr e)
  obtain ⟨p,hp'⟩ := h.pair (h.ordinary h.external hr ir hi) (h.ordinary h.external hr jr hj) ne
  obtain ⟨w,hw,ht⟩ := h.opt.run.row_pivot hr
  have ew : w = k := by
    have := h.opt.run.lin.out ht.aux
    simpa [show w ≠ i by rintro rfl; contradiction,show w ≠ j by rintro rfl; contradiction] using
      hp.mem_iff.mp hw
  subst w
  exact Nat.le_of_not_gt (fun e => PaidBranch.impossible ⟨hp',ht,hp,e⟩)

#print axioms PaidFront.no_branch



end KnuthNet
