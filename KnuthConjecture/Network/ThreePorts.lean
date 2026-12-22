import KnuthConjecture.Network.TriTerms

set_option autoImplicit false

/-! # The common gate of each pair and balance at index three -/

namespace KnuthNet.Three

open KnuthMatrix KnuthChart Restriction Restriction.Three

variable {σ : State145} {n : Net} {a f : Nat → Nat} {G : Program}
    {o i j r s d t u v w : Nat} {V : Values} {T : List Nat}

theorem Reading.five_match (h : Reading σ n a G V o)
    (hp : σ.Re.Perm (u :: v :: n.X.map a)) (hb : (n.X.map a).Perm [i,j,r,s,t])
    (hu : Relates σ [u,i,j]) (hv : Relates σ [v,r,s]) :
    Together n.X a G o i j := by
  let p := triple σ u i j
  let q := triple σ v r s
  let k := bias σ + signZ p + signZ q
  have pm := hp.trans ((hb.cons _).cons _)
  have nd := hp.nodup_iff.mp h.inst.normal.Renodup
  have nb : (n.X.map a).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  obtain ⟨f,inv⟩ := inverse_on nb
  obtain ⟨row,dom,hs⟩ := h.row hb nb
    [raw p (fun x => (A x).1),raw p (fun x => (A x).2),
     raw q (fun x => (B x).1),raw q (fun x => (B x).2),
     fun x => (C x).1] rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hs
  obtain ⟨ei,ej,er,es,et⟩ := hs
  let m : Pattern σ.Dom (target σ) V n.X G o (pair f i j p) (pair f r s q) (lone f t) k := by
    refine ⟨h.active,h.length,inverse_perm inv hb,row,dom,
      h.present inv dom (hb.symm.subset (by simp)) (hb.symm.subset (by simp)) ei ej,
      h.present inv dom (hb.symm.subset (by simp)) (hb.symm.subset (by simp)) er es,
      ⟨h.input inv (i := t) (p := false) (hb.symm.subset (by simp)) dom
        (by simpa using et),by simp [lone]⟩,?_⟩
    intro x
    have e := triangle (x := (A x).1) (y := (A x).2) hu (dom x) (congrFun ei x) (congrFun ej x)
    have l := triangle (x := (B x).1) (y := (B x).2) hv (dom x) (congrFun er x) (congrFun es x)
    have r : term σ (row x) t = (signZ (C x).1) := congrArg signZ (congrFun et x)
    rw [Bool.eq_iff_iff,target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ pm]
    simp only [goal,answer,Group.value,pair,lone,Bool.false_xor,Bool.and_true,p,q,k,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,ite_true,
      decide_eq_true_iff,Bool.false_eq_true,ite_false]
    omega
  exact together inv (m.meet rfl rfl)

theorem Reading.six_match (h : Reading σ n a G V o)
    (hp : σ.Re.Perm (u :: v :: w :: n.X.map a)) (hb : (n.X.map a).Perm [i,j,r,s,d,t])
    (hu : Relates σ [u,i,j]) (hv : Relates σ [v,r,s]) (hw : Relates σ [w,d,t]) :
    (bias σ + signZ (triple σ u i j) + signZ (triple σ v r s) +
      signZ (triple σ w d t)) % 3 = 0 ∧ Together n.X a G o i j := by
  let p := triple σ u i j
  let q := triple σ v r s
  let z := triple σ w d t
  let k := bias σ + signZ p + signZ q + signZ z
  have pm := hp.trans (((hb.cons _).cons _).cons _)
  have nd := hp.nodup_iff.mp h.inst.normal.Renodup
  have nb : (n.X.map a).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2
  obtain ⟨f,inv⟩ := inverse_on nb
  obtain ⟨row,dom,hs⟩ := h.row hb nb
    [raw p (fun x => (A x).1),raw p (fun x => (A x).2),
     raw q (fun x => (B x).1),raw q (fun x => (B x).2),
     raw z (fun x => (C x).1),raw z (fun x => (C x).2)] rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hs
  obtain ⟨ei,ej,er,es,ed,et⟩ := hs
  let m : Pattern σ.Dom (target σ) V n.X G o (pair f i j p) (pair f r s q) (pair f d t z) k := by
    refine ⟨h.active,h.length,inverse_perm inv hb,row,dom,
      h.present inv dom (hb.symm.subset (by simp)) (hb.symm.subset (by simp)) ei ej,
      h.present inv dom (hb.symm.subset (by simp)) (hb.symm.subset (by simp)) er es,
      h.present inv dom (hb.symm.subset (by simp)) (hb.symm.subset (by simp)) ed et,?_⟩
    intro x
    have e := triangle (x := (A x).1) (y := (A x).2) hu (dom x) (congrFun ei x) (congrFun ej x)
    have l := triangle (x := (B x).1) (y := (B x).2) hv (dom x) (congrFun er x) (congrFun es x)
    have r := triangle (x := (C x).1) (y := (C x).2) hw (dom x) (congrFun ed x) (congrFun et x)
    rw [Bool.eq_iff_iff,target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ pm]
    simp only [goal,answer,Group.value,pair,z,p,q,k,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,ite_true,
      decide_eq_true_iff]
    omega
  exact ⟨m.tight.1,together inv (m.meet rfl rfl)⟩

#print axioms Reading.five_match
#print axioms Reading.six_match

end KnuthNet.Three
