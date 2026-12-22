import KnuthConjecture.Network.InnerOutside

set_option autoImplicit false

/-! # Charging at most one lost occurrence on the other branch -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {U Z W : List Nat} {v : Row} {L H : Rows} {o : Nat}

variable {P T B : List Nat} {S : Rows}

namespace InnerFace
variable (h : InnerFace σ n a q l g i j r s K t p b I J)
include h


theorem room (hm : Minor n.Y I J U Z) (hi : i ∈ U)
    (keep : ∀ u ∈ I.flatten, u ≠ y → (R.flatten ++ P).count u = n.d u) :
    I.length + (privateInputs n.X R P I.flatten).length ≤
      excess (R.flatten ++ P) U 2 + (if y = i then 1 else 2) := by
  have tight := h.tight_sizes hm hi
  let A := privateInputs n.X R P I.flatten
  have hnd : A.Nodup := by
    have e : A = (places n.X I).filter (fun t => (R.flatten ++ P).count t == 1) := by
      rw [places,List.filter_filter]
      exact List.filter_congr (fun _ _ => Bool.and_comm _ _)
    rw [e]
    exact tight.2.2.sublist List.filter_sublist
  have once (v) (hv : v ∈ A) : v = y := by
    obtain ⟨vi,vx,dv⟩ := privateInputs.mem.mp hv
    apply Classical.byContradiction
    intro ne
    rw [keep _ vi ne] at dv
    have he : v ∈ privateInputs n.X n.R n.P I.flatten := privateInputs.mem.mpr ⟨vi,vx,dv⟩
    have := List.length_pos_of_mem he
    have := h.sizes
    omega
  have hh : A.length ≤ 1 := nodup_length_le145 _ [y] hnd (fun _ e => List.mem_singleton.mpr (once _ e))
  have normal (V : List Nat) (hv : V ⊆ U) (ni : i ∉ V) (ny : y ∉ V) :
      V.length ≤ excess (R.flatten ++ P) V 2 := by
    have deg (u) (hu : u ∈ V) : 3 ≤ (R.flatten ++ P).count u := by
      have uf := hm.2.2.1 _ (hv hu)
      have uy := hm.1.mem_iff.mpr (List.mem_append_left _ (hv hu))
      rw [keep _ uf (fun e => ny (e ▸ hu))]
      apply h.basic.normal.branch _ uy
      rw [h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append]
      have := h.rows.iso.two uy uf (fun e => ni (e ▸ hu))
      omega
    have := excess_count _ _ 3 deg
    have := excess_count _ _ 2 (fun t e => Nat.le_trans (by decide : 2 ≤ 3) (deg t e))
    omega
  have nd := (List.nodup_append.mp (hm.1.nodup_iff.mp h.opt.run.lin.square.cols)).1
  have one := List.length_erase_of_mem hi
  have two := hm.2.1
  rw [excess_erase _ _ hi]
  change I.length + A.length ≤ _
  have none (hy : y ∈ U) : A.length = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    exact h.opt.run.lin.sep (privateInputs.mem.mp hv).2.1
      (hm.1.mem_iff.mpr (List.mem_append_left _ hy)) (once _ hv)
  by_cases my : y ∈ U.erase i
  · have := normal ((U.erase i).erase y)
      (fun _ e => List.mem_of_mem_erase (List.mem_of_mem_erase e))
      (fun e => nd.not_mem_erase (List.mem_of_mem_erase e)) ((nd.erase i).not_mem_erase)
    have := none (List.mem_of_mem_erase my)
    have := List.length_erase_of_mem my
    rw [excess_erase _ _ my,ite_eq_right (show y ≠ i from fun e => nd.not_mem_erase (e ▸ my))]
    omega
  have := normal (U.erase i) List.erase_subset nd.not_mem_erase my
  split
  · subst y
    have := none hi
    omega
  omega

theorem enough (sub : Sub σ τ)
    (fix : ∀ z ∈ places n.X I, Fixed τ.Dom (n.port z)) :
    Sufficient τ n.v (n.P.erase j) := by
  obtain ⟨u,hu⟩ := h.has_input
  obtain ⟨r,hr,ur⟩ := List.mem_flatten.mp (places.mem.mp hu).1
  have hx := h.ordinary h.external (h.rows.row hr) ur (places.mem.mp hu).2
  obtain ⟨f,hl,he⟩ := h.grant.affine _ (h.ends.gate.mem h.ends.two)
  refine ⟨f,hl,fun z hz h0 hh => ?_⟩
  have ax := base τ
  have ay := dom_translate ax hz
  have hv := (h.reads _ hx).2.symm.agree (sub.dom _ ax) (sub.dom _ ay) ((fix _ hu).eq ax ay)
  change τ.x0 (a u) = xor (τ.x0 (a u)) (z (a u)) at hv
  apply h.grant.sufficient_at h.inst (by have := h.index; omega) sub.dom (h.primary hx) z hz
  · cases e : z (a u) <;> simp [e] at hv ⊢
  intro t ht
  by_cases e : t = j
  · subst t
    exact he.agree (sub.dom _ ax) (sub.dom _ ay) (by rw [hl.map_xor,h0,Bool.xor_false])
  exact hh t ((List.mem_erase_of_ne e).mpr ht)

#print axioms room
theorem deleted (hm : Minor n.Y I J U Z) (hi : i ∈ U) (hs : s.Perm [j,x,y])
    (hx : x ∉ I.flatten) (pl : Plan σ τ n.v (places n.X I) 0)
    (ass : Assigned τ.Dom n.v (places n.X I) I) :
    ∃ ρ T W S B, Sub τ ρ ∧ Sub σ ρ ∧ Move ρ.Dom n.v n.X n.Y n.R (n.P.erase j) T W S B ∧
      bill σ ρ + cost T W S B ≤ n.linearCost := by
  let L := I ++ J.erase s
  have sj : s ∈ J := (List.mem_append.mp (h.rows.perm.mem_iff.mp h.ends.right.row)).resolve_left
    (fun e => h.out (List.mem_flatten.mpr ⟨_,e,h.ends.right.mem⟩))
  have jp : J.Perm (s :: J.erase s) := List.perm_cons_erase sj
  have hp : n.R.Perm (s::L) := h.rows.perm.trans ((jp.append_left _).trans List.perm_middle)
  have no : j ∉ L.flatten := by
    have := h.ends.right.single
    rw [hp.flatten.count_eq,List.flatten_cons,List.count_append] at this
    have := List.count_pos_iff.mpr h.ends.right.mem
    exact List.count_eq_zero.mp (by omega)
  have jp' := List.perm_cons_erase (h.ends.gate.port h.ends.two)
  have fe : j ∉ n.P.erase j := List.count_eq_zero.mp (by rw [List.count_erase_self,h.ends.right.port])
  have hr := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm hp
  have lin := ((hr.lin.fewer_ports List.erase_sublist).1.drop_private h.ends.right.aux no fe).1
  have cnt (u) (ne : u ≠ j) :
      s.count u + (L.flatten ++ n.P.erase j).count u = n.d u := by
    rw [Net.d,Net.L,List.count_append,List.count_append,hp.flatten.count_eq,jp'.count_eq,
      List.flatten_cons,List.count_append,List.count_cons,ite_eq_right (by simp [ne.symm]),Nat.add_assoc,Nat.add_zero]
  have pay : Solvent (n.Y.erase j) L (n.P.erase j) := by
    intro v hv
    have vy := List.mem_of_mem_erase hv
    have ne : v ≠ j := fun e => h.opt.run.lin.square.cols.not_mem_erase (e ▸ hv)
    have he := cnt _ ne
    rw [(h.basic.normal.distinct _ h.ends.right.row).count] at he
    by_cases vs : v ∈ s
    · have h2 : 2 ≤ n.R.flatten.count v := by
        have := List.count_pos_iff.mpr (h.opt.run.lin.square.det.mem vy)
        apply Nat.le_of_not_gt
        intro lt
        exact h.ends.right.separate h.opt.run vy (by omega) ne.symm vs
      have hd : 3 ≤ n.d v := h.basic.normal.branch _ vy h2
      split at he <;> omega
    rw [ite_eq_right vs] at he
    have hd : 2 ≤ n.d v := h.basic.normal.paid _ vy
    omega
  have eq : cost n.X (n.Y.erase j) L (n.P.erase j) + 2 = n.linearCost := by
    have h1 := lin.formula pay
    have h2 := h.opt.run.lin.formula h.basic.normal.paid
    change n.linearCost + _ = _ at h2
    rw [hp.length_eq,List.length_cons,hp.flatten.length_eq,List.flatten_cons,
      List.length_append (as := s),h.partner_short,jp'.length_eq,List.length_cons] at h2
    omega
  have jn : j ∉ U := fun e => h.out (hm.2.2.1 _ e)
  have jz := (List.mem_append.mp (hm.1.mem_iff.mp h.ends.right.aux)).resolve_left jn
  have mp : Minor (n.Y.erase j) I (J.erase s) U (Z.erase j) := by
    refine ⟨by simpa only [List.erase_append_right _ jn] using hm.1.erase j,hm.2.1,hm.2.2.1,?_⟩
    have sq := hm.2.2.2
    have sq' : Square Z (s :: J.erase s) :=
      ⟨sq.cols,jp.length_eq.symm.trans sq.size,fun z hz e => sq.det z hz (fun _ hv => e _ (jp.mem_iff.mp hv))⟩
    exact sq'.drop_private jz (fun e => no (by rw [show L = I ++ J.erase s from rfl,List.flatten_append]; exact List.mem_append_right _ e))
  have bz : (boundary (Z.erase j) I).length ≤ (boundary Z I).length :=
    (List.erase_sublist.filter _).length_le
  have keep (v) (hv : v ∈ I.flatten) (ne : v ≠ y) : (L.flatten ++ n.P.erase j).count v = n.d v := by
    have vj : v ≠ j := fun e => h.out (e ▸ hv)
    have vx : v ≠ x := fun e => hx (e ▸ hv)
    have he := cnt _ vj
    rwa [List.count_eq_zero.mpr (by simp [hs.mem_iff,vj,vx,ne]),Nat.zero_add] at he
  have free : q ∉ L.flatten := fun e => h.external (hp.flatten.mem_iff.mpr
    (by rw [List.flatten_cons]; exact List.mem_append_right _ e))
  have iso : Isolates (n.Y.erase j) I i := fun z hz => h.rows.iso z (hz.mono (fun _ e => List.mem_of_mem_erase e))
  have holds : Holds σ.Dom n.v L := hr.holds.subset (fun _ e => List.mem_cons_of_mem _ e)
  obtain ⟨_,_,_,_,_,sub,st⟩ := h.apply_plan lin holds free iso mp hi pl ass (h.room hm hi keep)
  have mv := st.move
  refine ⟨_,_,_,_,_,sub,st.sub,
    ⟨mv.lin,mv.holds,mv.inputs,fun _ e => List.mem_of_mem_erase (mv.names _ e),mv.route⟩,?_⟩
  have fee := st.toll.price
  have := h.tight_sizes hm hi
  unfold L at eq
  split at fee <;> omega

#print axioms deleted

end InnerFace
end KnuthNet
