import KnuthConjecture.Network.JoinGate

set_option autoImplicit false

/-! # A private external input and two blocked gates -/

namespace KnuthNet

open KnuthMatrix

variable {U V : List Nat} {G : Program} {o i j : Nat} {v : Values}
  {D : Domain} {s : Sig} {g b : Box} {n : Net}

theorem Chain.block_reader (h : Chain U G o) (hs : Sound D v G) (hl : Live G o)
    (ht : ¬Fixed D (wire v o)) (hi : i ∈ U) (hv : ∀ t, t ∈ V ↔ t ∈ U ∧ t ≠ i)
    (hf : Fixed D (wire v i)) (hg : g ∈ G) (hr : g.reads i)
    (hb : Fixed D (wire v g.dst)) :
    ∃ H r, Chain V H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length + 2 ≤ G.length := by
  by_cases many : 2 ≤ (refs G o).count i
  · obtain ⟨H,r,hc,hw,he,hlen,_⟩ := h.mark_many hl hs ht (M := [i]) (L := [])
      (by simp [hi]) (by simp) (by simpa using hv) (by simp) (by simp) (by simpa) (by simp)
    simp at hlen
    exact ⟨_,_,hc,hw,he,by omega⟩
  have hm : i ∈ refs G o := hr.elim (fun e => e.symm ▸ (box_refs hg o).1)
    (fun e => e.symm ▸ (box_refs hg o).2)
  have := List.count_pos_iff.mpr hm
  have sole := sole_of_count hg hr (o := o) (by omega)
  have ap : Apart [i] G := by
    intro b hb h1 h2
    have he (H : Program) (hh : b ∈ H) : 2 ≤ (refs H o).count i := by
      have ha := List.mem_singleton.mp h1
      have hc := List.mem_singleton.mp h2
      induction H with
      | nil => contradiction
      | cons a H ih =>
        rcases List.mem_cons.mp hh with rfl | hh
        · simp [refs,ha,hc]
        rw [refs,List.count_cons,List.count_cons]
        have := ih hh
        omega
    exact many (he G hb)
  obtain ⟨H,r,hc,hw,he,_,fee⟩ := h.mark_many hl hs ht (M := [i]) (L := [i])
    (by simp [hi]) (by simp) (by simpa using hv) (by simp) (by simp [Ne.symm sole.out])
    (by simp) (by
      intro b hm hh
      rw [sole.only b hm (by simpa [Box.reads,eq_comm] using hh)]
      exact hb)
  have := fee ap ⟨i,by simp,hm⟩
  simp at this
  exact ⟨_,_,hc,hw,he,by omega⟩

theorem Runs.block_next (h : Runs D s n) (hl : Live n.G n.o) (ho : ¬Fixed D s)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j) (hd : n.d i = 1)
    (hg : g ∈ n.G) (gi : g.reads i) (gj : g.reads j)
    (hb : b ∈ n.G) (br : b.reads g.dst)
    (hf : Fixed D (n.port g.dst)) (hf' : Fixed D (n.port b.dst)) :
    ∃ m, Runs D s m ∧ m.X = n.X.erase i ∧ m.v = n.v ∧ m.price + 4 ≤ n.price := by
  have pair := Box.ports gi gj ne
  have ih : i ∈ n.U := List.mem_append_left _ hi
  have jh : j ∈ n.U := List.mem_append_left _ hj
  have ha : g.a ∈ n.U ∧ g.b ∈ n.U := by rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ih,jh]
  obtain ⟨G,perm,hc,_⟩ := h.chain.early hg ha.1 ha.2
  have old : G ⊆ n.G := fun _ e => perm.mem_iff.mpr (List.mem_cons_of_mem _ e)
  have live : Live G n.o := by
    intro t ht
    have hm := (refs_perm perm n.o).mem_iff.mp (hl _ (old ht))
    have hn (v) (hv : v ∈ n.U) : t.dst ≠ v :=
      fun e => h.chain.sep hv (mem_ids.mpr ⟨_,old ht,e⟩)
    exact (List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left (hn _ ha.1))).resolve_left (hn _ ha.2)
  have nh : b ≠ g := by
    intro e
    rw [e] at br
    exact br.elim hc.fresh.1 hc.fresh.2
  have ext := (Net.private_reader hi hd hg gi).1
  have hn : i ∉ refs G n.o := by
    rw [n.degree ih,(refs_perm perm _).count_eq,refs,List.count_cons,List.count_cons] at hd
    apply List.count_eq_zero.mp
    rcases gi with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at hd <;> omega
  let X := n.X.erase i
  let V := X ++ n.Y
  have pm : n.U.Perm (i :: V) := (List.perm_cons_erase hi).append_right n.Y
  obtain ⟨ni,nd⟩ := List.nodup_cons.mp (pm.nodup_iff.mp h.lin.names)
  have sub (t) (ht : t ∈ V) := pm.mem_iff.mpr (List.mem_cons_of_mem _ ht)
  have hh : Chain (g.dst :: V) G n.o := by
    apply hc.2.2.2.change
    · intro t h1 h2
      rcases List.mem_cons.mp h2 with rfl | h2
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ ((List.mem_cons.mp (pm.mem_iff.mp h2)).resolve_left fun e => hn (e ▸ h1))
    intro t ht
    exact hc.2.2.2.sep (List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right (sub _)))
  have hu : ∀ t, t ∈ V ↔ t ∈ g.dst :: V ∧ t ≠ g.dst := by
    intro t
    have nf : g.dst ∉ V := fun e => hc.2.2.1 (sub _ e)
    by_cases he : t = g.dst <;> simp [he,nf]
  obtain ⟨H,r,chain,sound,result,len⟩ := hh.block_reader
    (fun _ e => h.sound _ (old e)) live (fun e => ho (h.result.fixed e)) List.mem_cons_self hu
    hf ((List.mem_cons.mp (perm.mem_iff.mp hb)).resolve_left nh) br hf'
  let m := {n with X := X,G := H,o := r}
  have hm : Runs D s m :=
    ⟨⟨nd,fun _ e => (List.mem_cons.mp (pm.mem_iff.mp (h.lin.rows _ e))).resolve_left
      (fun he => ext (he ▸ e)),fun _ e => (mem_ports.mp e).2,h.lin.square⟩,
      h.holds,h.wide,chain,sound,h.result.trans result⟩
  have := perm.length_eq
  have := List.length_pos_of_mem hi
  refine ⟨m,hm,rfl,rfl,?_⟩
  simp only [m,X,Net.gates,Net.price,List.length_cons,List.length_erase_of_mem hi] at *
  omega

#print axioms Runs.block_next

end KnuthNet
