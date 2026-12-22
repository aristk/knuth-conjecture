import KnuthConjecture.Network.SelectedRow

set_option autoImplicit false

/-! # Dropping one external port on the blocking face

Replace the first gate by an XOR with two copies of the fixed
operand. This is correct up to output phase. Neither copy needs
to be restored after the assignment. -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n : Net} {D : Domain} {s : Sig} {i j : Nat} {g : Box}
    {T Z Q P L : List Nat} {S : Rows} {v : Values}

theorem FirstAnd.mem (h : FirstAnd n g) (hr : g.reads i) : i ∈ n.U := hr.mem h.left h.right

theorem FirstAnd.port (h : FirstAnd n g) (hr : g.reads i) : i ∈ n.P := by
  obtain ⟨ha,hb⟩ := box_refs h.gate n.o
  refine mem_ports.mpr ⟨?_,h.mem hr⟩
  rcases hr with rfl | rfl <;> assumption

theorem FirstAnd.replace (h : FirstAnd n g) (run : Runs D s n) (hb : Basic n)
    (hi : g.reads i) (hj : g.reads j) (ne : i ≠ j) (hd : Fixed D (n.port g.dst)) :
    ∃ G, Chain n.U G n.o ∧ Sound D n.v G ∧ Live G n.o ∧
      G.length = n.G.length ∧ (ports n.U G n.o).Perm (i :: n.P.erase j) := by
  obtain ⟨H,hp,hc,_⟩ := run.chain.early h.gate h.left h.right
  let k : Box := ⟨g.dst,i,i,false⟩
  have hm := h.mem hi
  have he : n.P.Perm (j :: i :: ports n.U H n.o) := by
    apply List.Perm.trans ((refs_perm hp n.o).filter (fun i => n.U.contains i))
    rcases Box.ports hi hj ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [refs,h.left,h.right,ports]
      exact List.Perm.swap _ _ _
    simp [refs,h.left,h.right,ports]
  have hl : Live (g :: H) n.o := by
    intro b he
    exact (refs_perm hp _).mem_iff.mp (hb.live b (hp.mem_iff.mpr he))
  refine ⟨k::H,⟨hm,hm,hc.2.2.1,hc.2.2.2⟩,?_,?_,hp.length_eq.symm,?_⟩
  · intro b hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hd.same ⟨false,fun x _ => Bool.xor_self (n.v x i)⟩
    exact run.sound _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hy))
  · intro b hy
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hl.first hc
    exact hl.tail hc b hy
  have ht := he.erase j
  rw [List.erase_cons_head] at ht
  simpa [k,ports,refs,List.filter_cons,hm] using (ht.symm.cons i)

theorem Routes.with_fixed (h : Routes D v v P Q) (hc : Clear D v Q)
    (hi : Fixed D (wire v i)) (hp : L.Perm (i :: P)) :
    ∃ B, Routes D v v L B ∧ B.Perm Q := by
  obtain ⟨f,rfl,hf⟩ := h
  have he : ∃ t : Wiring, t i = (none : Option Nat) ∧ ∀ j ∈ P, t j = f j := by
    refine ⟨fun j => if j = i then none else f j,ite_eq_left rfl,?_⟩
    intro j hj
    by_cases ne : j = i
    · subst j
      simp only [ite_true]
      cases e : f i with
      | none => rfl
      | some b =>
        have hv := hf i hj
        rw [e] at hv
        exact (hc b (List.mem_filterMap.mpr ⟨_,hj,e⟩) (hv.symm.fixed hi)).elim
    exact ite_eq_right ne
  obtain ⟨t,ht,eq⟩ := he
  refine ⟨L.filterMap t,⟨t,rfl,?_⟩,?_⟩
  · intro j hj
    rcases List.mem_cons.mp (hp.mem_iff.mp hj) with rfl | hj
    · rw [ht]; exact hi.same (Fixed.const D false)
    rw [eq j hj]
    exact hf _ hj
  simpa [ht,filter_agree eq] using hp.filterMap t

theorem FirstAnd.block_move (h : FirstAnd n g) (run : Runs D s n) (hb : Basic n)
    (ht : ¬Fixed D s) (hi : g.reads i) (hj : g.reads j) (ne : i ≠ j)
    (hf : Fixed D (n.port i)) (hd : Fixed D (n.port g.dst))
    (hm : Move D n.v n.X n.Y n.R (n.P.erase j) T Z S Q) :
    ∃ m, Runs D s m ∧ m.X = T ∧ m.v = n.v ∧
      m.price + n.linearCost ≤ n.price + cost T Z S Q := by
  obtain ⟨G,hc,hs,hl,len,he⟩ := h.replace run hb hi hj ne hd
  obtain ⟨W,J,L,hk,hn,hu,le⟩ := hm.finalize
  obtain ⟨B,hb',pe⟩ := hk.route.with_fixed hu hf he
  obtain ⟨f,o,tr⟩ := hc.trace hs (fun e => ht (run.result.fixed e)) hb'
    (fun _ e => hk.lin.ports _ (pe.mem_iff.mp e)) (by
      intro i hy
      apply hc.sep
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (hk.inputs _ hy)
      exact List.mem_append_right _ (hk.names _ hy))
  let m := {n with X := T,Y := W,R := J,G := rewrite f G,o := o}
  have hr : Runs D s m := ⟨hk.lin.program_ports _ _,hk.holds,hn.wide,tr.chain,tr.sound,
    run.result.trans tr.result⟩
  refine ⟨m,hr,rfl,rfl,?_⟩
  have ports : (ports n.U G n.o).length = n.P.length := by
    rw [he.length_eq,List.length_cons,List.length_erase_of_mem (h.port hj)]
    have := List.length_pos_of_mem (h.port hj)
    omega
  have fee := hc.fee hl tr.action (by rw [tr.output]; simp)
  rw [tr.input,pe.length_eq,ports,len] at fee
  have := run.linear hb.normal.paid
  have := hk.lin.formula hn.paid
  have hv : m.price + 2 * J.length = T.length + J.flatten.length + (rewrite f G).length := hr.price
  omega

#print axioms FirstAnd.block_move



end KnuthNet
