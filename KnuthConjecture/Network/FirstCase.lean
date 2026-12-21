import KnuthConjecture.Network.PassLabels

set_option autoImplicit false

/-! # The possible inputs of a first AND in a maximal counterexample -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n : Net} {I J : Rows} {r : Row} {q : Nat} {g : Box}
    {e : Nat} {s₁ : Row}

theorem CycleBlock.private_partner_bound (h : CycleBlock σ n a q I J)
    (pq : PrivateEnd n q r) (first : FirstAnd n g) (gq : g.reads q) (ge : g.reads e)
    (ne : q ≠ e) (pe : PrivateEnd n e s₁) : s₁.length ≤ 4 := by
  obtain ⟨_,_,_,_,side⟩ := h.face first.gate first.conj gq
  have large := h.support.1
  have := h.few
  have d := pq.degree
  have hp := List.perm_cons_erase (pq.supported h.rows)
  have := hp.length_eq
  rw [List.length_cons] at this
  obtain ⟨s,hs⟩ := List.exists_mem_of_length_pos (show 0 < (I.erase r).length by omega)
  have nd := (List.nodup_append.mp (h.rows.perm.nodup_iff.mp h.fit.run.lin.square.rows)).1
  obtain ⟨ns,hm⟩ := nd.mem_erase_iff.mp hs
  have hh := h.rows.count h.basic hm
  rw [List.count_eq_zero.mpr (fun he => ns (pq.only (h.rows.row hm) he))] at hh
  have := h.basic.normal.wide _ (h.rows.row hm)
  have := side.private_bound h.rows hm ge ne.symm pe
  unfold rowWeight at *
  omega

namespace PrivateGate
variable (h : PrivateGate σ n a q g e r)
include h

theorem reverse (pq : PrivateEnd n q s₁) : PrivateGate σ n a e g q s₁ :=
  ⟨h.toMainCase,h.gate,h.right,h.left,h.ne.symm,pq⟩

theorem small_end (pack : Packed n) (max : MaxInputs σ n) (pq : PrivateEnd n q s₁)
    (sm : SmallSaving n e) (len : r.length = 3)
    (cond : SmallSaving n q ∨ (Balanced σ ∧ ¬EvenPort σ n e)) : False := by
  obtain ⟨i,j,perm,⟨hi,hj⟩|⟨hi,hj⟩⟩ := h.exit.two h.toMainCase pack sm len
  · rcases cond with low | ⟨hb,no⟩
    · obtain ⟨_,pair⟩ := h.close_pair pack max h.gate h.right h.left h.ne.symm h.exit
        (.inr ⟨pq,low⟩) hi hj perm
      exact pair.impossible
    exact no (h.even_of_sum hb ⟨_,h.read_real (List.mem_map_of_mem hi),_,
      h.read_real (List.mem_map_of_mem hj),h.exit.xor_reads h.toMainCase hi hj perm⟩)
  obtain ⟨I,J,hs⟩ := h.fit.run.support h.exit.aux
  have cycle := h.exit.cycle_edges h.toMainCase pack sm hi hj perm hs
  have bound := cycle.private_partner_bound h.exit h.gate h.right h.left h.ne.symm pq
  obtain ⟨u,hu,w,hw,pw⟩ := cycle.pair_exit max h.gate h.right h.left h.ne.symm pq
    bound (fun he => by have := h.exit.degree;omega) (.inr cond)
  obtain ⟨_,pair⟩ := h.close_pair pack max h.gate h.left h.right h.ne pq
    (.inr ⟨h.exit,sm⟩) (places.mem.mp hu).2 (places.mem.mp hw).2 pw
  exact pair.impossible

theorem wide (pack : Packed n) (max : MaxInputs σ n) (pq : PrivateEnd n q s₁)
    (lq : 4 ≤ s₁.length) (le : 4 ≤ r.length) : Resolved σ n a q g := by
  have after := h.front h.gate
  obtain ⟨I,J,hs⟩ := h.fit.run.support pq.aux
  obtain ⟨k,st,fee⟩ := after.omit_end hs (pq.supported hs) h.left h.right h.ne.symm h.exit
  have := pq.weight h.toMainCase
  unfold rowWeight at *
  exact (after.exact pack pq.aux h.left (h.wide_end max pq lq) st fee
    (by omega) (by omega) (fun _ => h.gate)).2

theorem large_end (pack : Packed n) (hq : ¬SmallSaving n q) :
    Resolved σ n a q g ∧ r.length = 3 := by
  obtain ⟨I,J,hs,s,hr,hw⟩ := large_saving hq
  obtain ⟨_,_,_,_,side⟩ := h.full_block pack (hs.pivot h.fit.run hr) hw h.gate.gate
    h.gate.conj h.left (h.no_sum pack hs hr hw)
  have := side.private_bound hs hr h.right h.ne.symm h.exit
  have := h.basic.normal.wide _ h.exit.row
  unfold rowWeight at *
  exact ⟨side.limited (fun _ => h.gate) hs hr hw h.right h.ne.symm (.inl (.inl ⟨_,h.exit⟩)),by omega⟩

theorem private_pair (pack : Packed n) (max : MaxInputs σ n) (pq : PrivateEnd n q s₁) :
    (Resolved σ n a q g ∧ EvenPort σ n e) ∨ (Resolved σ n a e g ∧ EvenPort σ n q) := by
  have rev := h.reverse pq
  by_cases sq : SmallSaving n q
  · by_cases se : SmallSaving n e
    · have lq : 4 ≤ s₁.length := by
        have := h.basic.normal.wide _ pq.row
        exact Nat.le_of_not_gt fun le => rev.small_end pack max h.exit sq (by omega) (.inl se)
      have le : 4 ≤ r.length := by
        have := h.basic.normal.wide _ h.exit.row
        exact Nat.le_of_not_gt fun le => h.small_end pack max pq se (by omega) (.inl sq)
      exact .inl ⟨h.wide pack max pq lq le,(rev.wide pack max h.exit le lq).even.2⟩
    obtain ⟨rs,len⟩ := rev.large_end pack se
    exact .inr ⟨rs,Classical.byContradiction fun no =>
      rev.small_end pack max h.exit sq len (.inr ⟨rs.even.1,no⟩)⟩
  obtain ⟨rs,len⟩ := h.large_end pack sq
  refine .inl ⟨rs,?_⟩
  by_cases se : SmallSaving n e
  · exact Classical.byContradiction fun no =>
      h.small_end pack max pq se len (.inr ⟨rs.even.1,no⟩)
  exact (rev.large_end pack se).1.even.2

theorem private_branch (pack : Packed n) (max : MaxInputs σ n) (hq : q ∈ n.Y)
    (hd : 3 ≤ n.d q) : Resolved σ n a q g ∧ EvenPort σ n e := by
  have rs := h.branch pack hq hd h.gate.gate h.gate.conj h.left (fun _ => h.gate)
  obtain ⟨I,J,s,_,_,_,_,ns,cycle,side⟩ :=
    h.private_cycle pack hq hd h.gate h.left h.right h.ne.symm (.inr ⟨_,h.exit⟩)
  have := side.private_bound ns.rows ns.row h.right h.ne.symm h.exit
  have := ns.equal _ ns.row
  have := h.basic.normal.wide _ h.exit.row
  unfold rowWeight at *
  exact ⟨rs,Classical.byContradiction fun no => cycle.no_odd_exit max h.gate h.left h.right
    h.ne h.exit (by omega) ns rs.even.2 rs.even.1 no⟩

end PrivateGate

/-! ## The first conjunction in a counterexample with maximal primary input count -/

structure Peak (σ : State145) (n : Net) (a : Nat → Nat) : Prop extends MainCase σ n a where
  pack : Packed n
  max : MaxInputs σ n

theorem MainCase.peak (h : MainCase σ n a) : ∃ m d, Peak σ m d := by
  obtain ⟨_,_,hm,pk,mx⟩ := h.maximal
  exact ⟨_,_,hm,pk,mx⟩

namespace Peak
variable (h : Peak σ n a)
include h

theorem first : ∃ g, FirstAnd n g := by
  obtain ⟨g,G,hg⟩ := List.exists_cons_of_ne_nil (h.fit.program_ne_nil h.inst (by have := h.big;omega))
  have hc := h.fit.run.chain
  rw [hg] at hc
  have mem : g ∈ n.G := hg.symm ▸ List.mem_cons_self
  exact ⟨_,mem,h.pack g mem hc.1 hc.2.1,hc.1,hc.2.1⟩

theorem aux_pair (fg : FirstAnd n g) (gq : g.reads q) (ge : g.reads e) (ne : q ≠ e)
    (hq : q ∈ n.Y) : e ∈ n.Y ∧
    ((Resolved σ n a q g ∧ EvenPort σ n e) ∨ (Resolved σ n a e g ∧ EvenPort σ n q)) := by
  have he : e ∈ n.Y := by
    apply (List.mem_append.mp (fg.mem ge)).resolve_left
    intro hx
    by_cases hd : 3 ≤ n.d q
    · have hb := (h.branch h.pack hq hd fg.gate fg.conj gq (fun _ => fg)).even.1
      exact h.first_primary h.pack hb fg ge hx
    obtain ⟨r,pq⟩ := h.private_end hq (fg.port gq) (by omega)
    exact (show PrivateGate σ n a e g q r from ⟨h.toMainCase,fg,ge,gq,ne.symm,pq⟩).not_primary
      h.pack h.max hx
  refine ⟨he,?_⟩
  by_cases dq : 3 ≤ n.d q
  · by_cases de : 3 ≤ n.d e
    · exact .inl ⟨h.branch h.pack hq dq fg.gate fg.conj gq (fun _ => fg),
        (h.branch h.pack he de fg.gate fg.conj ge (fun _ => fg)).even.2⟩
    obtain ⟨r,pe⟩ := h.private_end he (fg.port ge) (by omega)
    exact .inl ((show PrivateGate σ n a q g e r from ⟨h.toMainCase,fg,gq,ge,ne,pe⟩).private_branch
      h.pack h.max hq dq)
  obtain ⟨r,pq⟩ := h.private_end hq (fg.port gq) (by omega)
  have rev : PrivateGate σ n a e g q r := ⟨h.toMainCase,fg,ge,gq,ne.symm,pq⟩
  by_cases de : 3 ≤ n.d e
  · exact .inr (rev.private_branch h.pack h.max he de)
  obtain ⟨s,pe⟩ := h.private_end he (fg.port ge) (by omega)
  exact (rev.private_pair h.pack h.max pe).symm

theorem first_input (nb : ¬Balanced σ) (fg : FirstAnd n g) (gq : g.reads q) : q ∈ n.X := by
  apply (List.mem_append.mp (fg.mem gq)).resolve_right
  intro hy
  obtain ⟨e,ge,ne⟩ := h.partner_input fg.gate gq
  rcases (h.aux_pair fg gq ge ne.symm hy).2 with ⟨rs,_⟩|⟨rs,_⟩ <;> exact nb rs.even.1

theorem first_aux (hb : Balanced σ) (fg : FirstAnd n g) (gq : g.reads q) : q ∈ n.Y :=
  (List.mem_append.mp (fg.mem gq)).resolve_left (h.first_primary h.pack hb fg gq)

theorem first_even (hb : Balanced σ) (fg : FirstAnd n g) (gq : g.reads q) : EvenPort σ n q := by
  obtain ⟨e,ge,ne⟩ := h.partner_input fg.gate gq
  rcases (h.aux_pair fg gq ge ne.symm (h.first_aux hb fg gq)).2 with ⟨rs,_⟩|⟨_,even⟩
  · exact rs.even.2
  exact even

theorem first_resolved (hb : Balanced σ) (fg : FirstAnd n g) :
    ∃ q, g.reads q ∧ Resolved σ n a q g := by
  have ne := h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ fg.gate
  rcases (h.aux_pair fg (.inl rfl) (.inr rfl) ne (h.first_aux hb fg (.inl rfl))).2 with
    ⟨rs,_⟩ | ⟨rs,_⟩
  · exact ⟨_,.inl rfl,rs⟩
  exact ⟨_,.inr rfl,rs⟩

end Peak

#print axioms Peak.first_input
#print axioms Peak.first_resolved

end KnuthNet
