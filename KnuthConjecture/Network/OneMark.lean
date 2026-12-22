import KnuthConjecture.Network.Prune
import KnuthConjecture.Network.NoPair

set_option autoImplicit false

/-! # A gate blocked by a single primary occurrence -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o r i j q : Nat} {g : Box} {f : Wiring}

theorem Chain.mark_fee (h : Chain U G o) (hl : Live G o) (ha : Action f G)
    (ho : f o = some r) (hq : q ∈ U) (hf : f q = none) :
    (rewrite f G).length + (refs G o).count q + bonus f G o ≤ G.length := by
  have he := ha.balance o
  have hn : (f o).isNone ≠ true := by simp [ho]
  rw [h.mark_total hl f,ite_eq_right hn] at he
  have hm : (refs G o).count q ≤ (ports U G o).countP (fun i => (f i).isNone) := by
    rw [← count_ports hq,List.countP_eq_length_filter,
      ← List.count_filter (p := fun i => (f i).isNone) (show (f q).isNone = true by simp [hf])]
    exact List.count_le_length
  unfold bonus
  omega

private theorem Chain.no_label (h : Chain U G o) (ha : Action f G) (ho : f o = some r)
    (hj : j ∈ U) (hn : j ∉ refs G o) (hc : ∀ i ∈ U, f i = some j → i = j) :
    j ∉ refs (rewrite f G) r := by
  induction G generalizing U with
  | nil =>
    intro he
    have eq : r = j := (List.mem_singleton.mp he).symm
    exact hn (List.mem_singleton.mpr (hc o h (eq ▸ ho)).symm)
  | cons g G ih =>
    obtain ⟨hl,hn⟩ := not_or.mp (mt List.mem_cons.mpr hn)
    obtain ⟨hr,hn⟩ := not_or.mp (mt List.mem_cons.mpr hn)
    have h1 : f g.a ≠ some j := fun e => hl (hc _ h.1 e).symm
    have h2 : f g.b ≠ some j := fun e => hr (hc _ h.2.1 e).symm
    have h3 : f g.dst ≠ some j := by
      have hh := ha.head
      have hne : g.dst ≠ j := fun e => h.2.2.1 (e.symm ▸ hj)
      cases ex : f g.a <;> cases ey : f g.b <;>
        simp only [Box.step,ex,ey] at hh <;> grind
    have ht := ih h.2.2.2 ha.tail (List.mem_cons_of_mem _ hj) hn (by
      intro i hi he
      rcases List.mem_cons.mp hi with rfl | hi
      · contradiction
      exact hc _ hi he)
    rw [rewrite,List.filterMap_cons]
    cases ex : f g.a <;> cases ey : f g.b <;>
      simp only [Box.image,ex,ey] <;> try exact ht
    intro hm
    rcases List.mem_cons.mp hm with e | hm
    · exact h1 (by rw [ex]; exact congrArg some e.symm)
    rcases List.mem_cons.mp hm with e | hm
    · exact h2 (by rw [ey]; exact congrArg some e.symm)
    exact ht hm

/-- Until the sole use of q the program is unmodified. At the
    blocking gate the other operand is discarded. -/
theorem Chain.lost_operand (h : Chain U G o) (ha : Action f G) (ho : f o = some r)
    (hq : q ∈ U) (hf : f q = none) (hk : ∀ i ∈ U, i ≠ q → f i = some i)
    (hg : g ∈ G) (he : (q = g.a ∧ j = g.b) ∨ (q = g.b ∧ j = g.a))
    (hne : j ≠ q) (hb : f g.dst = none)
    (hd : (refs G o).count q ≤ 1) (hj : (refs G o).count j ≤ 1) :
    j ∉ refs (rewrite f G) r ∧ (j ∈ ids G → j ∈ ids (rewrite f G)) := by
  induction G generalizing U with
  | nil => contradiction
  | cons k G ih =>
    rcases List.mem_cons.mp hg with eq | hg
    · subst k
      have hu : j ∈ U := he.elim (fun e => e.2.symm ▸ h.2.1) (fun e => e.2.symm ▸ h.1)
      have hi : g.image f = none := by
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Box.image,hf,hk _ hu hne]
      have ht : j ∉ refs G o := by
        intro ht
        have := List.count_pos_iff.mpr ht
        rw [refs,List.count_cons,List.count_cons] at hj
        rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [beq_self_eq_true,ite_true] at hj <;> omega
      refine ⟨?_,fun e => (h.sep hu e).elim⟩
      rw [rewrite,List.filterMap_cons,hi]
      apply h.2.2.2.no_label ha.tail ho (List.mem_cons_of_mem _ hu) ht
      intro i hi e
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [hb] at e
      by_cases eq : i = q
      · simp [eq,hf] at e
      exact Option.some.inj ((hk i hi eq).symm.trans e)
    have hq' : q ∈ refs G o := he.elim (fun e => e.1.symm ▸ (box_refs hg o).1)
      (fun e => e.1.symm ▸ (box_refs hg o).2)
    have hj' : j ∈ refs G o := he.elim (fun e => e.2.symm ▸ (box_refs hg o).2)
      (fun e => e.2.symm ▸ (box_refs hg o).1)
    have := List.count_pos_iff.mpr hq'
    have := List.count_pos_iff.mpr hj'
    rw [refs,List.count_cons,List.count_cons] at hd hj
    have h1 : k.a ≠ q := by intro e; simp only [e,beq_self_eq_true,ite_true] at hd; omega
    have h2 : k.b ≠ q := by intro e; simp only [e,beq_self_eq_true,ite_true] at hd; omega
    have h3 : k.a ≠ j := by intro e; simp only [e,beq_self_eq_true,ite_true] at hj; omega
    have h4 : k.b ≠ j := by intro e; simp only [e,beq_self_eq_true,ite_true] at hj; omega
    have a := hk _ h.1 h1
    have b := hk _ h.2.1 h2
    have hki : f k.dst = some k.dst := by simpa [Box.step,a,b] using ha.head
    obtain ⟨ht,hu⟩ := ih h.2.2.2 ha.tail (List.mem_cons_of_mem _ hq)
      (by intro i hi hn; rcases List.mem_cons.mp hi with rfl | hi
          · exact hki
          exact hk _ hi hn) hg (by omega) (by omega)
    rw [rewrite,List.filterMap_cons,show k.image f = some k from by simp [Box.image,a,b]]
    exact ⟨by simpa [refs,Ne.symm h3,Ne.symm h4,rewrite] using ht,
      fun e => List.mem_cons.mpr ((List.mem_cons.mp e).imp_right hu)⟩

#print axioms Chain.lost_operand

end KnuthNet
