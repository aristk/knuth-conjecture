import KnuthConjecture.Network.ExtendProgram
import KnuthConjecture.Network.DropPartner

set_option autoImplicit false

/-! # Moving a necessary factor to the output

Suppose accepting points all have the same value of an internal
gate. On that side we may remove every reading of the gate. Retain
its computation, then check it with one new AND at the output.
-/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o p : Nat} {n : Net} {A : Sig → Prop}
  {D E : Domain} {v : Values} {s : Sig} {b : Bool}

theorem Chain.intercept (h : Chain U G o) (hs : Sound D v G) (hl : Live G o)
    (hp : p ∈ ids G) (he : ∀ x, E x → D x) (hf : Fixed E (wire v p))
    (ho : ¬Fixed E (wire v o)) :
    ∃ H r w, Chain U H r ∧ Sound D w H ∧ p ∈ ids H ∧
      (∀ i ∈ p :: U, wire w i = wire v i) ∧ Same E (wire v o) (wire w r) ∧
      H.length + (refs G o).count p ≤ G.length := by
  induction G generalizing U with
  | nil => contradiction
  | cons g G ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · have ht := h.2.2.2
      obtain ⟨f,r,tr⟩ := ht.trace (hs.tail.restrict he) ho (Routes.fix hf _)
        (fun _ hm => (mem_ports.mp (List.mem_filter.mp hm).1).2) (fun _ hm => ht.sep hm)
      have hh := ht.fee (hl.tail h) tr.action (by rw [tr.output]; simp)
      rw [tr.input] at hh
      have count := filter_ne_len (ports (g.dst :: U) G o) g.dst
      rw [count_ports List.mem_cons_self] at count
      obtain ⟨w,hw,eq,old⟩ := tr.chain.total tr.sound D
      refine ⟨g :: rewrite f G,r,w,⟨h.1,h.2.1,h.2.2.1,tr.chain⟩,?_,List.mem_cons_self,
        eq,tr.result.trans (Same.of_eq (fun x hx => (congrFun (old x hx) r).symm)),?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · unfold Box.ok
          rw [eq _ (List.mem_cons_of_mem _ h.1),eq _ (List.mem_cons_of_mem _ h.2.1),
            eq _ List.mem_cons_self]
          exact hs.head
        exact hw _ ha
      simp only [refs,List.count_cons,beq_eq_false_iff_ne.mpr h.fresh.1.symm,
        beq_eq_false_iff_ne.mpr h.fresh.2.symm,Bool.false_eq_true,ite_false,Nat.add_zero,
        List.length_cons]
      omega
    obtain ⟨H,r,w,hc,hw,hp',eq,hr,hn⟩ := ih h.2.2.2 hs.tail (hl.tail h) hp
    have old (i) (hi : i ∈ g.dst :: U) := eq i (List.mem_cons_of_mem _ hi)
    have ne (i) (hi : i ∈ U) : i ≠ p := fun e => h.sep hi
      (e.symm ▸ (List.mem_cons_of_mem g.dst hp : p ∈ ids (g :: G)))
    refine ⟨g :: H,r,w,⟨h.1,h.2.1,h.2.2.1,hc⟩,?_,List.mem_cons_of_mem _ hp',?_,hr,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · unfold Box.ok
        rw [old _ (List.mem_cons_of_mem _ h.1),old _ (List.mem_cons_of_mem _ h.2.1),
          old _ List.mem_cons_self]
        exact hs.head
      exact hw _ ha
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact eq _ List.mem_cons_self
      exact old _ (List.mem_cons_of_mem _ hi)
    simp [refs,ne _ h.1,ne _ h.2.1]
    omega

/-- A necessary internal factor with a nonconstant continuation has
    at most one reader in an optimal network. -/
theorem Opt.factor_once (h : Opt D s A n) (hp : p ∈ ids n.G)
    (hs : ∀ x, D x → s x = true → n.v x p = b)
    (hv : ¬Fixed (fun x => D x ∧ n.v x p = b) s) :
    (refs n.G n.o).count p ≤ 1 := by
  let E x := D x ∧ n.v x p = b
  have he (x) (hx : E x) := hx.1
  obtain ⟨H,r,w,hc,hw,hp',eq,hr,hn⟩ := h.run.chain.intercept h.run.sound h.live hp he
    ⟨b,fun _ hx => hx.2⟩ (fun e => hv ((h.run.result.restrict he).fixed e))
  have hg : Op D true (wire w p) (wire w r) s := by
    obtain ⟨c,hh⟩ := ((h.run.result.restrict he).trans hr).phase
    simp only [Op,ite_true]
    refine ⟨!b,c,Same.of_eq ?_⟩
    intro x hx
    rw [eq p List.mem_cons_self]
    change s x = (xor (!b) (n.v x p) && _)
    by_cases hm : n.v x p = b
    · rw [hm,Bool.not_xor_self,Bool.true_and]
      exact hh x ⟨hx,hm⟩
    rw [Bool.eq_not_of_ne hm,Bool.xor_self,Bool.false_and]
    exact Bool.eq_false_iff.mpr (fun e => hm (hs x hx e))
  obtain ⟨J,o,v,hc',hv',hout,old,hj⟩ := hc.attach hw (List.mem_append_right _ hp') hg
  have keep (i) (hi : i ∈ n.U) := (old i hi).trans (eq i (List.mem_cons_of_mem _ hi))
  let m := {n with G := J, o := o, v := v}
  have run : Runs D s m := ⟨h.run.lin.program_ports _ _,h.run.holds.congr
    (fun i hi => by rw [keep _ (h.run.lin.rows _ hi)]; exact Same.refl _ _),h.run.wide,
    hc',hv',hout⟩
  have src : Sources D A m := by
    constructor
    intro i hi
    change ∃ t, A t ∧ Same D (wire v i) t
    rw [keep _ (List.mem_append_left _ hi)]
    exact h.src.input _ hi
  have := h.low m run src
  simp only [m,Net.price,Net.gates] at this
  omega

#print axioms Opt.factor_once

end KnuthNet
