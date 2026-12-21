import KnuthConjecture.Network.NegativeSection

set_option autoImplicit false

/-! # A private primary with a private gate as its partner -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o j i : Nat} {v : Values} {D : Domain}
  {x y : Bits} {s : Sig} {g t : Box} {n : Net}

theorem Sole.partner (h : Sole G o j t) (ht : t ∈ G) (hr : t.reads i) (ne : i ≠ j)
    (hc : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ l ∈ U, l ≠ j → v x l = v y l) : v x i = v y i := by
  induction G generalizing U with
  | nil => contradiction
  | cons g G ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hi _ (hr.mem hc.1 hc.2.1) ne
    have nd : ¬g.reads j := fun e => hc.2.2.2.sep List.mem_cons_self (mem_ids.mpr
      ⟨_,ht,congrArg Box.dst (h.only _ List.mem_cons_self e).symm⟩)
    refine ih ⟨h.out,fun _ e => h.only _ (List.mem_cons_of_mem _ e)⟩ ht hc.2.2.2 hs.tail ?_
    intro l hl hn
    rcases List.mem_cons.mp hl with rfl | hl
    · obtain ⟨F,hF⟩ := Box.table hs.head
      exact hF.agree hx hy (by
        rw [hi _ hc.1 (Ne.symm (not_or.mp nd).1),hi _ hc.2.1 (Ne.symm (not_or.mp nd).2)])
    exact hi _ hl hn

/-- Two points differing only at the private primary allow the
    reader's value to be chosen constant across all such pairs. -/
theorem Runs.select_gate (h : Runs D s n) (hj : j ∈ n.X) (hd : n.d j = 1)
    (ht : t ∈ n.G) (hr : t.reads j) (hi : t.reads i) (ne : i ≠ j) :
    ∃ b, ∀ x y, D x → D y → n.v x j ≠ n.v y j →
      (∀ l ∈ n.X, l ≠ j → n.v x l = n.v y l) → n.v x t.dst = b ∨ n.v y t.dst = b := by
  cases hc : t.conj with
  | true =>
    obtain ⟨a,b,hb⟩ := Box.blocked_value (h.sound t ht) hc hr
    refine ⟨b,?_⟩
    intro x y hx hy hx' _
    by_cases e : n.v x j = a
    · exact .inl (hb x ⟨hx,e⟩)
    exact .inr (hb y ⟨hy,(Bool.eq_not_of_ne hx'.symm).trans (Bool.eq_not_of_ne (Ne.symm e)).symm⟩)
  | false =>
    refine ⟨false,?_⟩
    intro x y hx hy hx' he
    obtain ⟨hn,sole⟩ := Net.private_reader hj hd ht hr
    have eq := sole.partner ht hi ne h.chain h.sound hx hy (h.other_wires hj hn hx hy he)
    have op := h.sound t ht
    rw [Box.ok,hc] at op
    have diff : n.v x t.dst ≠ n.v y t.dst := by
      intro bad
      have hh := Same.agree (Same.symm op) hx hy bad
      change xor (n.v x t.a) (n.v x t.b) = xor (n.v y t.a) (n.v y t.b) at hh
      rcases Box.inputs hi hr ne with ⟨e,d⟩ | ⟨e,d⟩ <;> rw [e,d,eq] at hh
      · exact hx' (Bool.xor_right_inj.mp hh)
      exact hx' (Bool.xor_left_inj.mp hh)
    cases e : n.v x t.dst <;> simp_all

theorem Runs.remove_tail (h : Runs D s n) (hl : Live n.G n.o) (ho : ¬Fixed D s)
    (hj : j ∈ n.X) (hd : n.d j = 1) (hg : g ∈ n.G) (hc : (refs n.G n.o).count g.dst ≤ 1)
    (ht : t ∈ n.G) (hr : t.reads j) (hi : t.reads g.dst) (hf : Fixed D (n.port t.dst)) :
    ∃ m, Runs D s m ∧ m.X = n.X.erase j ∧ m.v = n.v ∧ m.R = n.R ∧ m.price + 4 ≤ n.price := by
  obtain ⟨H,r,ch,sh,oh,lh,drop⟩ := h.chain.drop_lone h.sound hl (fun e => ho (h.result.fixed e)) ht hf
  let k := {n with G := H,o := r}
  have run : Runs D s k := ⟨h.lin.program_ports _ _,h.holds,h.wide,ch,sh,h.result.trans oh⟩
  have unused : j ∉ k.L := by
    intro e
    have hn := (Net.private_reader hj hd ht hr).1
    rw [n.degree (List.mem_append_left _ hj)] at hd
    exact (drop _ hr (by omega)).1 (mem_ports.mp ((List.mem_append.mp e).resolve_left hn)).1
  let l := {k with X := k.X.erase j}
  have run' : Runs D s l := run.erase_input hj unused
  obtain ⟨no,mem⟩ := drop g.dst hi hc
  obtain ⟨b,hb,eb⟩ := mem_ids.mp (mem (mem_ids.mpr ⟨_,hg,rfl⟩))
  obtain ⟨J,sub,len,chain⟩ := run'.chain.dead (fun live => no (eb ▸ live b hb))
  refine ⟨{l with G := J},⟨run'.lin.program_ports _ _,run'.holds,run'.wide,chain,
    fun _ e => run'.sound _ (sub.subset e),run'.result⟩,rfl,rfl,rfl,?_⟩
  have := List.length_pos_of_mem hj
  change J.length + 1 = H.length at len
  simp only [Net.price,Net.gates,l,k,List.length_erase_of_mem hj]
  omega

#print axioms Runs.remove_tail
#print axioms Runs.select_gate

end KnuthNet
