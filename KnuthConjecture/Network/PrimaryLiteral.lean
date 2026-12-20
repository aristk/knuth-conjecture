import KnuthConjecture.Network.NoPair
import KnuthConjecture.Network.Simple

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net} {q i : Nat}

theorem Opt.aux_varies (h : Opt D s A n) (ho : ¬Fixed D s) (hb : Basic n)
    (hq : q ∈ n.Y) : ¬Fixed D (n.port q) := by
  intro hf
  obtain ⟨I, J, hp, hi⟩ := h.run.lin.square.inverse_rows hq
  obtain ⟨a, ha, _⟩ := List.mem_flatten.mp (hi.mem hq)
  obtain ⟨m, _, hm, hc⟩ := h.run.pivot hb ho hq hf hp hi ha
  have he := h.low m hm.run (h.src.inherit hm.val hm.inputs)
  have hw := h.run.wide a (hp.mem_iff.mpr (List.mem_append_left _ ha))
  unfold directPrice at hc
  omega

/-- Replace one of the equations isolating q by the equation q = i up
    to phase. Every other auxiliary in the deleted row has at least two
    row occurrences, so it remains solvent. -/
theorem Opt.aux_not_input (h : Opt D s A n) (ho : ¬Fixed D s) (hb : Basic n)
    (hq : q ∈ n.Y) (hi : i ∈ n.X) : ¬Same D (n.port q) (n.port i) := by
  intro he
  have hl := h.run.lin
  obtain ⟨I, J, hp, hu⟩ := hl.square.inverse_rows hq
  obtain ⟨a, ha, _⟩ := List.mem_flatten.mp (hu.mem hq)
  have haR := hp.mem_iff.mpr (List.mem_append_left J ha)
  let S := n.R.erase a
  let R := [q,i] :: S
  have perm : n.R.Perm (a :: S) := List.perm_cons_erase haR
  have sq := hl.square.pivot_erase hq hp hu ha
  have lin : Lin n.X n.Y R n.P := by
    refine ⟨hl.names, ?_, hl.ports, hl.square.cols, perm.length_eq.symm.trans hl.square.size, ?_⟩
    · intro j hj
      simp only [R, List.flatten_cons, List.cons_append, List.nil_append, List.mem_cons] at hj
      rcases hj with rfl | rfl | hj
      · exact List.mem_append_right _ hq
      · exact List.mem_append_left _ hi
      · exact hl.rows j (perm.flatten.mem_iff.mpr (by rw [List.flatten_cons]; exact List.mem_append_right _ hj))
    intro z hz hzR
    have hzq : z q = false := by
      have hh : xor (z q) (xor (z i) false) = false := hzR _ List.mem_cons_self
      simpa [hz i (hl.avoid hi)] using hh
    apply sq.det z _ (fun r hr => hzR r (List.mem_cons_of_mem _ hr))
    intro j hj
    by_cases hjq : j = q
    · exact hjq.symm ▸ hzq
    exact hz j (fun hj' => hj ((List.mem_erase_of_ne hjq).mpr hj'))
  have holds : Holds D n.v R := by
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hs
    · change Fixed D (fun x => xor (n.v x q) (xor (n.v x i) false))
      simp only [Bool.xor_false]
      exact he
    exact h.run.holds b (List.mem_of_mem_erase hs)
  have solv : Solvent n.Y R n.P := by
    intro j hj
    have hh := h.paid j hj
    have hbr := hb.normal.branch j hj
    rw [List.count_append, perm.flatten.count_eq, List.flatten_cons, List.count_append] at hh
    simp only [R, List.flatten_cons, List.count_append]
    by_cases hja : j ∈ a
    · have h1 := count_once (hb.normal.distinct _ haR) hja
      by_cases hjq : q = j
      · subst j
        simp only [List.count_cons_self]
        omega
      have h2 := hu.two hj (List.mem_flatten.mpr ⟨a, ha, hja⟩) hjq
      have h3 := hbr (by rw [hp.flatten.count_eq, List.flatten_append, List.count_append]; omega)
      rw [List.count_append, perm.flatten.count_eq, List.flatten_cons, List.count_append] at h3
      omega
    rw [List.count_eq_zero.mpr hja] at hh
    omega
  have hmin := h.linear_le ho lin holds (fun _ => h.run.chain.sep)
  have h1 := hl.formula h.paid
  have h2 := lin.formula solv
  have hw := h.run.wide a haR
  rw [perm.length_eq, perm.flatten.length_eq, List.flatten_cons, List.length_append, List.length_cons] at h1
  rw [show R.flatten = [q,i] ++ S.flatten from rfl, List.length_append,
    show R.length = S.length + 1 from rfl, show [q,i].length = 2 from rfl] at h2
  unfold Net.linearCost at hmin
  omega

#print axioms Opt.aux_varies
#print axioms Opt.aux_not_input

end KnuthNet
