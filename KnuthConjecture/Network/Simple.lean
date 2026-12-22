import KnuthConjecture.Network.Best

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net}

theorem Opt.no_move (h : Opt D s A n) (ho : ¬Fixed D s) {T Z Q : List Nat} {S : Rows}
    (hm : Move D n.v n.X n.Y n.R n.P T Z S Q) : n.linearCost ≤ cost T Z S Q := by
  obtain ⟨W, J, L, hm', hn, _, hc⟩ := hm.finalize
  have hd : ∀ i ∈ T ++ W, i ∉ ids n.G := by
    intro i hi
    apply h.run.chain.sep
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ (hm'.inputs i hi)
    exact List.mem_append_right _ (hm'.names i hi)
  obtain ⟨f, r, _, hr, he⟩ :=
    h.run.rebuild h.live h.paid ho hm'.lin hm'.holds hn hm'.route hd
  have hl := h.low (n.rebuilt T W J f r) hr (h.src.inherit rfl hm'.inputs)
  omega

#print axioms Opt.no_move

theorem Opt.nonconstant (h : Opt D s A n) (ho : ¬Fixed D s) :
    ∀ i ∈ n.X, ¬Fixed D (n.port i) := by
  intro i hi hf
  obtain ⟨S, Q, hm, he⟩ := h.run.lin.fix h.run.holds hi hf
  have hl := h.no_move ho hm
  unfold Net.linearCost at hl
  omega

#print axioms Opt.nonconstant

theorem Opt.distinct (h : Opt D s A n) (ho : ¬Fixed D s) :
    ∀ i ∈ n.X, ∀ j ∈ n.X, Same D (n.port i) (n.port j) → i = j := by
  intro i hi j hj he
  apply Classical.byContradiction
  intro hne
  obtain ⟨S, Q, hm, hc⟩ := h.run.lin.join h.run.holds hi hj hne he
  have hl := h.no_move ho hm
  unfold Net.linearCost at hl
  omega

#print axioms Opt.distinct

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {G : Program} {U : List Nat} {o : Nat} {v : Values}

/-- Replace the first gate by a constant or an available signal and propagate
that replacement through every later use, including the answer. -/
theorem Chain.bypass {g : Box} (h : Chain U (g :: G) o) (hs : Sound D v (g :: G))
    (ho : ¬Fixed D (wire v o))
    (hr : Fixed D (wire v g.dst) ∨ ∃ i ∈ U, Same D (wire v g.dst) (wire v i)) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length ≤ G.length := by
  obtain ⟨k, hk, ha⟩ : ∃ k : Option Nat, Same D (wire v g.dst) (signal v k) ∧
      ∀ i, k = some i → i ∈ U := by
    rcases hr with hc | ⟨i, hi, he⟩
    · exact ⟨none, hc.same (Fixed.const D false), fun _ e => nomatch e⟩
    · exact ⟨some i, he, fun _ e => (Option.some.inj e) ▸ hi⟩
  let f : Wiring := fun i => if i = g.dst then k else some i
  let L := ports (g.dst :: U) G o
  have hroutes : Routes D v v L (L.filterMap f) := by
    refine ⟨f, rfl, ?_⟩
    intro i _
    by_cases he : i = g.dst
    · subst i
      rw [show f g.dst = k from ite_eq_left rfl]
      exact hk
    · rw [show f i = some i from ite_eq_right he]
      exact Same.refl D _
  have hkeep : ∀ i ∈ L.filterMap f, i ∈ U := by
    intro i hi
    obtain ⟨j, hj, he⟩ := List.mem_filterMap.mp hi
    unfold f at he
    split at he
    · exact ha i he
    · rename_i hne
      have hju := (List.mem_cons.mp (mem_ports.mp hj).2).resolve_left hne
      exact (Option.some.inj he) ▸ hju
  obtain ⟨t, r, ht⟩ := h.2.2.2.trace hs.tail ho hroutes hkeep
    (fun _ hi => h.2.2.2.sep (List.mem_cons_of_mem _ hi))
  exact ⟨rewrite t G, r, ht.chain, ht.sound, ht.result, List.length_filterMap_le _ _⟩

#print axioms Chain.bypass

/-- Bypass a constant gate or a gate with equal operands in its suffix,
    then restore the preceding gates in order. -/
theorem Chain.shorten_at {g : Box} (h : Chain U G o) (hs : Sound D v G)
    (ho : ¬Fixed D (wire v o)) (hg : g ∈ G)
    (he : Fixed D (wire v g.dst) ∨ Same D (wire v g.a) (wire v g.b)) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length < G.length := by
  induction G generalizing U with
  | nil => cases hg
  | cons b G ih =>
    rcases List.mem_cons.mp hg with e | hg
    · subst b
      have hr : Fixed D (wire v g.dst) ∨ ∃ i ∈ U, Same D (wire v g.dst) (wire v i) := by
        rcases he with hf | he
        · exact Or.inl hf
        rcases Op.equal hs.head he with hc | hcopy
        · exact Or.inl hc
        · exact Or.inr ⟨g.a, h.1, hcopy⟩
      obtain ⟨H, r, hc, hd, hr, hl⟩ := h.bypass hs ho hr
      exact ⟨H, r, hc, hd, hr, Nat.lt_succ_of_le hl⟩
    obtain ⟨H, r, hc, hd, hr, hl⟩ := ih h.2.2.2 hs.tail hg
    refine ⟨b :: H, r, ⟨h.1, h.2.1, h.2.2.1, hc⟩, ?_, hr, Nat.succ_lt_succ hl⟩
    intro a ha
    rcases List.mem_cons.mp ha with e | ha
    · subst a
      exact hs.head
    · exact hd a ha

theorem Chain.no_duplicate {g : Box} (h : Chain U G o) (hs : Sound D v G)
    (ho : ¬Fixed D (wire v o)) (hg : g ∈ G) (he : Same D (wire v g.a) (wire v g.b)) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length < G.length :=
  h.shorten_at hs ho hg (.inr he)

#print axioms Chain.no_duplicate

end KnuthNet

namespace KnuthNet

variable {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net}

theorem Opt.essential (h : Opt D s A n) (ho : ¬Fixed D s) {g : Box} (hg : g ∈ n.G) :
    ¬(Fixed D (n.port g.dst) ∨ Same D (n.port g.a) (n.port g.b)) := by
  intro he
  obtain ⟨H, r, hc, hs, hr, hl⟩ :=
    h.run.chain.shorten_at h.run.sound (fun ha => ho (h.run.result.fixed ha)) hg he
  apply h.no_drop
  refine ⟨{n with G := H, o := r}, ⟨h.run.lin.program_ports H r, h.run.holds,
    h.run.wide, hc, hs, h.run.result.trans hr⟩, rfl, rfl, ?_⟩
  exact Nat.add_lt_add_left hl _

theorem Opt.operands (h : Opt D s A n) (ho : ¬Fixed D s) :
    ∀ g ∈ n.G, ¬Same D (n.port g.a) (n.port g.b) :=
  fun _ hg he => h.essential ho hg (.inr he)

#print axioms Opt.operands

theorem Opt.different (h : Opt D s A n) (ho : ¬Fixed D s) :
    ∀ g ∈ n.G, g.a ≠ g.b :=
  fun g hg he => h.operands ho g hg (by rw [he]; exact Same.refl _ _)

#print axioms Opt.different

end KnuthNet
