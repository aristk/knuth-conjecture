import KnuthConjecture.Network.Encode

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix
open ValidateWeightedGENormalization (referencesInput)

/-- Every gate can read its inputs and earlier gates, and each new name is fresh. -/
theorem encode_chain_aux {U : List Nat} {m k : Nat} {c : Circuit} (h : Available U m k)
    (hw : WFFrom k c) (hx : ∀ i, referencesInput c i = true → i ∈ U) :
    Chain U (encode m k c) (m + (k + c.length)) := by
  induction c generalizing U k with
  | nil =>
    change m + k ∈ U
    cases k with
    | zero => exact h.1
    | succ k =>
      rw [show m + k.succ = m + 1 + k by omega]
      exact h.2.1 k (Nat.lt_succ_self k)
  | cons g c ih =>
    have enc : encode m k (g :: c) =
        ⟨m + 1 + k, label m g.lhs, label m g.rhs, conjOf g.fn⟩ :: encode m (k + 1) c := by
      simp only [encode, List.mapIdx_cons, Nat.add_zero, Nat.add_succ, Nat.succ_add]
    have read (w : Wire) (hm : g.lhs = w ∨ g.rhs = w) (ho : wireRefOk k w) :
        label m w ∈ U := by
      cases w with
      | const _ => exact h.1
      | gate j => exact h.2.1 j ho
      | inp i =>
        exact hx i ((referencesInput_iff145 _ _).mpr ⟨g, List.mem_cons_self, hm⟩)
    have fresh : m + 1 + k ∉ U := by
      intro hm
      have := h.2.2 _ hm
      omega
    have next : Available ((m + 1 + k) :: U) m (k + 1) := by
      refine ⟨List.mem_cons_of_mem _ h.1, ?_, ?_⟩
      · intro j hj
        by_cases e : j = k
        · rw [e]; exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (h.2.1 j (by omega))
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        have := h.2.2 i hi
        omega
    rw [enc, List.length_cons, show k + (c.length + 1) = k + 1 + c.length by omega]
    refine ⟨read _ (Or.inl rfl) hw.1, read _ (Or.inr rfl) hw.2.1, fresh,
      ih next hw.2.2 ?_⟩
    intro i hi
    obtain ⟨b, hb, hr⟩ := (referencesInput_iff145 _ _).mp hi
    exact List.mem_cons_of_mem _ (hx i ((referencesInput_iff145 _ _).mpr
      ⟨b, List.mem_cons_of_mem _ hb, hr⟩))

#print axioms encode_chain_aux

theorem encode_chain {X : List Nat} {m : Nat} {c : Circuit} (h : ∀ i ∈ X, i < m)
    (hw : WF c) (hx : ∀ i, referencesInput c i = true → i ∈ X) :
    Chain (m :: X) (encode m 0 c) (m + c.length) := by
  have ha : Available (m :: X) m 0 := by
    refine ⟨List.mem_cons_self, fun j hj => False.elim (Nat.not_lt_zero j hj), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.le_refl _
    exact Nat.le_of_lt (h i hi)
  simpa only [Nat.zero_add] using
    encode_chain_aux ha hw (fun i hi => List.mem_cons_of_mem _ (hx i hi))

#print axioms encode_chain

end KnuthNet

namespace KnuthNet

open KnuthMatrix
open ValidateWeightedGENormalization (referencesInput)

private theorem same_label {m : Nat} (c : Circuit) (D : Domain) (w : Wire)
    (hw : ∀ i, w = Wire.inp i → i < m) :
    Same D (wire (values m c) (label m w)) (fun x => getWire x (runCircuitAux x [] c) w) := by
  cases w with
  | inp i =>
    rw [label, values_lt (hw i rfl)]
    exact Same.refl D (coord i)
  | gate j => exact Same.of_eq (fun x _ => values_gate m j c x)
  | const b =>
    apply Same.of_phase (b := b)
    intro x _
    change values m c x m = xor b b
    rw [values_const, Bool.xor_self]

#print axioms same_label

theorem encode_sound {m : Nat} {c : Circuit} (hw : WF c)
    (hx : ∀ i, referencesInput c i = true → i < m) (D : Domain) :
    Sound D (values m c) (encode m 0 c) := by
  intro b hb
  unfold encode at hb
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hb
  let g := c.get ⟨j, hj⟩
  have hg : g ∈ c := List.get_mem _ _
  have hl := same_label (m := m) c D g.lhs (fun i hi =>
    hx i ((referencesInput_iff145 c i).mpr ⟨g, hg, Or.inl hi⟩))
  have hr := same_label (m := m) c D g.rhs (fun i hi =>
    hx i ((referencesInput_iff145 c i).mpr ⟨g, hg, Or.inr hi⟩))
  change Op D (conjOf g.fn) (wire (values m c) (label m g.lhs))
    (wire (values m c) (label m g.rhs)) (wire (values m c) (m + 1 + (0 + j)))
  rw [Nat.zero_add]
  refine (encoded_op D g.fn _ _).congr hl hr (Same.of_eq ?_)
  intro x _
  exact (values_gate m j c x).trans (runCircuitAux_getD_self x c hw j hj)

#print axioms encode_sound

theorem values_output (m : Nat) (c : Circuit) :
    wire (values m c) (m + c.length) = circuitOutput c := by
  funext x
  by_cases he : c = []
  · subst c
    exact values_const m [] x
  have hp : 0 < c.length := List.length_pos_iff.mpr he
  rw [circuitOutput_eq_getD_last c he, show m + c.length = m + 1 + (c.length - 1) by omega]
  exact values_gate m _ c x

#print axioms values_output

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {m o : Nat} {G : Program} {D : Domain} {v : Values}

private theorem Chain.trace_const (h : Chain (m :: U) G o) (hs : Sound D v G)
    (hm : Fixed D (wire v m)) (ho : ¬Fixed D (wire v o)) :
    ∃ f r, Trace D v (m :: U) G o U ((ports (m :: U) G o).filter (fun i => i != m)) f r := by
  apply h.trace hs ho (Routes.fix hm _)
  · intro i hi
    obtain ⟨hp, he⟩ := List.mem_filter.mp hi
    exact (List.mem_cons.mp (mem_ports.mp hp).2).resolve_left (by simpa using he)
  · exact fun _ hi => h.sep (List.mem_cons_of_mem _ hi)

#print axioms Chain.trace_const

theorem Chain.drop_const (h : Chain (m :: U) G o) (hs : Sound D v G)
    (hm : Fixed D (wire v m)) (ho : ¬Fixed D (wire v o)) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length ≤ G.length := by
  obtain ⟨f, r, ht⟩ := h.trace_const hs hm ho
  exact ⟨rewrite f G, r, ht.chain, ht.sound, ht.result, List.length_filterMap_le _ _⟩

#print axioms Chain.drop_const

private theorem full_filterMap {α β : Type} (f : α → Option β) (L : List α) :
    (L.filterMap f).length = L.length ↔ ∀ i ∈ L, f i ≠ none := by
  induction L with
  | nil => simp
  | cons i L ih =>
    cases he : f i with
    | none =>
      have hne : (L.filterMap f).length ≠ L.length + 1 :=
        Nat.ne_of_lt (Nat.lt_succ_of_le (List.length_filterMap_le _ _))
      simp [he, hne]
    | some a => simp [he, ih]

#print axioms full_filterMap

/-- If every gate survives and the answer has an image, so does each reference. -/
private theorem refs_survive {f : Wiring} (hg : ∀ g ∈ G, g.image f ≠ none) (ho : f o ≠ none) :
    ∀ i ∈ refs G o, f i ≠ none := by
  induction G with
  | nil => simpa [refs] using ho
  | cons g G ih =>
    have hhead := hg g List.mem_cons_self
    intro i hi
    rcases List.mem_cons.mp hi with he | hi
    · subst i
      exact fun ha => hhead (by simp [Box.image, ha])
    rcases List.mem_cons.mp hi with he | hi
    · subst i
      intro hb
      apply hhead
      unfold Box.image
      rw [hb]
      cases f g.a <;> rfl
    · exact ih (fun b hh => hg b (List.mem_cons_of_mem _ hh)) i hi

#print axioms refs_survive

/-- Removing a used constant port strictly shortens the program. Otherwise
every reference would survive, contradicting the shorter list of ports. -/
theorem Chain.no_const_eq (h : Chain (m :: U) G o) (hs : Sound D v G)
    (hm : Fixed D (wire v m)) (ho : ¬Fixed D (wire v o)) (hr : m ∈ refs G o) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length < G.length := by
  obtain ⟨f, r, ht⟩ := h.trace_const hs hm ho
  refine ⟨rewrite f G, r, ht.chain, ht.sound, ht.result,
    Nat.lt_of_le_of_ne (List.length_filterMap_le _ _) ?_⟩
  intro he
  have hg := (full_filterMap (fun g : Box => g.image f) G).mp he
  have hn := refs_survive (o := o) (f := f) hg (by rw [ht.output]; simp)
  have hp := (full_filterMap f (ports (m :: U) G o)).mpr
    (fun i hi => hn i (mem_ports.mp hi).1)
  rw [ht.input] at hp
  have hbad := List.length_filter_eq_length_iff.mp hp m (mem_ports.mpr ⟨hr, List.mem_cons_self⟩)
  simp at hbad

#print axioms Chain.no_const_eq

end KnuthNet
