import KnuthConjecture.Network.Propagation
import KnuthConjecture.Network.Restore

set_option autoImplicit false

/-!
# Connecting a multi-output computation to the suffix

The routing is specified only at names that have ports. It is
extended to the acyclic computation, preserving the value of the
answer even when several distinct inputs have been identified.
-/

namespace KnuthNet

open KnuthMatrix

structure Trace (D : Domain) (v : Values) (U : List Nat) (G : Program) (o : Nat)
    (V Q : List Nat) (f : Wiring) (r : Nat) : Prop where
  input : (ports U G o).filterMap f = Q
  faithful : Faithful D v f (ports U G o ++ ids G)
  output : f o = some r
  action : Action f G
  chain : Chain V (rewrite f G) r
  sound : Sound D v (rewrite f G)
  result : Same D (wire v o) (wire v r)

def Clear (D : Domain) (v : Values) (P : List Nat) : Prop :=
  ∀ i ∈ P, ¬ Fixed D (wire v i)

variable {U V X Y Z P Q T : List Nat} {R S : Rows} {o r : Nat} {G : Program}
    {D : Domain} {v w : Values} {f : Wiring}

theorem Chain.on_ports (h : Chain U G o) : Chain (ports U G o) G o :=
  h.change (fun _ hi hu => mem_ports.mpr ⟨hi, hu⟩)
    (fun _ hi => h.sep (mem_ports.mp hi).2)

#print axioms Chain.on_ports

theorem filter_agree {a b : Wiring} (h : ∀ i ∈ P, a i = b i) :
    P.filterMap a = P.filterMap b := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

#print axioms filter_agree

theorem Chain.trace (h : Chain U G o) (hs : Sound D v G) (hn : ¬ Fixed D (wire v o))
    (hr : Routes D v v (ports U G o) Q) (hq : ∀ i ∈ Q, i ∈ V)
    (hd : ∀ i ∈ V, i ∉ ids G) : ∃ f r, Trace D v U G o V Q f r := by
  obtain ⟨t, hq', ht⟩ := hr
  obtain ⟨f, he, hf, ha⟩ := h.on_ports.propagate hs ht
  have hp : (ports U G o).filterMap f = Q := by
    rw [hq']
    exact filter_agree he
  have hv : Arrives f (ports U G o) V := by
    intro i hi j hj
    exact hq j (hp ▸ List.mem_filterMap.mpr ⟨i, hi, hj⟩)
  have ho := hf o h.on_ports.answer
  cases e : f o with
  | none =>
    rw [e] at ho
    exact False.elim (hn (ho.fixed (Fixed.const D false)))
  | some r =>
    rw [e] at ho
    exact ⟨f, r, hp, hf, e, ha, h.on_ports.rewrite_ok ha hv hd e,
      h.on_ports.rewrite_sound hs hf, ho⟩

#print axioms Chain.trace

theorem Trace.marked (h : Trace D v U G o V Q f r) (hc : Clear D v Q)
    {i : Nat} (hi : i ∈ ports U G o) :
    f i = none ↔ Fixed D (wire v i) := by
  have hs := h.faithful i (List.mem_append_left _ hi)
  constructor
  · intro he
    rw [he] at hs
    exact hs.fixed (Fixed.const D false)
  intro hf
  cases he : f i with
  | none => rfl
  | some j =>
    have hj : j ∈ Q := h.input ▸ List.mem_filterMap.mpr ⟨i, hi, he⟩
    rw [he] at hs
    exact False.elim (hc _ hj (hs.symm.fixed hf))

#print axioms Trace.marked

theorem Routes.clear (h : Routes D v w P Q) (hp : Clear D v P) : Clear D w Q := by
  obtain ⟨f, rfl, hf⟩ := h
  intro j hj
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hj
  have hs := hf i hi
  rw [he] at hs
  exact fun hc => hp i hi (hs.fixed hc)

#print axioms Routes.clear

theorem Lin.clear (h : Lin X Y R P) (hv : Holds D v R) :
    ∃ Q, Move D v X Y R P X Y R Q ∧ Clear D v Q ∧ cost X Y R Q ≤ cost X Y R P := by
  classical
  let k := fun i => decide (¬Fixed D (wire v i))
  obtain ⟨hl, hc⟩ := h.fewer_ports (Q := P.filter k) List.filter_sublist
  have hr : Routes D v v P (P.filter k) := by
    apply Routes.filter
    intro i _ hi
    exact Classical.byContradiction (fun hh => by simp [k, hh] at hi)
  exact ⟨_, ⟨hl, hv, fun _ hi => hi, fun _ hi => hi, hr⟩, fun _ hi =>
    of_decide_eq_true (List.mem_filter.mp hi).2, hc⟩

#print axioms Lin.clear

theorem Move.finalize (h : Move D v X Y R P T Z S Q) :
    ∃ W J L, Move D v X Y R P T W J L ∧ Normal W J L ∧ Clear D v L ∧
      cost T W J L ≤ cost T Z S Q := by
  obtain ⟨B, hb, hcl, hc⟩ := h.lin.clear h.holds
  obtain ⟨W', J', L', hn', hm', he'⟩ := (Move.refl hb.lin hb.holds).normal
  exact ⟨W', J', L', h.trans (hb.trans hn'), hm', hn'.route.clear hcl, Nat.le_trans he' hc⟩

#print axioms Move.finalize

end KnuthNet

namespace KnuthNet

open KnuthMatrix

def bonus (f : Wiring) (G : Program) (o : Nat) : Nat :=
  G.countP (blocked f) + extra f G o

variable {U : List Nat} {G : Program} {o : Nat} {f : Wiring}

private theorem kept_and_marked (f : Wiring) (P : List Nat) :
    (P.filterMap f).length + P.countP (fun i => (f i).isNone) = P.length := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    cases e : f i <;> simp [e] <;> omega

#print axioms kept_and_marked

theorem Chain.fee (h : Chain U G o) (hl : Live G o) (ha : Action f G) (ho : f o ≠ none) :
    (rewrite f G).length + (ports U G o).length + bonus f G o =
      G.length + ((ports U G o).filterMap f).length := by
  have hb := ha.balance o
  have hr := kept_and_marked f (ports U G o)
  have ho' : (f o).isNone ≠ true := fun he => ho (by simpa using he)
  rw [h.mark_total hl f, ite_eq_right ho'] at hb
  unfold bonus
  omega

#print axioms Chain.fee

theorem bonus.block {g : Box} (hg : g ∈ G) (hb : blocked f g = true) (o : Nat) :
    1 ≤ bonus f G o := by
  unfold bonus
  rw [List.countP_eq_length_filter]
  exact Nat.le_trans (List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, hb⟩))
    (Nat.le_add_right _ _)

#print axioms bonus.block

theorem bonus.branch {i : Nat} (hi : i ∈ ids G) (hf : f i = none) (o : Nat) :
    (refs G o).count i ≤ 1 + bonus f G o := by
  have hm : i ∈ (ids G).filter (fun j => (f j).isNone) :=
    List.mem_filter.mpr ⟨hi, by simp [hf]⟩
  have he : (refs G o).count i ≤ 1 + extra f G o := excess_at hm
  unfold bonus
  omega

#print axioms bonus.branch

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o r : Nat} {f : Wiring}

private theorem refs_rewrite_tail {g : Box} {j : Nat} (hj : j ∈ refs (rewrite f G) r) :
    j ∈ refs (rewrite f (g :: G)) r := by
  unfold rewrite at hj ⊢
  rw [List.filterMap_cons]
  cases he : g.image f with
  | none => exact hj
  | some b => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)

#print axioms refs_rewrite_tail

/-- In the absence of blocking, every surviving port is still used.
If its reader disappears, the reader transmits it to a live destination. -/
theorem Chain.keep (h : Chain U G o) (hl : Live G o) (ha : Action f G)
    (hb : ∀ g ∈ G, blocked f g = false) (ho : f o = some r)
    {i j : Nat} (hi : i ∈ refs G o) (hu : i ∈ U) (hf : f i = some j) :
    j ∈ refs (rewrite f G) r := by
  induction G generalizing U i j with
  | nil =>
    have he : i = o := List.mem_singleton.mp hi
    subst i
    exact List.mem_singleton.mpr (Option.some.inj (hf.symm.trans ho))
  | cons g G ih =>
    have keepTail {k : Nat} (hk : k ∈ refs G o) (hu' : k ∈ g.dst :: U) (hf' : f k = some j) :
        j ∈ refs (rewrite f (g :: G)) r :=
      refs_rewrite_tail (ih h.2.2.2 (hl.tail h) ha.tail
        (fun b hg => hb b (List.mem_cons_of_mem _ hg)) hk hu' hf')
    have pass := keepTail (hl.first h) List.mem_cons_self
    have hs := ha.head
    have hn := hb g List.mem_cons_self
    rcases List.mem_cons.mp hi with he | hi
    · subst i
      cases ht : f g.b with
      | some b => simp [rewrite, Box.image, hf, ht, refs]
      | none =>
        simp only [Box.step, hf, ht] at hs
        exact pass (hs.resolve_right (fun hd => by simp [blocked, hf, ht, hd] at hn))
    rcases List.mem_cons.mp hi with he | hi
    · subst i
      cases ht : f g.a with
      | some a => simp [rewrite, Box.image, ht, hf, refs]
      | none =>
        simp only [Box.step, ht, hf] at hs
        exact pass (hs.resolve_right (fun hd => by simp [blocked, ht, hf, hd] at hn))
    · exact keepTail hi (List.mem_cons_of_mem _ hu) hf

#print axioms Chain.keep

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {X Y : List Nat} {R : Rows} {G : Program} {o : Nat}

/-- Count all row positions, gate arguments and the output by the names they use. -/
theorem Chain.beta (h : Chain (X ++ Y) G o) (hl : Live G o)
    (hs : Lin X Y R (ports (X ++ Y) G o)) (hp : Solvent Y R (ports (X ++ Y) G o))
    (hu : ∀ i ∈ X, i ∈ R.flatten ++ ports (X ++ Y) G o) :
    R.flatten.length + G.length + 1 = 2 * R.length + X.length +
      excess (R.flatten ++ refs G o) X 1 + excess (R.flatten ++ refs G o) Y 2 +
      excess (R.flatten ++ refs G o) (ids G) 1 := by
  have cov : ∀ i ∈ R.flatten ++ refs G o, i ∈ X ++ Y ++ ids G := by
    intro i hi
    rcases List.mem_append.mp hi with hr | hr
    · exact List.mem_append_left _ (hs.rows i hr)
    exact h.cover i hr
  have cnt (i : Nat) (hi : i ∈ X ++ Y) :
      (R.flatten ++ refs G o).count i = (R.flatten ++ ports (X ++ Y) G o).count i := by
    rw [List.count_append, List.count_append, count_ports hi]
  have hx : ∀ i ∈ X, 1 ≤ (R.flatten ++ refs G o).count i := by
    intro i hi
    rw [cnt i (List.mem_append_left _ hi)]
    exact List.count_pos_iff.mpr (hu i hi)
  have hy : ∀ i ∈ Y, 2 ≤ (R.flatten ++ refs G o).count i := by
    intro i hi
    rw [cnt i (List.mem_append_right _ hi)]
    exact hp i hi
  have hg : ∀ i ∈ ids G, 1 ≤ (R.flatten ++ refs G o).count i := by
    intro i hi
    obtain ⟨g, hm, rfl⟩ := mem_ids.mp hi
    exact List.count_pos_iff.mpr (List.mem_append_right _ (hl g hm))
  have eq := excess_three (h.names hs.names) cov hx hy hg
  have len : (ids G).length = G.length := List.length_map _
  rw [List.length_append, length_refs, len, ← hs.square.size] at eq
  omega

#print axioms Chain.beta

theorem length_wide (h : ∀ a ∈ R, 3 ≤ a.length) : 3 * R.length ≤ R.flatten.length := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons a R ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun r hm => h r (List.mem_cons_of_mem _ hm))
    rw [List.length_cons, List.flatten_cons, List.length_append]
    omega

#print axioms length_wide

end KnuthNet
