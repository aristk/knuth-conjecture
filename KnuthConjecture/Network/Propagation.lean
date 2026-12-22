import KnuthConjecture.Network.Program

set_option autoImplicit false

/-!
# Propagation through the acyclic suffix

Each step extends the substitution on the available names. When
two operands survive the gate is retained and both wires may be
rephased. At a constant operand it either transmits the other
operand or becomes constant itself.
-/

namespace KnuthNet

open KnuthMatrix

variable {U V : List Nat} {G : Program} {o : Nat} {D : Domain} {v : Values}
  {f t : Wiring} {g : Box}

theorem Box.ok.extend (h : g.ok D v) (a : Same D (wire v g.a) (signal v (f g.a)))
    (b : Same D (wire v g.b) (signal v (f g.b))) :
    ∃ z, Same D (wire v g.dst) (signal v z) ∧
      (∀ t : Wiring, t g.a = f g.a → t g.b = f g.b → t g.dst = z → g.step t) := by
  have he := Op.congr h a.symm b.symm (Same.refl _ _)
  cases ha : f g.a with
  | none =>
    rw [ha] at he
    cases hb : f g.b with
    | none =>
      rw [hb] at he
      have hh := he.fixed_left (Fixed.const D false)
      have hd : Fixed D (wire v g.dst) := hh.elim id fun hm => hm.fixed (Fixed.const D false)
      exact ⟨none, hd.same (Fixed.const _ _), fun t ht hu hz => by
        simp [Box.step, ht, hu, hz]⟩
    | some j =>
      rw [hb] at he
      rcases he.fixed_left (Fixed.const D false) with hd | hs
      · exact ⟨none, hd.same (Fixed.const _ _), fun t ht hu hz => by
          simp [Box.step, ht, hu, hz]⟩
      exact ⟨some j, hs, fun t ht hu hz => by simp [Box.step, ht, hu, hz]⟩
  | some i =>
    rw [ha] at he
    cases hb : f g.b with
    | none =>
      rw [hb] at he
      rcases he.swap.fixed_left (Fixed.const D false) with hd | hs
      · exact ⟨none, hd.same (Fixed.const _ _), fun t ht hu hz => by
          simp [Box.step, ht, hu, hz]⟩
      exact ⟨some i, hs, fun t ht hu hz => by simp [Box.step, ht, hu, hz]⟩
    | some j =>
      exact ⟨some g.dst, Same.refl _ _, fun t ht hu hz => by
        simp [Box.step, ht, hu, hz]⟩

#print axioms Box.ok.extend

/-- When at least one operand is marked, also mark the result whenever
    it is constant on the current domain. -/
def Forced (D : Domain) (v : Values) (f : Wiring) (G : Program) : Prop :=
  ∀ g ∈ G, (f g.a = none ∨ f g.b = none) → Fixed D (wire v g.dst) → f g.dst = none

private theorem Box.ok.force (h : g.ok D v)
    (a : Same D (wire v g.a) (signal v (f g.a)) ∨ f g.a = none ∧ Fixed D (wire v g.dst))
    (b : Same D (wire v g.b) (signal v (f g.b)) ∨ f g.b = none ∧ Fixed D (wire v g.dst)) :
    ∃ z, Same D (wire v g.dst) (signal v z) ∧
      (∀ t : Wiring, t g.a = f g.a → t g.b = f g.b → t g.dst = z → g.step t) ∧
      ((f g.a = none ∨ f g.b = none) → Fixed D (wire v g.dst) → z = none) := by
  by_cases he : (f g.a = none ∨ f g.b = none) ∧ Fixed D (wire v g.dst)
  · refine ⟨none,he.2.same (Fixed.const D false),?_,fun _ _ => rfl⟩
    intro t ht hu hz
    unfold Box.step
    rw [ht,hu,hz]
    rcases he.1 with left | right
    · rw [left]
      cases f g.b <;> simp
    · rw [right]
      cases f g.a <;> simp
  obtain ⟨z,hz,hh⟩ := h.extend
    (a.resolve_right fun e => he ⟨.inl e.1,e.2⟩) (b.resolve_right fun e => he ⟨.inr e.1,e.2⟩)
  exact ⟨z,hz,hh,fun hf hg => (he ⟨hf,hg⟩).elim⟩

/-- An input chosen as a function of the other bits can also be marked
    if all its readers have constant results. -/
theorem Chain.propagate_ignoring (h : Chain U G o) (hs : Sound D v G) (L : List Nat)
    (hf : ∀ i ∈ U, i ∉ L → Same D (wire v i) (signal v (f i)))
    (hm : ∀ i ∈ L, i ∈ U ∧ f i = none)
    (hc : ∀ g ∈ G, g.a ∈ L ∨ g.b ∈ L → Fixed D (wire v g.dst)) :
    ∃ t : Wiring, (∀ i ∈ U, t i = f i) ∧
      (∀ i ∈ U ++ ids G, i ∉ L → Same D (wire v i) (signal v (t i))) ∧
      Action t G ∧ Forced D v t G := by
  induction G generalizing U f with
  | nil => exact ⟨f, fun _ _ => rfl, by simpa [ids] using hf, by simp [Action],by simp [Forced]⟩
  | cons g G ih =>
    obtain ⟨z, hz, he, hj⟩ := hs.head.force
      (Classical.or_iff_not_imp_right.mpr fun hn => hf _ h.1
        (fun e => hn ⟨(hm _ e).2,hc _ List.mem_cons_self (.inl e)⟩))
      (Classical.or_iff_not_imp_right.mpr fun hn => hf _ h.2.1
        (fun e => hn ⟨(hm _ e).2,hc _ List.mem_cons_self (.inr e)⟩))
    let k : Wiring := fun i => if i = g.dst then z else f i
    have old (i : Nat) (hi : i ∈ U) : k i = f i :=
      ite_eq_right (fun e : i = g.dst => h.2.2.1 (e ▸ hi))
    have hk : ∀ i ∈ g.dst :: U, i ∉ L → Same D (wire v i) (signal v (k i)) := by
      intro i hi hn
      rcases List.mem_cons.mp hi with rfl | hi
      · simpa only [k, ite_true] using hz
      rw [old i hi]
      exact hf i hi hn
    obtain ⟨t, hkeep, ht, ha, hforce⟩ := ih h.2.2.2 hs.tail hk
      (fun i hi => ⟨List.mem_cons_of_mem _ (hm i hi).1,(old _ (hm i hi).1).trans (hm i hi).2⟩)
      (fun _ hi => hc _ (List.mem_cons_of_mem _ hi))
    have hkeep' (i : Nat) (hi : i ∈ U) : t i = f i :=
      (hkeep i (List.mem_cons_of_mem _ hi)).trans (old i hi)
    refine ⟨t, hkeep', fun i hi => ht i (List.perm_middle.mem_iff.mp hi), ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact he t (hkeep' _ h.1) (hkeep' _ h.2.1)
          ((hkeep _ List.mem_cons_self).trans (ite_eq_left rfl))
      exact ha b hb
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [hkeep' _ h.1,hkeep' _ h.2.1,
        show t b.dst = z from (hkeep _ List.mem_cons_self).trans (ite_eq_left rfl)]
      exact hj
    exact hforce b hb

theorem Chain.propagate_fixed (h : Chain U G o) (hs : Sound D v G) (hf : Faithful D v f U) :
    ∃ t : Wiring, (∀ i ∈ U, t i = f i) ∧ Faithful D v t (U ++ ids G) ∧ Action t G ∧ Forced D v t G := by
  obtain ⟨t,hu,ht,ha,he⟩ := h.propagate_ignoring hs [] (fun i hi _ => hf i hi)
    (by simp) (by simp)
  exact ⟨t,hu,fun i hi => ht i hi (by simp),ha,he⟩

#print axioms Chain.propagate_fixed

theorem Chain.propagate (h : Chain U G o) (hs : Sound D v G) (hf : Faithful D v f U) :
    ∃ t : Wiring, (∀ i ∈ U, t i = f i) ∧ Faithful D v t (U ++ ids G) ∧ Action t G := by
  obtain ⟨t,he,ht,ha,_⟩ := h.propagate_fixed hs hf
  exact ⟨t,he,ht,ha⟩

#print axioms Chain.propagate

theorem Chain.rewrite_sound_some (h : Chain U G o) (hs : Sound D v G)
    (hf : ∀ i ∈ U ++ ids G, f i ≠ none → Same D (wire v i) (signal v (f i))) : Sound D v (rewrite f G) := by
  induction G generalizing U with
  | nil => simp [Sound, rewrite]
  | cons g G ih =>
    have ht := ih h.2.2.2 hs.tail (fun i hi => hf i (List.perm_middle.mem_iff.mpr hi))
    have ha := hf _ (List.mem_append_left _ h.1)
    have hb := hf _ (List.mem_append_left _ h.2.1)
    intro k hk
    unfold rewrite at hk
    rw [List.filterMap_cons] at hk
    cases e : f g.a with
    | none => exact ht k (by simpa [Box.image, e, rewrite] using hk)
    | some i =>
      cases d : f g.b with
      | none => exact ht k (by simpa [Box.image, d, e, rewrite] using hk)
      | some j =>
        simp only [Box.image, e, d, List.mem_cons] at hk
        rcases hk with rfl | hk
        · specialize ha (by simp [e])
          specialize hb (by simp [d])
          rw [e] at ha
          rw [d] at hb
          exact Op.congr hs.head ha.symm hb.symm (Same.refl _ _)
        exact ht k hk

theorem Chain.rewrite_sound (h : Chain U G o) (hs : Sound D v G)
    (hf : Faithful D v f (U ++ ids G)) : Sound D v (rewrite f G) :=
  h.rewrite_sound_some hs (fun i hi _ => hf i hi)

#print axioms Chain.rewrite_sound

theorem Action.tail (h : Action f (g :: G)) : Action f G :=
  fun _ hi => h _ (List.mem_cons_of_mem _ hi)

#print axioms Action.tail

theorem Action.head (h : Action f (g :: G)) : g.step f := h _ List.mem_cons_self

#print axioms Action.head

theorem Arrives.extend (h : Arrives f U V) {q : Nat} (hh : ∀ j, f q = some j → j ∈ V) :
    Arrives f (q :: U) V :=
  fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hh) (h i)

#print axioms Arrives.extend

theorem Arrives.more (h : Arrives f U V) (q : Nat) : Arrives f U (q :: V) :=
  fun i hi j hj => List.mem_cons_of_mem _ (h i hi j hj)

#print axioms Arrives.more

theorem Chain.rewrite_ok (h : Chain U G o) (ha : Action f G)
    (hf : Arrives f U V) (hd : ∀ i ∈ V, i ∉ ids G) {r : Nat} (ho : f o = some r) :
    Chain V (rewrite f G) r := by
  induction G generalizing U V with
  | nil => exact hf o h r ho
  | cons g G ih =>
    have hn : g.dst ∉ V := fun hi => hd _ hi List.mem_cons_self
    have ht (i : Nat) (hi : i ∈ V) : i ∉ ids G := fun hm =>
      hd i hi (List.mem_cons_of_mem _ hm)
    have hg := ha.head
    unfold Box.step at hg
    unfold rewrite
    rw [List.filterMap_cons]
    cases he : f g.a with
    | none =>
      simp only [Box.image, he]
      apply ih h.2.2.2 ha.tail _ ht
      apply hf.extend
      intro j hj
      cases hb : f g.b with
      | none => simp [he, hb, hj] at hg
      | some b =>
        simp [he, hb, hj] at hg
        exact hg.symm ▸ hf _ h.2.1 b hb
    | some a =>
      cases hb : f g.b with
      | none =>
        simp only [Box.image, he, hb]
        apply ih h.2.2.2 ha.tail _ ht
        apply hf.extend
        intro j hj
        simp [he, hb, hj] at hg
        exact hg.symm ▸ hf _ h.1 a he
      | some b =>
        simp only [Box.image, he, hb]
        refine ⟨hf _ h.1 a he, hf _ h.2.1 b hb, hn, ih h.2.2.2 ha.tail ?_ ?_⟩
        · apply (hf.more g.dst).extend
          intro j hj
          simp [he, hb, hj] at hg
          exact List.mem_cons.mpr (Or.inl hg)
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact h.2.2.2.sep List.mem_cons_self
          exact ht i hi

#print axioms Chain.rewrite_ok

end KnuthNet

namespace KnuthNet

open KnuthMatrix

def blocked (f : Wiring) (g : Box) : Bool :=
  (f g.dst).isNone && xor (f g.a).isNone (f g.b).isNone

private theorem Box.step_count {g : Box} {f : Wiring} (h : g.step f) (G : Program) :
    (rewrite f (g :: G)).length + (if (f g.a).isNone then 1 else 0)
      + (if (f g.b).isNone then 1 else 0) + (if blocked f g then 1 else 0) =
    (rewrite f G).length + 1 + (if (f g.dst).isNone then 1 else 0) := by
  cases ha : f g.a <;> cases hb : f g.b <;> simp only [Box.step, ha, hb] at h
  · simp [rewrite, Box.image, blocked, ha, hb, h]
  · rcases h with hp | hm
    · simp [rewrite, Box.image, blocked, ha, hb, hp]
    · simp [rewrite, Box.image, blocked, ha, hb, hm]
  · rcases h with hp | hm
    · simp [rewrite, Box.image, blocked, ha, hb, hp]
    · simp [rewrite, Box.image, blocked, ha, hb, hm]
  · simp [rewrite, Box.image, blocked, ha, hb, h]

#print axioms Box.step_count

theorem Action.balance {G : Program} {f : Wiring} (h : Action f G) (o : Nat) :
    (rewrite f G).length + (refs G o).countP (fun i => (f i).isNone) + G.countP (blocked f) =
    G.length + (ids G).countP (fun i => (f i).isNone) + (if (f o).isNone then 1 else 0) := by
  induction G with
  | nil => simp [rewrite, refs, ids, List.countP_cons]
  | cons g G ih =>
    have hhead := Box.step_count (h g List.mem_cons_self) G
    have htail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [refs, ids, List.map_cons, List.countP_cons, List.length_cons] at htail ⊢
    omega

#print axioms Action.balance

end KnuthNet

namespace KnuthNet

open KnuthMatrix

/-- Uses of marked gate outputs beyond the first use of each. -/
def extra (f : Wiring) (G : Program) (o : Nat) : Nat :=
  excess (refs G o) ((ids G).filter (fun i => (f i).isNone)) 1

#print axioms extra

/-- Each marked reference is a port or a use of a marked gate output.
Liveness supplies one such use for every marked gate. -/
theorem Chain.mark_total {U : List Nat} {G : Program} {o : Nat}
    (h : Chain U G o) (hl : Live G o) (f : Wiring) :
    (refs G o).countP (fun i => (f i).isNone) =
      (ports U G o).countP (fun i => (f i).isNone) +
      (ids G).countP (fun i => (f i).isNone) + extra f G o := by
  let mark := fun i => (f i).isNone
  let M := (ids G).filter mark
  let V := (refs G o).filter (fun i => !U.contains i)
  have hd : M.Nodup := h.nd.sublist List.filter_sublist
  have hs : ∀ i ∈ V.filter mark, i ∈ M := by
    intro i hi
    obtain ⟨hv, hm⟩ := List.mem_filter.mp hi
    obtain ⟨hr, hn⟩ := List.mem_filter.mp hv
    have hu : i ∉ U := by simpa using hn
    exact List.mem_filter.mpr ⟨(List.mem_append.mp (h.cover i hr)).resolve_left hu, hm⟩
  have he : M.map (fun i => (V.filter mark).count i) = M.map (fun i => (refs G o).count i) := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨hid, hm⟩ := List.mem_filter.mp hi
    have hu : i ∉ U := fun hu => h.sep hu hid
    rw [count_filter_keep hm]
    exact count_filter_keep (f := fun j => !U.contains j) (by simp [hu]) _
  have hlo : ∀ i ∈ M, 1 ≤ (refs G o).count i := by
    intro i hi
    obtain ⟨g, hg, rfl⟩ := mem_ids.mp (List.mem_filter.mp hi).1
    exact List.count_pos_iff.mpr (hl g hg)
  have hsum := count_over_names hd hs
  rw [he, excess_count _ _ 1 hlo, Nat.one_mul] at hsum
  have hp := ((List.filter_append_perm (fun i => U.contains i) (refs G o)).filter mark).length_eq
  rw [List.filter_append, List.length_append] at hp
  change ((ports U G o).filter mark).length + (V.filter mark).length =
    ((refs G o).filter mark).length at hp
  simp only [List.countP_eq_length_filter]
  change ((refs G o).filter mark).length =
    ((ports U G o).filter mark).length + M.length + excess (refs G o) M 1
  rw [← hp, ← hsum, Nat.add_assoc]

#print axioms Chain.mark_total

end KnuthNet

namespace KnuthNet

open KnuthMatrix

variable {U V : List Nat} {G : Program} {o : Nat}

/-- Changing the available inputs preserves the program if all used inputs
    remain available and no destination is introduced. -/
theorem Chain.change (h : Chain U G o) (hi : ∀ i ∈ refs G o, i ∈ U → i ∈ V)
    (hn : ∀ i ∈ V, i ∉ ids G) : Chain V G o := by
  induction G generalizing U V with
  | nil => exact hi o (answer_ref _ _) h
  | cons g G ih =>
    refine ⟨hi _ List.mem_cons_self h.1,
      hi _ (List.mem_cons_of_mem _ List.mem_cons_self) h.2.1,
      fun hv => hn _ hv List.mem_cons_self, ih h.2.2.2 ?_ ?_⟩
    · intro i hr hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (hi i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) hu)
    · intro i hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Chain.sep h.2.2.2 List.mem_cons_self
      exact fun hm => hn i hv (List.mem_cons_of_mem _ hm)

#print axioms Chain.change

/-- Delete one unused destination, retaining the relative order of all other gates. -/
theorem Chain.dead (h : Chain U G o) (hd : ¬ Live G o) :
    ∃ H : Program, H.Sublist G ∧ H.length + 1 = G.length ∧ Chain U H o := by
  induction G generalizing U with
  | nil => exact False.elim (hd (by simp [Live]))
  | cons g G ih =>
    by_cases used : g.dst ∈ refs G o
    · have htail : ¬ Live G o := by
        intro live
        apply hd
        intro b hb
        apply List.mem_cons_of_mem
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp hb with rfl | hb
        · exact used
        exact live b hb
      obtain ⟨H, sub, len, hc⟩ := ih h.2.2.2 htail
      exact ⟨g :: H, sub.cons_cons g, congrArg Nat.succ len,
        h.1, h.2.1, h.2.2.1, hc⟩
    · refine ⟨G, (List.Sublist.refl G).cons g, rfl, Chain.change h.2.2.2 ?_ ?_⟩
      · intro i hir hi
        exact (List.mem_cons.mp hi).resolve_left (fun e => used (e ▸ hir))
      · exact fun i hi => Chain.sep h.2.2.2 (List.mem_cons_of_mem _ hi)

#print axioms Chain.dead

end KnuthNet
