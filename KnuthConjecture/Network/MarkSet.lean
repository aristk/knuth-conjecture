import KnuthConjecture.Network.InverseCost
import KnuthConjecture.Network.Trace

set_option autoImplicit false

/-! # Simultaneous marks in an ordinary program

When an input is free to vary without affecting the answer, it can
be chosen to give a constant at its only reader. Such an input need
not itself be constant.
-/

namespace KnuthNet

open KnuthMatrix

variable {U V M L : List Nat} {G : Program} {o r : Nat} {D : Domain} {v : Values}
  {f : Wiring} {g : Box}

def Apart (M : List Nat) (G : Program) : Prop :=
  ∀ g ∈ G, g.a ∈ M → g.b ∈ M → False

/-- Until a single marked position blocks, a mark on an earlier
    result requires two of the original marks at a single gate. -/
theorem Chain.no_internal (h : Chain U G o) (ha : Action f G) (hp : Apart M G)
    (hu : ∀ i ∈ U, f i = none → i ∈ M) (hb : bonus f G o = 0) :
    ∀ i ∈ ids G, f i ≠ none := by
  have hn : ∀ g ∈ G, blocked f g = false := fun g hg =>
    Bool.eq_false_iff.mpr fun e => by have := bonus.block hg e o; omega
  clear hb
  induction G generalizing U with
  | nil => simp [ids]
  | cons g G ih =>
    have hd : f g.dst ≠ none := by
      intro he
      have hh := hn g List.mem_cons_self
      cases h1 : f g.a <;> cases h2 : f g.b
      · exact hp g List.mem_cons_self (hu _ h.1 h1) (hu _ h.2.1 h2)
      · simp [blocked,he,h1,h2] at hh
      · simp [blocked,he,h1,h2] at hh
      have := ha.head
      simp [Box.step,h1,h2,he] at this
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hd
    refine ih h.2.2.2 ha.tail (fun _ hm => hp _ (List.mem_cons_of_mem _ hm)) ?_
      (fun _ hm => hn _ (List.mem_cons_of_mem _ hm)) _ hi
    intro j hj he
    rcases List.mem_cons.mp hj with rfl | hj
    · contradiction
    exact hu _ hj he

theorem Chain.mark_mass (h : Chain U G o) (hl : Live G o) (ha : Action f G) (ho : f o = some r)
    (hm : M ⊆ U) (hn : M.Nodup) (hf : ∀ i ∈ M, f i = none) :
    (rewrite f G).length + (M.map (refs G o).count).sum + bonus f G o ≤ G.length := by
  have he := ha.balance o
  have hno : (f o).isNone ≠ true := by simp [ho]
  rw [h.mark_total hl f,ite_eq_right hno] at he
  let L := (ports U G o).filter (fun i => (f i).isNone)
  have hc (i) (hi : i ∈ M) : L.count i = (refs G o).count i := by
    exact (List.count_filter (p := fun j => (f j).isNone) (by simp [hf i hi])).trans
      (count_ports (hm hi) _ _)
  have hi := List.length_filter_le M.contains L
  rw [← count_over_subset hn, List.map_congr_left hc] at hi
  unfold L at hi
  rw [← List.countP_eq_length_filter] at hi
  unfold bonus
  omega

theorem Chain.mark_trace (h : Chain U G o) (hl : Live G o) (hs : Sound D v G)
    (ho : ¬Fixed D (wire v o)) (hm : M ⊆ U) (hn : M.Nodup)
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ∉ M) (hli : L ⊆ M) (hlo : o ∉ L)
    (hf : ∀ i ∈ M, i ∉ L → Fixed D (wire v i))
    (hc : ∀ g ∈ G, g.a ∈ L ∨ g.b ∈ L → Fixed D (wire v g.dst)) :
    ∃ f r, Chain V (rewrite f G) r ∧ Sound D v (rewrite f G) ∧ Same D (wire v o) (wire v r) ∧
      Action f G ∧ Forced D v f G ∧ (∀ i ∈ U, f i = none ↔ i ∈ M) ∧
      (rewrite f G).length + (M.map (refs G o).count).sum + bonus f G o ≤ G.length := by
  let k i := if i ∈ M then none else some i
  have hk (i) (_ : i ∈ U) (hi : i ∉ L) : Same D (wire v i) (signal v (k i)) := by
    unfold k
    split
    · exact (hf i (by assumption) hi).same (Fixed.const D false)
    exact Same.refl _ _
  obtain ⟨f,he,ht,ha,hforce⟩ := h.propagate_ignoring (f := k) hs L hk
    (fun _ hi => ⟨hm (hli hi), ite_eq_left (hli hi)⟩) hc
  have fix (i) (hi : i ∈ M) : f i = none := (he i (hm hi)).trans (ite_eq_left hi)
  have mark (i) (hi : i ∈ U) (e : f i = none) : i ∈ M :=
    Classical.byContradiction fun hn => by rw [he _ hi,show k i = some i from ite_eq_right hn] at e; contradiction
  have arr : Arrives f U V := by
    intro i hi j hj
    have hu : i ∉ M := fun e => by rw [fix i e] at hj; contradiction
    rw [he _ hi,show k i = some i from ite_eq_right hu] at hj
    exact Option.some.inj hj ▸ (hv i).mpr ⟨hi,hu⟩
  have hh := ht o h.answer hlo
  obtain ⟨r,hr⟩ : ∃ r, f o = some r := by
    cases e : f o with
    | none => rw [e] at hh; exact (ho (hh.fixed (Fixed.const _ _))).elim
    | some r => exact ⟨_,rfl⟩
  rw [hr] at hh
  have len := h.mark_mass hl ha hr hm hn fix
  refine ⟨_, _, h.rewrite_ok ha arr (fun i hi => h.sep ((hv _).mp hi).1) hr,
    h.rewrite_sound_some hs (fun i hi hn => ht _ hi (fun e => hn (fix _ (hli e)))),hh,
    ha,hforce,fun _ hi => ⟨mark _ hi,fix _⟩,len⟩

theorem Chain.mark_many (h : Chain U G o) (hl : Live G o) (hs : Sound D v G)
    (ho : ¬Fixed D (wire v o)) (hm : M ⊆ U) (hn : M.Nodup)
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ∉ M) (hli : L ⊆ M) (hlo : o ∉ L)
    (hf : ∀ i ∈ M, i ∉ L → Fixed D (wire v i))
    (hc : ∀ g ∈ G, g.a ∈ L ∨ g.b ∈ L → Fixed D (wire v g.dst)) :
    ∃ H r, Chain V H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧
      H.length + (M.map (refs G o).count).sum ≤ G.length ∧
      (Apart M G → (∃ i ∈ L, i ∈ refs G o) → H.length + (M.map (refs G o).count).sum < G.length) := by
  obtain ⟨f,r,hc',hs',hh,ha,hforce,hmark,len⟩ :=
    h.mark_trace hl hs ho hm hn hv hli hlo hf hc
  have fix (i) (hi : i ∈ M) : f i = none := (hmark _ (hm hi)).mpr hi
  have mark (i) (hi : i ∈ U) (e : f i = none) : i ∈ M := (hmark _ hi).mp e
  refine ⟨_,_,hc',hs',hh,by omega,?_⟩
  rintro hp ⟨i,hi,hu⟩
  apply Nat.lt_of_not_ge
  intro hn
  have hd := h.no_internal ha hp mark (by omega)
  have gate : ∃ g ∈ G, g.a = i ∨ g.b = i := by
    clear hd len ha hforce hc' hs' hs h hl hc hp hn
    induction G with
    | nil => exact (hlo ((List.mem_singleton.mp hu) ▸ hi)).elim
    | cons g G ih =>
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_,List.mem_cons_self,.inl rfl⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_,List.mem_cons_self,.inr rfl⟩
      obtain ⟨b,hb,hb'⟩ := ih hu
      exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩
  obtain ⟨g,hg,e⟩ := gate
  exact hd _ (mem_ids.mpr ⟨g,hg,rfl⟩) (hforce g hg
    (by rcases e with rfl | rfl <;> simp [fix _ (hli hi)])
    (hc g hg (by rcases e with rfl | rfl <;> simp [hi])))

#print axioms Chain.mark_many

end KnuthNet
