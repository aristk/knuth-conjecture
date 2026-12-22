import KnuthConjecture.Network.OrdinaryTrim
import KnuthConjecture.Network.MarkSet

set_option autoImplicit false

/-! # Lower bounds by restriction

The parameter type describes arbitrary assignments. A circuit on a
larger domain needs only to realize these assignments, up to phases.
This lets us use the same bound on a face and on a diagonal.
-/

namespace KnuthNet.Restriction

open KnuthMatrix TableSearch

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U V : List Nat}
  {o i j d k : Nat} {G : Program} {f a b : α → Bool} {L R : List (α → Bool)}

/-- Assignments witnessing the requested primary and output values. -/
structure Model (D : Domain) (s : Sig) (v : Values) (U : List Nat)
    (f : α → Bool) (L : List (α → Bool)) where
  row : α → Bits
  valid : ∀ x, D (row x)
  label : Nat → α → Bool
  perm : L.Perm (U.map label)
  read : ∀ i ∈ U, ∃ p, ∀ x, v (row x) i = xor p (label i x)
  out : ∃ p, ∀ x, s (row x) = xor p (f x)

def Changes (f : α → Bool) : Prop := ∃ x y, f x ≠ f y

def Determines (f : α → Bool) (L : List (α → Bool)) : Prop :=
  ∀ x y, (∀ a ∈ L, a x = a y) → f x = f y

def Essential (f : α → Bool) (L : List (α → Bool)) : Prop :=
  ∀ a R, L.Perm (a :: R) → ¬ Determines f R

structure Lower (f : α → Bool) (L : List (α → Bool)) (d : Nat) : Prop where
  changes : Changes f
  cost : ∀ {D s v U G o}, Chain U G o → Sound D v G → Same D s (wire v o) →
    U.Nodup → Model D s v U f L → d ≤ G.length

theorem Model.varies (m : Model D s v U f L) (hf : Changes f) : ¬Fixed D s := by
  obtain ⟨x, y, ne⟩ := hf
  obtain ⟨p, hp⟩ := m.out
  rintro ⟨c, hc⟩
  have eq := (hc _ (m.valid x)).trans (hc _ (m.valid y)).symm
  rw [hp, hp] at eq
  exact ne (by simpa using congrArg (xor p) eq)

theorem Model.inputs (m : Model D s v U f L)
    (hc : Chain V G o) (hs : Sound D v G) (hr : Same D s (wire v o))
    (sub : V ⊆ U) : Determines f (V.map m.label) := by
  intro x y he
  have eq := hr.agree (m.valid x) (m.valid y) (hc.agree hs (m.valid x) (m.valid y) (by
    intro i hi
    obtain ⟨p, hp⟩ := m.read i (sub hi)
    rw [hp, hp, he _ (List.mem_map_of_mem hi)]))
  obtain ⟨p, hp⟩ := m.out
  rw [hp, hp] at eq
  simpa using congrArg (xor p) eq

theorem Model.active (m : Model D s v U f L) (hf : Changes f) (he : Essential f L)
    (hc : Chain U G o) (hs : Sound D v G) (hr : Same D s (wire v o)) (nd : U.Nodup) :
    ∃ H r, Active D s U H v r ∧ H.length ≤ G.length := by
  obtain ⟨V, H, r, h, sub, le⟩ := hc.active_subset hs hr (m.varies hf) nd
  have all : U ⊆ V := by
    intro i hi
    apply Classical.byContradiction
    intro hn
    have hu := m.perm.trans ((List.perm_cons_erase hi).map m.label)
    apply he _ _ hu
    intro x y eq
    apply m.inputs h.chain h.sound h.result sub.subset x y
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have ne : j ≠ i := fun e => hn (e ▸ hj)
    exact eq _ (List.mem_map_of_mem ((List.mem_erase_of_ne ne).mpr (sub.subset hj)))
  have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le (nodup_length_le145 _ _ nd all))
  exact ⟨_, _, eq ▸ h, le⟩

/-- Precompose all the signals by an arbitrary substitution. -/
def pull (t : β → α) (L : List (α → Bool)) := L.map (fun a => a ∘ t)

theorem Lower.sample {g : β → Bool} {W : List (β → Bool)}
    (t : β → α) (h : Lower g W d) (hp : W.Perm (pull t L))
    (hg : ∃ p, ∀ x, f (t x) = xor p (g x)) : Lower f L d := by
  obtain ⟨p, hv⟩ := hg
  constructor
  · obtain ⟨x, y, ne⟩ := h.changes
    refine ⟨t x, t y, fun eq => ne ?_⟩
    rw [hv, hv] at eq
    simpa using congrArg (xor p) eq
  intro D s v U G o hc hs hr nd m
  refine h.cost hc hs hr nd ⟨m.row ∘ t, fun x => m.valid _, fun i => m.label i ∘ t, ?_, ?_, ?_⟩
  · simpa only [List.map_map, Function.comp_def] using hp.trans (m.perm.map (fun a => a ∘ t))
  · intro i hi
    obtain ⟨r, hr⟩ := m.read i hi
    exact ⟨r, fun x => hr _⟩
  obtain ⟨r, he⟩ := m.out
  exact ⟨xor r p, fun x => by simp [he, hv]⟩

/-- A fixed primary saves one gate for each occurrence. The residual
    circuit may have unused ports, which is why the lower bound is
    formulated for arbitrary chains. -/
theorem Lower.charge {t : β → α} (low : Lower (f ∘ t) (pull t R) d)
    (m : Model D s v U f L) (chain : Chain U G o) (live : Live G o)
    (sound : Sound D v G) (ans : Same D s (wire v o)) (nd : U.Nodup)
    (hi : i ∈ U) (hp : R.Perm ((U.erase i).map m.label))
    (hf : ∃ c, ∀ x, m.label i (t x) = c) : d + (refs G o).count i ≤ G.length := by
  let E : Domain := fun x => ∃ y, x = m.row (t y)
  have incl (x) (hx : E x) : D x := by obtain ⟨y, rfl⟩ := hx; exact m.valid _
  have sub : Model E s v (U.erase i) (f ∘ t) (pull t R) := by
    refine ⟨m.row ∘ t, fun x => ⟨x, rfl⟩, fun j => m.label j ∘ t, ?_, ?_, ?_⟩
    · simpa only [pull, List.map_map, Function.comp_def] using hp.map (fun a => a ∘ t)
    · intro j hj
      obtain ⟨b, hb⟩ := m.read j (List.erase_subset hj)
      exact ⟨b, fun _ => hb _⟩
    obtain ⟨b, hb⟩ := m.out
    exact ⟨b, fun _ => hb _⟩
  have fix : Fixed E (wire v i) := by
    obtain ⟨b, hb⟩ := m.read i hi
    obtain ⟨c, hc⟩ := hf
    refine ⟨xor b c, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hb _).trans (congrArg (xor b) (hc x))
  have hr := ans.restrict incl
  obtain ⟨H, r, hc, hs, he, le, _⟩ := chain.mark_many (V := U.erase i)
    (M := [i]) (L := []) live (sound.restrict incl)
    (fun h => sub.varies low.changes (hr.fixed h)) (by simp [hi]) (by simp)
    (fun j => by rw [nd.mem_erase_iff]; simp [and_comm])
    (by simp) (by simp) (by simpa) (by simp)
  have := low.cost hc hs (hr.trans he) (nd.erase _) sub
  simp at le
  omega

theorem Lower.fix (he : ¬Determines f R) (hp : L.Perm (a :: R)) (t : β → α)
    (hf : ∃ c, ∀ x, a (t x) = c) (low : Lower (f ∘ t) (pull t R) d) :
    Lower f L (d + 1) := by
  have ch : Changes f := by
    obtain ⟨x, y, ne⟩ := low.changes
    exact ⟨t x, t y, ne⟩
  refine ⟨ch, ?_⟩
  intro D s v U G o hc hs hr nd m
  obtain ⟨H, r, chain, sound, ans, live, _, le⟩ := hc.trim_live hs hr (m.varies ch)
  obtain ⟨i, hi, ha⟩ := List.mem_map.mp (m.perm.mem_iff.mp
    (hp.mem_iff.mpr List.mem_cons_self))
  subst a
  have perm := ((hp.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)).cons_inv
  have use : i ∈ refs H r := by
    apply Classical.byContradiction
    intro hn
    have hc' : Chain (U.erase i) H r := chain.change
      (fun j hj hu => nd.mem_erase_iff.mpr ⟨fun e => hn (e ▸ hj), hu⟩)
      (fun _ hm => chain.sep (List.erase_subset hm))
    exact he fun x y eq => m.inputs hc' sound ans List.erase_subset x y
      (fun _ hm => eq _ (perm.mem_iff.mpr hm))
  have := low.charge m chain live sound ans nd hi perm hf
  have := List.count_pos_iff.mpr use
  omega

theorem Lower.weaken (h : Lower f L d) (le : k ≤ d) : Lower f L k :=
  ⟨h.changes, fun hc hs hr nd m => Nat.le_trans le (h.cost hc hs hr nd m)⟩

theorem Lower.phase (low : Lower f (a :: R) d) (p : Bool) :
    Lower f ((fun x => xor p (a x)) :: R) d := by
  refine ⟨low.changes, ?_⟩
  intro D s v U G o hc hs hr nd m
  obtain ⟨i, hi, he⟩ := List.mem_map.mp (m.perm.mem_iff.mp List.mem_cons_self)
  let l j := if j = i then a else m.label j
  have eq (j) (hj : j ∈ U.erase i) : l j = m.label j :=
    ite_eq_right (nd.mem_erase_iff.mp hj).1
  refine low.cost hc hs hr nd ⟨m.row, m.valid, l, ?_, ?_, m.out⟩
  · have perm := List.perm_cons_erase hi
    have hh := m.perm.trans (perm.map m.label)
    rw [List.map_cons, he] at hh
    apply List.Perm.trans _ (perm.map l).symm
    rw [List.map_cons, List.map_congr_left eq, show l i = a by simp [l]]
    exact hh.cons_inv.cons _
  intro j hj
  obtain ⟨q, hq⟩ := m.read j hj
  by_cases e : j = i
  · subst j
    exact ⟨xor q p, fun x => by simp [hq, he, l]⟩
  rw [eq j ((List.mem_erase_of_ne e).mpr hj)]
  exact ⟨q, hq⟩

end KnuthNet.Restriction
