import KnuthConjecture.Network.Contract
import KnuthConjecture.Network.MarkSet
import KnuthConjecture.Network.Rebuild

set_option autoImplicit false

/-! # Fixing primary names while retaining the origin of each port -/

namespace KnuthNet

open KnuthMatrix

def omitNames (M L : List Nat) := L.filter (fun i => !M.contains i)

variable {D : Domain} {s : Sig} {v : Values} {X Y P M : List Nat} {R : Rows}
  {n m : Net} {f : Wiring} {q i : Nat}

theorem mem_omit : i ∈ omitNames M X ↔ i ∈ X ∧ i ∉ M := by simp [omitNames]

theorem length_omit (M L : List Nat) (hn : M.Nodup) :
    (omitNames M L).length + (M.map L.count).sum = L.length := by
  rw [count_over_subset hn]
  have h := (List.filter_append_perm M.contains L).length_eq
  rw [List.length_append,Nat.add_comm] at h
  exact h

theorem length_omit_sub (hm : M ⊆ X) (hn : M.Nodup) (hx : X.Nodup) :
    (omitNames M X).length + M.length = X.length := by
  have he : (M.map X.count).sum = M.length := by
    clear hn
    induction M with
    | nil => rfl
    | cons i M ih =>
      have hi := hm (List.mem_cons_self (a := i))
      simp [hx.count (a := i), hi,ih (fun _ e => hm (List.mem_cons_of_mem _ e)),Nat.add_comm]
  exact he ▸ length_omit M X hn

theorem Lin.omit (h : Lin X Y R P) (hm : M ⊆ X) :
    Lin (omitNames M X) Y (R.map (omitNames M)) [] := by
  have hs : ∀ i ∈ Y, i ∉ M := fun i hi e => h.out hi (hm e)
  refine ⟨h.names.sublist (List.filter_sublist.append_right _),?_,by simp,h.square.clear hs⟩
  unfold omitNames
  rw [flat_filter_names]
  intro i hi
  obtain ⟨hi,he⟩ := List.mem_filter.mp hi
  rcases List.mem_append.mp (h.rows _ hi) with hi | hi
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hi,he⟩)
  exact List.mem_append_right _ hi

structure InputTrace (D : Domain) (s : Sig) (n m : Net) (M : List Nat) (f : Wiring) : Prop where
  run : Runs D s m
  inputs : m.X = omitNames M n.X
  val : m.v = n.v
  action : Action f n.G
  faithful : Faithful D n.v f (n.U ++ ids n.G)
  force : Forced D n.v f n.G
  prog : m.G = rewrite f n.G
  output : f n.o = some m.o
  arrives : Arrives f n.U m.U
  marks : ∀ i ∈ n.U, f i = none ↔ i ∈ M
  identity : ∀ i ∈ m.X, f i = some i
  origin : ∀ i ∈ m.X, ∀ t ∈ n.U, f t = some i → t = i ∨
    ∃ r ∈ n.R, (omitNames M r).length = 2 ∧ i ∈ r
  transport : ∀ {E : Domain}, Holds E n.v n.R → (∀ i ∈ M, Fixed E (n.port i)) →
    Holds E n.v m.R ∧ Faithful E n.v f n.U
  count : ∀ i ∈ m.X, (∀ t ∈ n.U, f t = some i → t = i) →
    m.R.flatten.count i ≤ n.R.flatten.count i
  price : m.price + M.length + (M.map n.d).sum + bonus f n.G n.o ≤ n.price
  reduction : ∃ g, RowReduction (n.R.map (omitNames M)) m.R g ∧
    ∀ i ∈ n.U, i ∉ M → f i = some (g i)

private theorem map_count {g : Nat → Nat} {L : List Nat} (h : ∀ t ∈ L, g t = i → t = i) :
    (L.map g).count i ≤ L.count i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := ih fun _ e => h _ (List.mem_cons_of_mem _ e)
    rw [List.map_cons,List.count_cons,List.count_cons]
    split
    · rename_i he
      simp [h a List.mem_cons_self (by simpa using he)] at *
      omega
    omega

theorem degrees_sum (n : Net) (hm : M ⊆ n.U) :
    (M.map n.d).sum = (M.map n.R.flatten.count).sum + (M.map (refs n.G n.o).count).sum := by
  induction M with
  | nil => rfl
  | cons i M ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,
      n.degree (hm List.mem_cons_self), ih (fun _ e => hm (List.mem_cons_of_mem _ e))]
    omega

/-- Charging the original degrees is exact up to the bonus for further propagation.
    In particular a direct wire that has no short equation keeps its name. -/
theorem Runs.trace_inputs (h : Runs D s n) (hl : Live n.G n.o) (ho : ¬Fixed D s)
    (hm : M ⊆ n.X) (hn : M.Nodup) (hf : ∀ i ∈ M, Fixed D (n.port i))
    (hw : ∀ r ∈ n.R, 2 ≤ (omitNames M r).length) :
    ∃ m f, InputTrace D s n m M f := by
  have hmu : M ⊆ n.U := fun _ e => List.mem_append_left _ (hm e)
  let T := omitNames M n.X
  obtain ⟨Z,S,g,c⟩ := (h.lin.omit hm).contract (h.holds.drop hf) (by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact hw _ hr)
  let k (i) := if i ∈ M then none else some (g i)
  have hk : Faithful D n.v k n.U := by
    intro i hi
    unfold k
    split
    · exact (hf i (by assumption)).same (Fixed.const D false)
    exact c.same _
  obtain ⟨f,he,ht,ha,force⟩ := h.chain.propagate_fixed h.sound hk
  have mark (i) (hi : i ∈ n.U) : f i = none ↔ i ∈ M := by simp [he _ hi,k]
  have keep (i) (hi : i ∈ T ++ Z) : i ∈ n.U := by
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ (mem_omit.mp hi).1
    exact List.mem_append_right _ (c.kept hi)
  have arr : Arrives f n.U (T ++ Z) := by
    intro i hi j hj
    rw [he _ hi] at hj
    unfold k at hj
    split at hj
    · contradiction
    rename_i hu
    rw [← Option.some.inj hj]
    apply c.image
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ (mem_omit.mpr ⟨hi,hu⟩)
    exact List.mem_append_right _ hi
  have hh := ht _ h.chain.answer
  obtain ⟨r,hr⟩ : ∃ r, f n.o = some r := by
    cases e : f n.o with
    | none => rw [e] at hh; exact (ho (h.result.fixed (hh.fixed (Fixed.const D false)))).elim
    | some r => exact ⟨r,rfl⟩
  rw [hr] at hh
  let m := n.rebuilt T Z S f r
  have run : Runs D s m := ⟨c.lin.program_ports _ _, c.holds, c.wide,
    h.chain.rewrite_ok ha arr (fun _ e => h.chain.sep (keep _ e)) hr,
    h.chain.rewrite_sound h.sound ht, h.result.trans hh⟩
  refine ⟨m,f,run,rfl,rfl,ha,ht,force,rfl,hr,arr,mark,?_,?_,?_,?_,?_,?_⟩
  case refine_6 => exact ⟨g,c.reduction,fun i hi hn => (he i hi).trans (ite_eq_right hn)⟩
  · intro i hi
    rw [he i (keep _ (List.mem_append_left _ hi))]
    exact (ite_eq_right (mem_omit.mp hi).2).trans (congrArg some (c.fixed _ hi))
  · intro i hi t hu hti
    rw [he _ hu] at hti
    unfold k at hti
    split at hti
    · contradiction
    rcases c.origin i hi _ (Option.some.inj hti) with eq | ⟨a,hm,hl,hr⟩
    · exact .inl eq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact .inr ⟨_,hb,hl,(mem_omit.mp hr).1⟩
  · intro E hh hf
    obtain ⟨hh',hs⟩ := c.transport (hh.drop hf)
    refine ⟨hh',?_⟩
    intro i hi
    rw [he _ hi]
    unfold k
    split
    · exact (hf i (by assumption)).same (Fixed.const E false)
    exact hs _
  · intro i hi hkeep
    have hc := c.count i
    unfold omitNames at hc
    rw [flat_filter_names] at hc
    refine Nat.le_trans hc (Nat.le_trans (map_count ?_) ?_)
    · intro t ht eq
      obtain ⟨ht,hn⟩ := mem_omit.mp ht
      have hu := h.lin.rows _ ht
      apply hkeep _ hu
      rw [he _ hu,show k t = some (g t) from ite_eq_right hn,eq]
    rw [count_filter_keep (by simp [(mem_omit.mp (show i ∈ T from hi)).2])]
    exact Nat.le_refl _
  have he := h.chain.mark_mass hl ha hr hmu hn (fun i hi => (mark i (hmu hi)).mpr hi)
  have he' := run.price
  change m.price + 2 * S.length = T.length + S.flatten.length + (rewrite f n.G).length at he'
  have cost := c.size
  unfold omitNames at cost
  rw [flat_filter_names,List.length_map] at cost
  have h1 := length_omit M n.R.flatten hn
  have h2 := length_omit_sub hm hn h.lin.inputs
  have h3 := h.price
  rw [degrees_sum n hmu]
  unfold T omitNames at *
  omega

#print axioms Runs.trace_inputs

end KnuthNet
