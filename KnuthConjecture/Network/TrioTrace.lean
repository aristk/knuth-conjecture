import KnuthConjecture.Network.TrioExact

set_option autoImplicit false

/-! # Track primary positions away from the contracted rows -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def ApartRows (R : Rows) (i : Nat) (M : List Nat) : Prop :=
  ∀ r ∈ R, i ∈ r → ∀ l ∈ M, l ∉ r

namespace InputTrace
variable {M : List Nat} (h : InputTrace D s n m M f)
include h

theorem marked_off (hi : i ∈ m.X) : i ∈ n.X ∧ i ∉ M :=
  mem_omit.mp (h.inputs ▸ hi)

theorem anchored (hr : ∀ r ∈ n.R, 3 ≤ r.length) (hi : i ∈ m.X)
    (apart : ApartRows n.R i M) (he : e ∈ n.U) (ei : f e = some i) : e = i := by
  rcases h.origin _ hi _ he ei with eq | ⟨r,hm,hw,ir⟩
  · exact eq
  have eq : omitNames M r = r := List.filter_eq_self.mpr fun l hl => by
    simp [show l ∉ M from fun hu => apart _ hm ir _ hu hl]
  rw [eq] at hw
  have := hr r hm
  omega

theorem rows (run : Runs D s n) (hi : i ∈ m.X) (apart : ApartRows n.R i M) :
    i ∈ n.R.flatten → i ∈ m.R.flatten := by
  intro he
  obtain ⟨r,hr,ir⟩ := List.mem_flatten.mp he
  have eq : omitNames M r = r := List.filter_eq_self.mpr fun l hl => by
    simp [show l ∉ M from fun hu => apart _ hr ir _ hu hl]
  obtain ⟨v,red,act⟩ := h.reduction
  have im := act i (run.lin.rows i he) (h.marked_off hi).2
  rw [h.identity _ hi] at im
  have rm : r ∈ n.R.map (omitNames M) := List.mem_map.mpr ⟨_,hr,eq⟩
  exact List.mem_flatten.mpr ⟨_,red.shape.mem_iff.mpr (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨rm,decide_eq_true (run.wide _ hr)⟩)),
      List.mem_map.mpr ⟨_,ir,(Option.some.inj im).symm⟩⟩

theorem separate (run : Runs D s n) (hi : i ∈ m.X) (hj : j ∈ m.X)
    (ai : ApartRows n.R i M) (aj : ApartRows n.R j M)
    (off : ApartRows n.R i [j]) : ApartRows m.R i [j] := by
  intro r hr ir l hl jr
  rw [List.mem_singleton.mp hl] at jr
  obtain ⟨v,red,act⟩ := h.reduction
  obtain ⟨w',hw',rfl⟩ := List.mem_map.mp (red.shape.mem_iff.mp hr)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hw').1
  have back (p) (hp : p ∈ m.X) (ap : ApartRows n.R p M)
      (hm : p ∈ (omitNames M w).map v) : p ∈ w := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hx,no⟩ := mem_omit.mp hx
    have hu := run.lin.rows x (List.mem_flatten.mpr ⟨_,hw,hx⟩)
    exact h.anchored run.wide hp ap hu (act x hu no) ▸ hx
  exact off _ hw (back _ hi ai ir) _ List.mem_cons_self (back _ hj aj jr)

theorem used (run : Runs D s n) (hl : Live n.G n.o) (hb : bonus f n.G n.o = 0)
    (hi : i ∈ m.X) (apart : ApartRows n.R i M) (hd : 0 < n.d i) : 0 < m.d i := by
  rw [n.degree (List.mem_append_left _ (h.marked_off hi).1)] at hd
  rw [m.degree (List.mem_append_left _ hi)]
  by_cases hm : i ∈ n.R.flatten
  · have := List.count_pos_iff.mpr (h.rows run hi apart hm)
    omega
  rw [List.count_eq_zero.mpr hm,Nat.zero_add] at hd
  have none (A) (ha : A ∈ n.G) : blocked f A = false :=
    Bool.eq_false_iff.mpr fun he => by have := bonus.block ha he n.o;omega
  rw [h.prog]
  have := List.count_pos_iff.mpr (run.chain.keep hl h.action none h.output
    (List.count_pos_iff.mp hd) (List.mem_append_left _ (h.marked_off hi).1) (h.identity _ hi))
  omega

end InputTrace
end KnuthNet
