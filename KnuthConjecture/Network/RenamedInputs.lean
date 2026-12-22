import KnuthConjecture.Network.FreeReachNetwork

set_option autoImplicit false

/-! # Degrees, liveness and changes after renaming an input -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


theorem replaceName.total (ne : i ≠ j) (L : List Nat) :
    (L.map (replaceName i j)).count i = L.count i + L.count j := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,List.count_cons,ih]
    simp only [beq_iff_eq,replaceName]
    split <;> grind

namespace Identified
variable (h : Identified n m i j)
include h

theorem uses (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j) : m.d i = n.d i + n.d j := by
  have mi : i ∈ m.X := h.inputs.symm ▸ (List.mem_erase_of_ne ne).mpr hi
  rw [n.degree (List.mem_append_left _ hi),n.degree (List.mem_append_left _ hj),
    m.degree (List.mem_append_left _ mi),h.rows,flat_map_names,h.refs_eq,
    replaceName.total ne,replaceName.total ne]
  omega

theorem live (hr : Runs D s n) (hl : Live n.G n.o) (hj : j ∈ n.X) :
    Live m.G m.o := by
  intro B hb
  rw [h.gates] at hb
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hb
  have ne : A.dst ≠ j := fun e => hr.chain.sep (List.mem_append_left _ hj) (mem_ids.mpr ⟨_,ha,e⟩)
  rw [h.refs_eq]
  exact List.mem_map.mpr ⟨_,hl _ ha,ite_eq_right ne⟩

theorem linear (hi : ∀ g ∈ n.G, g.reads q → g.conj = false)
    (hj : q = i → ∀ g ∈ n.G, g.reads j → g.conj = false) :
    ∀ g ∈ m.G, g.reads q → g.conj = false := by
  intro g hg
  rw [h.gates] at hg
  obtain ⟨g,old,rfl⟩ := List.mem_map.mp hg
  intro hr
  have eq (l) (hl : g.reads l) (he : q = replaceName i j l) : g.conj = false := by
    unfold replaceName at he
    split at he
    · exact hj he _ old (by rename_i hh;exact hh ▸ hl)
    exact hi _ old (he.symm ▸ hl)
  exact hr.elim (eq _ (.inl rfl)) (eq _ (.inr rfl))

theorem sees (hs : Same D (n.port j) (n.port i)) (hx : D x) (hy : D y)
    (hit : KnuthNet.sees n.G n.v x y) : KnuthNet.sees m.G m.v x y := by
  obtain ⟨A,ha,hc,u,hu,ne⟩ := hit
  rw [h.gates,h.values]
  refine ⟨_,List.mem_map_of_mem ha,hc,replaceName i j u,?_,?_⟩
  · rcases hu with rfl | rfl
    · exact .inl rfl
    exact .inr rfl
  unfold replaceName
  split
  · subst u;exact fun e => ne (hs.agree hx hy e)
  exact ne

theorem normal (hr : Runs D s n) (hn : Normal n.Y n.R n.P)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (sep : ∀ r ∈ n.R, i ∈ r → j ∉ r) :
    Normal m.Y m.R m.P := by
  have counts (e) (he : e ∈ m.Y) :
      m.R.flatten.count e = n.R.flatten.count e ∧ m.d e = n.d e := by
    have old : e ∈ n.Y := h.aux ▸ he
    have ni := (hr.lin.sep hi old).symm
    have nj := (hr.lin.sep hj old).symm
    rw [n.degree (List.mem_append_right _ old),m.degree (List.mem_append_right _ he),
      h.rows,flat_map_names,h.refs_eq,replaceName.count ni nj,replaceName.count ni nj]
    exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro l hl
    rw [h.rows] at hl
    obtain ⟨r,rr,rfl⟩ := List.mem_map.mp hl
    apply nodup_map_on_gen145 _ _ (hn.distinct _ rr)
    intro k hk t ht eq
    unfold replaceName at eq
    have := sep _ rr
    split at eq <;> split at eq <;> grind
  · intro l hl
    rw [h.rows] at hl
    obtain ⟨r,rr,rfl⟩ := List.mem_map.mp hl
    rw [List.length_map];exact hn.wide _ rr
  · intro e he
    change 2 ≤ m.d e
    rw [(counts e he).2]
    exact hn.paid e (h.aux ▸ he)
  · intro e he hv
    change 3 ≤ m.d e
    rw [(counts e he).2]
    rw [(counts e he).1] at hv
    exact hn.branch e (h.aux ▸ he) hv

end Identified
end KnuthNet
