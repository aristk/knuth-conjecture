import KnuthConjecture.Network.MeasuredJoint

set_option autoImplicit false

/-! # Choosing a matched triple disjoint from two exceptional classes -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : List Nat} {F : Int}

theorem _root_.KnuthChart.Frozen.real (h : Frozen σ τ W) (hi : i ∈ W) :
    i ∈ σ.Re ∧ Fixed τ.Dom (coord i) :=
  ⟨h.sub hi,(h.mem i (h.sub hi)).mp hi⟩

theorem avoid_two {B : Nat → Nat → Prop} (hn : W.Nodup) (hl : 3 ≤ W.length)
    (hd : D.length ≤ 2) (one : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ p, B i p → B j p → False) :
    ∃ i ∈ W, ∀ p ∈ D, ¬B i p := by
  apply Classical.byContradiction
  intro no
  have bad (i) (hi : i ∈ W) : ∃ p ∈ D, B i p := by
    apply Classical.byContradiction
    exact fun h => no ⟨i,hi,fun p hp e => h ⟨p,hp,e⟩⟩
  obtain ⟨i,hi,_,_⟩ := third_of_large hn hl 0 0
  obtain ⟨j,hj,ji,_⟩ := third_of_large hn hl i i
  obtain ⟨k,hk,ki,kj⟩ := third_of_large hn hl i j
  obtain ⟨p,hp,ep⟩ := bad i hi
  obtain ⟨q,hq,eq⟩ := bad j hj
  obtain ⟨u,hu,eu⟩ := bad k hk
  have pq : p ≠ q := fun e => one i hi j hj ji.symm p ep (e ▸ eq)
  have pu : p ≠ u := fun e => one i hi k hk ki.symm p ep (e ▸ eu)
  have qu : q ≠ u := fun e => one j hj k hk kj.symm q eq (e ▸ eu)
  have h := nodup_length_le145 [p,q,u] D (by simp [pq,pu,qu]) (by simp [hp,hq,hu])
  simp only [List.length_cons,List.length_nil] at h
  omega

namespace Multi
variable (h : Multi σ τ t F W)
include h

theorem old : τ.Re ⊆ σ.Re :=
  fun _ hl => real_of_mem h.inst (h.trail.subset (h.clean.normal.realSub _ hl))

theorem seat (sh : Shadow σ τ n a m d f) (fee : phi11 τ = (m.price : Int) + 6) (hi : i ∈ W) :
    ∃ u l r, Mounted τ m d u l r ∧ Matched σ τ t i [u,d l,d r] := by
  obtain ⟨u,j,k,hr,hf⟩ := h.toExact.match_at hi
  exact sh.matched fee h.rank (.inl h.large) (t := t) (u := u) (i := j) (j := k) ⟨hr,hf⟩

theorem avoids (sh : Shadow σ τ n a m d f) (fee : phi11 τ = (m.price : Int) + 6)
    (hd : D.length ≤ 2) :
    ∃ q ∈ W, ∃ u i j, Mounted τ m d u i j ∧ Matched σ τ t q [u,d i,d j] ∧
      ∀ p ∈ [u,d i,d j], p ∉ D := by
  let B := fun q p => ∃ u i j, Mounted τ m d u i j ∧ Matched σ τ t q [u,d i,d j] ∧
      p ∈ [u,d i,d j]
  have one : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ p, B i p → B j p → False := by
    rintro i hi j hj ne p ⟨_,_,_,ha,hb,hp⟩ ⟨_,_,_,_,hc,hq⟩
    exact h.disjoint hi hj ne hb hc ha.direct hp hq
  obtain ⟨q,hq,away⟩ := avoid_two h.fixed.nd h.many hd one
  obtain ⟨u,i,j,hm,hr⟩ := h.seat sh fee hq
  exact ⟨_,hq,_,_,_,hm,hr,fun p hp e => away p e ⟨_,_,_,hm,hr,hp⟩⟩

theorem exterior (sh : Shadow σ τ n a m d f) (fee : phi11 τ = (m.price : Int) + 6)
    (hd : D.length ≤ 2) (hq : q ∈ W) (hm : Mounted τ m d u i j)
    (hr : Matched σ τ t q [u,d i,d j]) :
    ∃ p ∈ τ.Re, p ∉ [u,d i,d j] ∧ p ∉ D := by
  obtain ⟨v,hv,ne,_⟩ := third_of_large h.fixed.nd h.many q q
  obtain ⟨w,l,r,ht,hs⟩ := h.seat sh fee hv
  have ex : ∃ p ∈ [w,d l,d r], p ∉ D := by
    apply Classical.byContradiction
    intro no
    have := nodup_length_le145 _ D hs.rel.nd (fun p hp =>
      Classical.byContradiction (fun e => no ⟨p,hp,e⟩))
    simp only [List.length_cons,List.length_nil] at this
    omega
  obtain ⟨p,hp,he⟩ := ex
  exact ⟨_,hs.rel.real _ hp,fun e => h.disjoint hq hv ne.symm hr hs hm.direct e hp,he⟩

end Multi

end KnuthNet
