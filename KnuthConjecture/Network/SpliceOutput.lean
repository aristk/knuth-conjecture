import KnuthConjecture.Network.SpliceRegion

set_option autoImplicit false

/-! # The two observable outputs at a repeated primary -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

theorem Obstructed.long (h : Obstructed σ n a) : 4 < σ.Re.length := by
  have := h.read_count
  have := h.span.length
  have := h.big
  rw [phi11,h.inst.noAux] at this
  omega

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem result (hs : StartFeed n f q i c) (hv : σ.Dom v) (hz : σ.Dom z)
    (he : ∀ l ∈ σ.Re, l ∉ [u,a i,a j,a q] → v l = z l)
    (ht : n.v v t.dst = n.v z t.dst)
    (hg : n.v v g.dst = n.v z g.dst ∨ absorbed n f g i j) :
    target σ v = target σ z := by
  let P l := inside f q i j l ∨ (l = g.dst ∧ absorbed n f g i j)
  have no (l) (hl : l ∈ n.U) : l ≠ g.dst :=
    fun e => h.fit.run.chain.sep hl (mem_ids.mpr ⟨_,h.gate,e.symm⟩)
  have out := h.second_use hs
  have tail (ha : absorbed n f g i j) :
      g.dst ≠ n.o ∧ ∀ C ∈ n.G, C.reads g.dst → P C.dst := by
    obtain ⟨A,ha,hr,he⟩ := ha
    have sole := sole_of_count ha hr h.single
    refine ⟨sole.out,fun C hc cr => ?_⟩
    rw [sole.only _ hc cr]
    exact .inl (.inr he)
  have external (C) (nc : ¬P C.dst) (e : C = g) : n.v v C.dst = n.v z C.dst := by
    subst C
    exact hg.resolve_right (fun ha => nc (.inr ⟨rfl,ha⟩))
  apply h.fit.run.observe P _ hv hz
  · exact fun _ hl hn => h.exterior hv hz he _ hl (fun e => hn (.inl e))
  · intro C hc nc l cl pl
    rcases pl with (rfl | ei | ej) | ⟨rfl,ha⟩
    · exact external C nc (Classical.byContradiction fun ne => nc
        (.inl (.inr (.inl (out.2.1 C hc cl ne)))))
    · rcases h.left_input hc cl ei with e | e | e
      · exact external C nc e
      · exact e ▸ ht
      exact (nc (.inl (.inr (.inl e)))).elim
    · rcases h.swap.left_input hc cl ej with e | e | e
      · exact external C nc e
      · exact e ▸ ht
      exact (nc (.inl (.inr (.inr e)))).elim
    exact (nc ((tail ha).2 _ hc cl)).elim
  · rintro ((e | ei | ej) | ⟨e,ha⟩)
    · exact out.1 e.symm
    · exact h.out ei rfl
    · exact h.swap.out ej rfl
    exact (tail ha).1 e.symm
  intro L hl l he pl r hr
  exact .inl (h.within_rows hs L hl l he (pl.resolve_right
    (fun e => no _ (h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,hl,he⟩)) e.1)) r hr)

end Splice

/-- All eight choices in a fiber where the majority of the three signs is visible. -/
structure MajorityCube (σ : State145) (u i j q : Nat) (w : Bool → Bool → Bool → Bits) : Prop where
  dom : ∀ a b c, σ.Dom (w a b c)
  left : ∀ a b c, signBit σ (w a b c) i = a
  right : ∀ a b c, signBit σ (w a b c) j = b
  third : ∀ a b c, signBit σ (w a b c) q = c
  same : ∀ a b c d e f, ∀ l ∈ σ.Re, l ∉ [u,i,j,q] → w a b c l = w d e f l
  visible : ∀ a b c d e f, target σ (w a b c) = target σ (w d e f) → major a b c = major d e f

theorem cube_of_four (h : IndependentFour σ u i j q) (hi : Inst37 σ) (hl : 4 < σ.Re.length) :
    ∃ w, MajorityCube σ u i j q w := by
  obtain ⟨v,hv,see⟩ := h.sensitive hi hl
  have pick := h.choose hi hv
  let w a b c := Classical.choose (pick a b c)
  have hw a b c := Classical.choose_spec (pick a b c)
  refine ⟨w,fun a b c => (hw a b c).1,fun a b c => (hw a b c).2.1,
    fun a b c => (hw a b c).2.2.1,fun a b c => (hw a b c).2.2.2.1,?_,?_⟩
  · intro a b c d e f l hl nl
    exact ((hw a b c).2.2.2.2 _ hl nl).trans ((hw d e f).2.2.2.2 _ hl nl).symm
  intro a b c d e f he
  obtain ⟨hx,ex,ey,ez,rx⟩ := hw a b c
  obtain ⟨hy,eu,ev,ew,ry⟩ := hw d e f
  simpa only [sides,ex,ey,ez,eu,ev,ew] using see _ _ hx hy rx ry he

end KnuthNet
