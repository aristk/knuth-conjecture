import KnuthConjecture.Network.Multi

set_option autoImplicit false

/-! # Matching an independently moving sign to a triangle of the projection -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {F : Int} {W : List Nat} {s : Sig} {c : Int} {w : Bits}

theorem _root_.KnuthChart.Presents.isolated (h : Presents τ ρ τ.Re w c) (hi : Inst37 ρ)
    (ht : i ∈ τ.Re) (he : Isolated τ i) : Isolated ρ i := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨j,k,hk⟩ := triangle_of_linked hi (h.real ▸ ht) hn
  have hr : Relates τ [i,j,k] := ⟨hk.nd,fun j e => h.real ▸ hk.real _ e,
    fun _ e => hk.direction (h.shift.mpr (generator _ e))⟩
  exact hr.not_isolated he

def TriangleMode (τ : State145) (i : Nat) (m : Mode) : Prop :=
  (Isolated τ i ∧ m = (0,[])) ∨
    ∃ j k, Relates τ [i,j,k] ∧ m = (signZ (triple τ i j k),[i,j,k])

theorem triangle_modes (hi : Inst37 τ) :
    ∃ modes : Nat → Mode, ∀ i ∈ τ.Re, TriangleMode τ i (modes i) := by
  classical
  have get (i) : ∃ m, i ∈ τ.Re → TriangleMode τ i m := by
    by_cases h : i ∈ τ.Re ∧ ¬Isolated τ i
    · obtain ⟨j,k,hk⟩ := triangle_of_linked hi h.1 h.2
      exact ⟨_,fun _ => .inr ⟨j,k,hk,rfl⟩⟩
    exact ⟨_,fun e => .inl ⟨Classical.byContradiction fun he => h ⟨e,he⟩,rfl⟩⟩
  exact ⟨fun i => Classical.choose (get i),fun i => Classical.choose_spec (get i)⟩

theorem TriangleMode.eval {m : Mode} (h : TriangleMode τ i m)
    (hr : Presents τ ρ τ.Re (xorDir τ.sign z) c) (hi : Inst37 ρ)
    (he : i ∈ τ.Re) {d : Int} (hd : Adjustment ρ i d) : rootSign m z = d := by
  rcases h with ⟨hc,rfl⟩ | ⟨j,k,hk,rfl⟩
  · rw [hd.1 (hr.isolated hi he hc)]
    simp [rootSign]
  have rel := hr.relates hk
  rw [hd.2 j k rel,triple,triple,rel.signs (base ρ) ((hr.points τ.x0).mpr (base τ))]
  change signZ (triple τ i j k) * signZ (parityOver [i,j,k] z) = _
  rw [show signBit ρ τ.x0 = xorDir (signBit τ τ.x0) z by
    funext l; simp [signBit,hr.signs,xorDir,Bool.xor_comm]]
  rw [(parityOver_boolLinear _).map_xor,signZ_xor]
  rfl

namespace ExactFamily
variable (h : ExactFamily σ τ t F W)
include h

theorem identity {modes : Nat → Mode} (hm : ∀ i ∈ τ.Re, TriangleMode τ i (modes i))
    (hz : Changes σ τ t z) :
    (3 * movedBias σ τ W z + spectrumAt (τ.Re.map modes) z) % 9 = 0 := by
  obtain ⟨ρ,hr⟩ := (Coordinates.real h.clean).present h.sub.inst
    (xorDir τ.sign z) (movedBias σ τ W z)
  have he : phi11 ρ = phi11 τ := by rw [hr.phi,phi11,h.clean.noAux];omega
  have hi := hr.clean (by have := h.residual.large; omega)
  obtain ⟨d,hd,eq⟩ := (h.aligned hz hr).balance
  rw [hr.real] at hd eq
  have hh (i) (e : i ∈ τ.Re) : rootSign (modes i) z = d i :=
    (hm i e).eval hr hi e (hd i e)
  simp only [spectrumAt,total,List.map_map,Function.comp_def]
  rw [List.map_congr_left hh]
  have := hr.constant
  omega

theorem match_at (hi : i ∈ W) :
    ∃ u j k, Relates τ [u,j,k] ∧ ∀ z, Changes σ τ t z → z i = parityOver [u,j,k] z := by
  obtain ⟨m,hm⟩ := triangle_modes h.clean
  obtain ⟨l,hl,e⟩ := match_sign (M := 9) (.inr rfl) (k := 3) (by decide)
    (Changes.zero h.linear) (fun _ x _ y => Changes.add h.linear x y) h.fixed.nd h.distinct hi
    σ.sign τ.x0 (L := τ.Re.map m) (offset σ τ W) (fun _ hz => h.identity hm hz)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  rcases hm _ hu with ⟨_,eq⟩ | ⟨j,k,hk,eq⟩
  · obtain ⟨z,hz,ho⟩ := h.distinct.1 i hi
    have := e z hz
    simp [eq,ho,parityOver] at this
  rw [eq] at e
  exact ⟨u,j,k,hk,e⟩

end ExactFamily

end KnuthNet
