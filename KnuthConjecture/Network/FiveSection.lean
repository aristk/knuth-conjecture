import KnuthConjecture.Network.MatchSign

set_option autoImplicit false

/-! # The five-term obstruction on a family of sections -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

theorem _root_.KnuthChart.Presents.relates {L : List Nat} {w : Bits} {c : Int}
    (hr : Presents τ ρ τ.Re w c) (he : Relates τ L) : Relates ρ L :=
  ⟨he.nd,fun i e => by rw [hr.real]; exact he.real i e,
    fun _ e => he.direction (hr.shift.mp (generator ρ e))⟩

structure FiveSection (σ τ : State145) (t : Sig) (F : Int) (W : List Nat) : Prop
    extends Family σ τ t F where
  fixed : Frozen σ τ W
  many : 3 ≤ W.length
  four : τ.Fp.length = 4
  five : τ.Re.length = 5
  relation : Relates τ τ.Re

variable {F : Int} {W : List Nat} {s : Sig} {c : Int} {w : Bits}

namespace FiveSection
variable (h : FiveSection σ τ t F W)
include h

theorem price : phi11 τ = 14 := by
  rw [phi11,h.clean.noAux,h.four,h.five]
  rfl

theorem variation (hz : Changes σ τ t z) :
    movedBias σ τ W z % 3 =
      (signZ (parityOver τ.Re (signBit τ τ.x0)) * signZ (parityOver τ.Re z)) % 3 := by
  obtain ⟨ρ,hr⟩ := (Coordinates.real h.clean).present h.sub.inst
    (xorDir τ.sign z) (movedBias σ τ W z)
  have he : phi11 ρ = 14 := by rw [hr.phi,h.four,h.five];rfl
  have hi := hr.clean (by omega)
  obtain ⟨m,hm,hc⟩ := h.inputs h.fixed hz.1 hz.2.1 hz.2.2 hr
  have := h.residual.gain
  have rel := hr.relates h.relation
  have eq := hm.five_bias hi (hr.rank.trans h.four) (hr.real ▸ h.five)
    (by rw [hr.real];exact rel) (by omega)
  have ph : parityOver ρ.Re (signBit ρ ρ.x0) =
      xor (parityOver τ.Re (signBit τ τ.x0)) (parityOver τ.Re z) := by
    rw [hr.real,rel.signs (base ρ) ((hr.points τ.x0).mpr (base τ))]
    rw [show signBit ρ τ.x0 = xorDir (signBit τ τ.x0) z by
      funext i; simp [signBit,hr.signs,xorDir,Bool.xor_comm]]
    exact (parityOver_boolLinear _).map_xor _ _
  rw [ph,signZ_xor] at eq
  exact hr.constant.symm.trans eq

theorem last (hz : Changes σ τ t z) (hw : ∀ i ∈ W, z i = false) :
    parityOver τ.Re z = false := by
  have e := h.variation hz
  have f := h.variation (Changes.zero h.linear)
  have eq : movedBias σ τ W z = movedBias σ τ W (fun _ => false) := by
    unfold movedBias
    congr 2
    exact List.map_congr_left fun j hj => by simp [term,signBit,xorDir,hw j hj]
  rw [par_zero (r := τ.Re) (fun _ _ => rfl)] at f
  rw [eq,f] at e
  cases a : parityOver τ.Re z
  · rfl
  rw [a] at e
  revert e
  cases parityOver τ.Re (signBit τ τ.x0) <;> decide

theorem collision : ¬DistinctOn (Changes σ τ t) W := by
  intro hd
  let L : List Mode := [(-signZ (parityOver τ.Re (signBit τ τ.x0)),τ.Re)]
  have he (i) (hi : i ∈ W) : ∀ z, Changes σ τ t z → z i = parityOver τ.Re z := by
    obtain ⟨m,e,hm⟩ := match_sign (M := 3) (.inl rfl) (k := 1) (by decide)
      (Changes.zero h.linear) (fun _ x _ y => Changes.add h.linear x y) h.fixed.nd hd hi
      σ.sign τ.x0 (L := L) (offset σ τ W) (by
        intro z hz
        have := h.variation hz
        change (1 * (_ + _) + (-signZ _ * signZ _ + 0)) % 3 = 0
        rw [Int.one_mul,Int.neg_mul]
        change (movedBias σ τ W z + (-(signZ (parityOver τ.Re (signBit τ τ.x0)) *
          signZ (parityOver τ.Re z)) + 0)) % 3 = 0
        omega)
    rw [List.mem_singleton.mp e] at hm
    exact hm
  obtain ⟨i,j,B,eq⟩ : ∃ i j B, W = i :: j :: B := by
    have := h.many
    match W with
    | i :: j :: B => exact ⟨i,j,B,rfl⟩
    | [] | [_] => simp at this
  have hin : i ∈ W := by simp [eq]
  have hjn : j ∈ W := by simp [eq]
  have ne : i ≠ j := by
    have nd := h.fixed.nd
    rw [eq] at nd
    exact fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  obtain ⟨z,hz,ho⟩ := hd.2 _ hin _ hjn ne
  exact ho ((he i hin z hz).trans (he j hjn z hz).symm)

end FiveSection
end KnuthNet
