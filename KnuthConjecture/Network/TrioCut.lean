import KnuthConjecture.Network.TrioPlane

set_option autoImplicit false

/-! # Fix the third sign after identifying two signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure TrioCut (σ τ ρ : State145) (n : Net) (a : Nat → Nat) (q i j u : Nat) (r : Row)
    (t : Sig) (b : Bool) : Prop extends TrioPlane σ τ n a q i j u r t b where
  clean : Inst37 ρ
  cut : SignCut τ ρ (a u) (triple τ (a i) (a j) (a u))
  same : Same ρ.Dom (coord (a i)) (coord (a j))
  output : ∀ x, ρ.Dom x → target ρ x = target τ x
  real_all : ∀ l, l ∈ ρ.Re ↔ l ∈ τ.Re ∧ l ≠ a j ∧ l ≠ a u
  fee : phi11 ρ = phi11 σ - 8
  rank : ρ.Fp.length + 2 = σ.Fp.length
  constant : bias ρ % 3 = (bias σ + signZ (triple τ (a i) (a j) (a u))) % 3

namespace TrioPlane
variable (h : TrioPlane σ τ n a q i j u r t b)
include h


theorem domain {μ : State145} {d : Bool} (cmp : KnuthChart.Comparison σ μ (a i) (a j) p d)
    (hs : SignCut μ ρ (a u) (triple τ (a i) (a j) (a u))) :
    SignCut τ ρ (a u) (triple τ (a i) (a j) (a u)) := by
  have hu := (cmp.real _).mpr ⟨h.rotate.swap.real,h.swap.rotate.ne.symm⟩
  have eq (x) : signBit μ x (a u) = signBit τ x (a u) := by
    simp [signBit,xorDir,cmp.signs hu h.rotate.ne.symm,
      h.face.signs _ h.rotate.swap.member]
  intro x
  rw [hs,eq,and_congr_left_iff]
  intro he
  constructor
  · intro hm
    have hz := difference_direction (h.face.sub.dom _ (base τ)) (cmp.sub.dom _ hm)
    have hh := h.dir hz
    have eq1 := h.phase (base τ)
    rw [← he,h.rotate.swap.sign] at eq1
    have eq2 := cmp.equal hm
    have hh' : xor (xorDir τ.x0 x (a i)) (xorDir τ.x0 x (a j)) =
        xor (xorDir τ.x0 x (a u)) false := by
      change xor (xor (τ.x0 (a i)) (x (a i))) (xor (τ.x0 (a j)) (x (a j))) = _
      have hxy : xor (signBit σ τ.x0 (a i)) (signBit σ τ.x0 (a j)) =
          xor (signBit σ τ.x0 (a u)) (signBit σ x (a u)) := eq1
      have dd (v) : xor (signBit σ τ.x0 v) (signBit σ x v) = xor (τ.x0 v) (x v) := by
        unfold signBit xorDir
        rw [xor_exchange,Bool.xor_self,Bool.false_xor]
      simp only [xorDir,Bool.xor_false,← dd]
      rw [xor_exchange,hxy,eq2,Bool.xor_self,Bool.xor_false]
    have e := Bool.xor_right_inj.mp (hh.symm.trans hh')
    rw [h.face.linear.map_xor,((h.face.dom _).mp (base τ)).2] at e
    exact (h.face.dom _).mpr ⟨cmp.sub.dom _ hm,(bxor_false145 e).symm⟩
  intro ht
  apply (cmp.dom _).mpr
  refine ⟨h.face.sub.dom _ ht,?_⟩
  have eq1 := h.phase ht
  rw [← he,h.rotate.swap.sign,Bool.xor_self] at eq1
  cases e : xor11 (a i) (a j) x <;> cases d <;> first | rfl | exact
    (cmp.opp e (bxor_false145 eq1)).elim


theorem finish {μ : State145} {d : Bool} (cmp : KnuthChart.Comparison σ μ (a i) (a j) p d) :
    ∃ ρ, TrioCut σ τ ρ n a q i j u r t b := by
  let c := triple τ (a i) (a j) (a u)
  have hu := (cmp.real _).mpr ⟨h.rotate.swap.real,h.swap.rotate.ne.symm⟩
  obtain ⟨k,hk,ho⟩ := cmp.clean.normal.nonzero _ (cmp.clean.normal.realSub _ hu)
  let e := xor (μ.sign (a u)) c
  have he : xor (μ.sign (a u)) e = c := by simp [e]
  have hc := (h.isolated cmp).primary cmp.clean hu (by have := cmp.price;have := h.big;omega) hk ho e
  have sub := X11.netCutSub (inst11_of_inst37 cmp.clean)
    (l := input11 (a u)) (coordinateEvaluation_boolLinear _) hk ho e
  have hs := hc.cut
  rw [he] at hs
  have cut := h.domain cmp hs
  have hd := hc.rank
  have hr := cmp.rank
  have hp := cmp.price
  have hp' := hc.price
  refine ⟨_,h,hc.clean,cut,cmp.same.restrict sub.dom,?_,?_,by omega,by omega,?_⟩
  · intro x hx
    refine (sub.inst.pre.output hx).symm.trans (Eq.trans ?_ (h.face.sub.inst.pre.output (cut.sub _ hx)))
    exact (sub.target _ hx).trans ((cmp.sub.target _ (sub.dom _ hx)).trans
      (h.face.sub.target _ (cut.sub _ hx)).symm)
  · intro l
    rw [hc.real,cmp.real,h.face.perm.mem_iff,and_assoc]
  have eq := primary_bias (inst11_of_inst37 cmp.clean) hu hk ho e
  rw [he] at eq
  have := cmp.constant
  change _ = (bias σ + signZ c) % 3
  omega

theorem choose : ∃ ρ, TrioCut σ τ ρ n a q i j u r t b ∨
    TrioCut σ τ ρ n a q j i u r t b := by
  obtain ⟨μ,p,d,cmp|cmp⟩ := h.comparison
  · obtain ⟨_,e⟩ := h.finish cmp
    exact ⟨_,.inl e⟩
  obtain ⟨_,e⟩ := h.swap.finish cmp
  exact ⟨_,.inr e⟩

end TrioPlane
end KnuthNet
