import KnuthConjecture.Network.TrioReach

set_option autoImplicit false

/-! # Each pair in a ternary sum has an exact comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


open RowPair

namespace Trio
variable (h : Trio σ n a q i j u r)
include h

theorem pair : PairAt σ (xor11 (a i) (a j)) (a i) (a j) :=
  ⟨h.real,h.swap.real,fun _ _ => rfl⟩

theorem slice (hp : p ∈ σ.Fp) (ho : xor11 (a i) (a j) (σ.dir p) = true)
    (hc : cost11 σ (xor11 (a i) (a j)) p b ≤ 6) :
    ∃ k m, TrioProject σ (side σ a i j p b) n a q i j u r k m := by
  have hs : Sub σ (side σ a i j p b) :=
    X11.netCutSub h.fit.inst (boolLinear_pair114 _ _) hp ho b
  have clash := ((h.reads _ h.left).2.restrict hs.dom).trans
    ((same_of_col hs.inst (h.pair.equal hp ho)).trans ((h.reads _ h.right).2.restrict hs.dom).symm)
  exact h.project hs clash (varies_large hs.inst (by
    have := h.big;change phi11 σ - phi11 (side σ a i j p b) ≤ 6 at hc;omega))

theorem no_and (hp : p ∈ σ.Fp) (ho : xor11 (a i) (a j) (σ.dir p) = true)
    (hc : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6) : ¬AndInput n i := by
  rintro ⟨A,ha,hx,hr⟩
  obtain ⟨_,_,_,rep⟩ := h.repeated h.left h.twice ha hx hr
  exact rep.no_four (h.pair.four_at h.inst hp ho hc)

theorem low (hp : p ∈ σ.Fp) (ho : xor11 (a i) (a j) (σ.dir p) = true) :
    ∃ b, cost11 σ (xor11 (a i) (a j)) p b ≤ 4 := by
  apply Classical.byContradiction
  intro hn
  have six (b) : cost11 σ (xor11 (a i) (a j)) p b = 6 := by
    have low (c) := Int.lt_of_not_ge (show ¬cost11 σ (xor11 (a i) (a j)) p c ≤ 4
      from fun e => hn ⟨_,e⟩)
    have := low b
    have := low (!b)
    have := cost_even11 σ (xor11 (a i) (a j)) p b
    have := cost_even11 σ (xor11 (a i) (a j)) p (!b)
    have := cost_avg11 h.fit.inst (xor11 (a i) (a j)) hp b
    omega
  have swap : xor11 (a j) (a i) = xor11 (a i) (a j) := by funext x;exact Bool.xor_comm _ _
  have nj := h.swap.no_and hp (by rw [swap];exact ho) (by rw [swap];exact six)
  have pay (b) : ∃ m, Fit (side σ a i j p b) m ∧ (m.price : Int) + 3 ≤ phi11 (side σ a i j p b) := by
    obtain ⟨_,_,proj⟩ := h.slice hp ho (Int.le_of_eq (six b))
    have := h.price
    have := proj.fee
    have : phi11 σ - phi11 (side σ a i j p b) = 6 := six b
    exact ⟨_,proj.after,by omega⟩
  obtain ⟨b,free⟩ := h.free_phase h.left h.right hp ho six pay
  obtain ⟨_,_,proj⟩ := h.slice hp ho (Int.le_of_eq (six b))
  apply proj.impossible (Nat.le_of_eq (cut_dim11 _ hp b)) (Int.le_of_eq (six b))
    (h.no_and hp ho six) nj
  unfold FreeAt
  rw [proj.inputs,proj.val]
  intro x hx
  obtain ⟨y,hy,eq,ne,rest⟩ := free _ hx
  refine ⟨_,hy,eq,?_,ne⟩
  intro l hl
  have nd := h.fit.run.lin.inputs
  obtain ⟨ni,hl⟩ := (nd.erase j).mem_erase_iff.mp hl
  obtain ⟨nj,hl⟩ := nd.mem_erase_iff.mp hl
  exact rest _ hl ni nj

theorem comparison : ∃ τ p b, KnuthChart.Comparison σ τ (a i) (a j) p b ∨
    KnuthChart.Comparison σ τ (a j) (a i) p b := by
  obtain ⟨p,hp,diff⟩ := h.fit.inst.distinct _ (h.reads _ h.left).1 _ (h.reads _ h.right).1 h.ne
  have odd : xor11 (a i) (a j) (σ.dir p) = true := bne_iff_ne.mpr diff
  obtain ⟨b,hb⟩ := h.low hp odd
  obtain ⟨_,_,proj⟩ := h.slice (b := b) hp odd (by omega)
  obtain ⟨hc,fee⟩ := proj.clean (Nat.le_of_eq (cut_dim11 _ hp b)) hb
  let τ := side σ a i j p b
  have pr : phi11 τ = phi11 σ - 4 := by
    change phi11 σ - phi11 τ = 4 at fee;omega
  have face := Face.cut h.inst h.free (boolLinear_pair114 (a i) (a j)) hp odd hc
  refine ⟨τ,p,b,?_⟩
  by_cases hj : a j ∈ τ.Re
  · right
    have swap : xor11 (a j) (a i) = xor11 (a i) (a j) := by funext x;exact Bool.xor_comm _ _
    refine ⟨by rw [swap];exact face,h.pair.right,h.pair.left,hp,diff.symm,by rw [swap],pr,?_⟩
    intro hi
    exact h.ne ((same_of_col face.sub.inst (h.pair.equal hp odd)).name
      face.sub.inst (hc.normal.realSub _ hi) (hc.normal.realSub _ hj))
  exact .inl ⟨face,h.pair.left,h.pair.right,hp,diff,rfl,pr,hj⟩

end Trio
#print axioms Trio.comparison
end KnuthNet
