import KnuthConjecture.Network.BranchSupport

set_option autoImplicit false

/-! # Price of assigning all primary positions of a branching column -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

def blockCost (n : Net) (I : Rows) (U Z : List Nat) : Int :=
  (places n.X I).length + ((privateInputs n.X n.R n.P I.flatten).length : Int) +
    (boundary Z I).length - excess n.L U 2

theorem SupportRows.price (hs : SupportRows n q I J) (run : Lin n.X n.Y n.R n.P)
    (hb : Basic n) (hm : Minor n.Y I J U Z) (hu : q ∈ U) :
    blockCost n I U Z ≤ allowance n.X I J n.P Z q 0 := by
  have sq := run.square.perm hs.perm
  have b := block_price hs.iso hu hm sq (hb.normal.perm hs.perm)
  rw [← (hs.perm.flatten.append_right n.P).count_eq] at b
  have ex : excess ((I ++ J).flatten ++ n.P) U 2 = excess n.L U 2 := by
    unfold excess Net.L
    simp only [(hs.perm.flatten.append_right n.P).count_eq]
  rw [ex] at b
  rw [hs.allowance_eq]
  unfold blockCost Net.d Net.L at *
  omega

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem block (hp : n.R.Perm (I ++ J)) (hs : Isolates n.Y I q)
    (hm : Minor n.Y I J U Z) (hu : q ∈ U) (pl : MeasuredPlan σ τ n.v (places n.X I) α d)
    (ass : Assigned τ.Dom n.v (places n.X I) I) :
    ∃ ρ T V S Q, Sub τ ρ ∧ Measured σ ρ n.v n.X n.Y n.R n.P T V S Q
      (blockCost n I U Z - α) (d + (boundary Z I).length) ∧ ∀ j ∈ U, Fixed ρ.Dom (n.port j) := by
  have hr := (Simplifies.refl h.fit.run.lin h.fit.run.holds).perm hp
  let e : Int := I.length + ((privateInputs n.X n.R n.P I.flatten).length : Int) - excess n.L U 2
  obtain ⟨ρ,T,V,S,Q,hh,hk,hf,_⟩ :=
    pl.apply ass hr.lin hr.holds h.fit.atoms hs hm hu (e := e) (by
      unfold e privateInputs excess Net.L
      simp only [(hp.flatten.append_right n.P).count_eq]
      omega)
  exact ⟨_,_,_,_,_,hh,(hk.perm hp.symm).mono (by unfold blockCost e; omega) (by simp),hf⟩

theorem positive_block (pack : Packed n) (hs : SupportRows n q I J) (hd : 3 ≤ n.d q)
    (hm : Minor n.Y I J U Z) (hu : q ∈ U)
    (cap : blockCost n I U Z = 0 → (boundary Z I).length ≤ 2) :
    0 < blockCost n I U Z := by
  apply Int.lt_of_not_ge
  intro low
  obtain ⟨X,hx,nd,hl,_⟩ := h.support hs hd
  have ha := h.fit.atoms.subset (show places n.X I ⊆ n.X from fun _ e => (places.mem.mp e).2)
  obtain ⟨τ,e,_,pl,hf,_⟩ := choose_singles h.fit.inst ha _ (base σ)
  obtain ⟨ρ,T,V,S,Q,hh,hk,_⟩ := h.block hs.perm hs.iso hm hu pl (.inl hf)
  apply h.no_multi_step pack (hk.mono (by split <;> omega) ?_)
    (fun _ e => (places.mem.mp (hx e)).2) nd hl (fun _ e => (hf _ (hx e)).restrict hh.dom)
  intro eq
  have := cap (by split at eq <;> omega)
  omega

theorem positive (pack : Packed n) (hs : SupportRows n q I J) (hd : 3 ≤ n.d q)
    (hm : Minor n.Y I J U Z) (hu : q ∈ U)
    (cap : allowance n.X I J n.P Z q 0 = 0 → (boundary Z I).length ≤ 2) :
    0 < allowance n.X I J n.P Z q 0 := by
  have hp := hs.price h.fit.run.lin h.basic hm hu
  by_cases le : 0 < allowance n.X I J n.P Z q 0
  · exact le
  have := h.positive_block pack hs hd hm hu (fun e => cap (by omega))
  omega

end MainCase
end KnuthNet
