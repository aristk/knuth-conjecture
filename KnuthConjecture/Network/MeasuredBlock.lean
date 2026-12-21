import KnuthConjecture.Network.MeasuredPlan

set_option autoImplicit false

/-! # Assigning an isolating block with prescribed primary phases -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

variable {W : List Nat}

theorem Measured.perm (h : Measured σ τ v X Y R P T Z S Q α d)
    (hp : R.Perm K) : Measured σ τ v X Y K P T Z S Q α d := by
  have he : cost X Y R P = cost X Y K P := charge_perm (hp.flatten.append_right P)
  exact ⟨h.toStep.perm hp,fun eq => h.bound (he ▸ eq)⟩

theorem MeasuredPlan.apply (h : MeasuredPlan σ τ v (places X I) α d)
    (ass : Assigned τ.Dom v (places X I) I)
    (hl : Lin X Y (I ++ J) P) (hv : Holds σ.Dom v (I ++ J))
    (ha : Atoms σ v X) (hs : Isolates Y I i) (hm : Minor Y I J U Z) (hi : i ∈ U)
    {e : Int} (hd : (I.length : Int) + (privateInputs X (I ++ J) P I.flatten).length ≤
      excess ((I ++ J).flatten ++ P) U 2 + e) :
    ∃ ρ T W S B, Sub τ ρ ∧ Measured σ ρ v X Y (I ++ J) P T W S B
      ((places X I).length + ((boundary Z I).length : Int) - I.length - α + e) (d + (boundary Z I).length) ∧
      ∀ j ∈ U, Fixed ρ.Dom (wire v j) := by
  obtain ⟨w,hg,_,hw,_,he⟩ := hl.prepare hv hm
  obtain ⟨hsplit,fee,priv,_⟩ := temp_split hl hm
  obtain ⟨_,_,_,step⟩ := h hsplit hw (ha.guess he) (fun i e => (places.mem.mp e).2)
    (fun i e => funext (he _ (places.mem.mp e).2))
  obtain ⟨ρ,T,W,S,Q,hk,hr,hf⟩ := step.many (measured_port J.length) (ha.guess he) hsplit (by simp [rest])
    (fun i e => boundary_mult hl.square.cols hs hm hi e _)
  have he' := ass.holds hg hl hm hr.dom hf
  obtain ⟨hfix,B,hb,hc⟩ := hl.restore_tail hv hm hg he' hk.toStep
  have temp_cost := (hl.temporary hm).2
  have price := hk.toll.price
  rw [priv] at hd
  refine ⟨_,_,_,_,_,hr,⟨⟨hb,hk.toll.mono ?_⟩,?_⟩,hfix⟩
  · unfold fees places
    omega
  intro eq hz
  refine (hk.bound ?_ hz).congr he
  unfold fees places at *
  omega

end KnuthNet
