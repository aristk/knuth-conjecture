import KnuthConjecture.Network.AcrossQuartet

set_option autoImplicit false

/-! # Pushing the two-output test through the comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

def difference (a : Nat → Nat) (i j : Nat) (b : Bool) : Sig :=
  fun v => xor b (xor11 (a i) (a j) v)

abbrev SignalCode := Bool → Bool → CodeBit

def encodes (σ : State145) (n : Net) (a : Nat → Nat) (i j : Nat) (b : Bool)
    (u x y z : Nat) (g : Box) (F : SignalCode) : Prop :=
  Same σ.Dom (n.port g.dst) (fun v =>
    F (difference a i j b v) (signBit σ v u) (signBit σ v x) (signBit σ v y) (signBit σ v z))

def onCube (F : SignalCode) (d s : Bool) : CodeBit :=
  fun i j q => F d (fourth s i j q) i j q

def TestsBoth (F G : SignalCode) : Prop :=
  Distinguishes true (onCube F false true) (onCube G false true) ∧
  ∃ s, Distinguishes s (onCube F true s) (onCube G true s)


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem enough (out : TwoOutputs k a W A B) (hv : σ.Dom v) (hw : σ.Dom v')
    (hd : difference a i j b v = difference a i j b v')
    (same : ∀ l ∈ τ.Re, l ∉ W → v l = v' l)
    (ha : n.v v A.dst = n.v v' A.dst) (hb : n.v v B.dst = n.v v' B.dst) :
    target σ v = target σ v' := by
  obtain ⟨P,rows,no,mem,step⟩ := out
  have eq : xor11 (a i) (a j) v = xor11 (a i) (a j) v' := by
    cases b <;> simpa [difference] using hd
  refine h.observe P rows no hv hw eq (fun l hl pl =>
    same _ (h.eq.read_real (List.mem_map_of_mem hl)) (fun e => pl (mem _ hl e))) ?_
  intro C hc nc l cl pl
  rcases step C hc nc l cl pl with rfl | rfl
  · exact ha
  exact hb

theorem six_real : 5 < τ.Re.length := by
  have := h.eq.read_count
  have := h.eq.span.length
  have hh := h.smaller.big
  rw [phi11,h.cmp.clean.noAux] at hh
  rcases h.smaller.range with ⟨hp,_⟩ | ⟨_,hl,_⟩
  · rw [phi11,h.cmp.clean.noAux] at hp
    omega
  omega

theorem trial (hf : IndependentFour τ u x y z') (ne : a i ∉ [u,x,y,z'])
    (d : Bool) (l r s t e g : Bool) :
    let S := if d then KnuthChart.Comparison.reversed σ p u x y z' else true
    ∃ v w, σ.Dom v ∧ σ.Dom w ∧ difference a i j b v = d ∧ difference a i j b w = d ∧
      (∀ L ∈ τ.Re, L ∉ [u,x,y,z'] → v L = w L) ∧
      signBit σ v x = l ∧ signBit σ v y = r ∧ signBit σ v z' = s ∧
      signBit σ v u = fourth S l r s ∧
      signBit σ w x = t ∧ signBit σ w y = e ∧ signBit σ w z' = g ∧
      signBit σ w u = fourth S t e g ∧
      (target σ v = target σ w → fourSum S l r s = fourSum S t e g) := by
  cases d
  · obtain ⟨v,w,hv,hw,rest,vi,vj,vq,wi,wj,wq,see⟩ :=
      hf.realize h.cmp.clean h.smaller.long l r s t e g
    obtain ⟨W,perm⟩ := hf.group
    have same (a') (ha : a' ∈ [u,x,y,z']) (v) : signBit σ v a' = signBit τ v a' := by
      have hh := h.cmp.signs (perm.mem_iff.mpr (show a' ∈ u::x::y::z'::W by
        simp at ha ⊢;grind)) (fun e => ne (e ▸ ha))
      simp [signBit,xorDir,hh]
    have eq (a') (ha : τ.Dom a') : difference a i j b a' = false := by
      simp [difference,((h.cmp.dom _).mp ha).2]
    refine ⟨v,w,h.cmp.sub.dom _ hv,h.cmp.sub.dom _ hw,eq v hv,eq w hw,rest,?_⟩
    simp only [same _ (by simp : x ∈ [u,x,y,z']),same _ (by simp : y ∈ [u,x,y,z']),
      same _ (by simp : z' ∈ [u,x,y,z']),same _ (by simp : u ∈ [u,x,y,z']),
      hf.fourth_eq hv,hf.fourth_eq hw,vi,vj,vq,wi,wj,wq]
    simp only [Bool.false_eq_true,ite_false,true_and]
    exact fun eq => see ((sub_target h.fit.inst h.cmp.sub).agree hv hw eq)
  obtain ⟨v,w,hv,hw,ev,ew,rest⟩ := h.cmp.on_other_side hf ne h.six_real l r s t e g
  exact ⟨v,w,hv,hw,by simp [difference,ev],by simp [difference,ew],rest⟩

theorem tests {F G : SignalCode} (hf : IndependentFour τ u x y z') (ne : a i ∉ [u,x,y,z'])
    (out : TwoOutputs k a [u,x,y,z'] A B)
    (ha : encodes σ n a i j b u x y z' A F)
    (hb : encodes σ n a i j b u x y z' B G) : TestsBoth F G := by
  have all (d : Bool) :
      let s := if d then KnuthChart.Comparison.reversed σ p u x y z' else true
      Distinguishes s (onCube F d s) (onCube G d s) := by
    intro s l r c t e g eq1 eq2
    obtain ⟨v,w,hv,hw,dv,dw,rest,vi,vj,vq,vu,wi,wj,wq,wu,see⟩ :=
      h.trial hf ne d l r c t e g
    apply see
    apply h.enough out hv hw (dv.trans dw.symm) rest
    · apply ha.agree hv hw
      rw [dv,dw,vi,vj,vq,vu,wi,wj,wq,wu]
      exact eq1
    apply hb.agree hv hw
    rw [dv,dw,vi,vj,vq,vu,wi,wj,wq,wu]
    exact eq2
  exact ⟨all false,_,all true⟩

end PairTrace
end KnuthNet
