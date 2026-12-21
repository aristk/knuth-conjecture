import KnuthConjecture.Network.MeasuredBlock

set_option autoImplicit false

/-! # A branching auxiliary column needs three distinct primary signals -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem parity_support (A : List Nat) :
    ∃ B, B ⊆ A ∧ B.Nodup ∧ ∀ z, parityOver A z = parityOver B z := by
  induction A with
  | nil => exact ⟨[],fun _ h => h,by simp,fun _ => rfl⟩
  | cons i A ih =>
    obtain ⟨B,hb,nd,eq⟩ := ih
    by_cases hm : i ∈ B
    · refine ⟨B.erase i,fun _ e => List.mem_cons_of_mem _ (hb (List.mem_of_mem_erase e)),
        nd.erase i,fun z => ?_⟩
      change xor (z i) (parityOver A z) = _
      rw [eq,par_perm (List.perm_cons_erase hm)]
      change xor (z i) (xor (z i) _) = _
      simp [parityOver]
    refine ⟨i::B,?_,List.nodup_cons.mpr ⟨hm,nd⟩,fun z => congrArg (xor (z i)) (eq z)⟩
    exact fun _ e => List.mem_cons.mpr ((List.mem_cons.mp e).imp_right (fun ev => hb ev))

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem support_size (hq : q ∈ n.Y) (hd : 3 ≤ n.d q) (hx : X ⊆ n.X) (hn : X.Nodup)
    (he : Same σ.Dom (n.port q) (par n.v X)) : 3 ≤ X.length := by
  have nc := nonconstant h.inst (by have := h.big;omega)
  match X with
  | [] => exact (h.opt.aux_varies nc h.basic hq (he.fixed ⟨false,fun _ _ => rfl⟩)).elim
  | [i] =>
    have eq : par n.v [i] = n.port i := by
      funext x
      exact Bool.xor_false _
    rw [eq] at he
    exact (h.opt.aux_not_input nc h.basic hq (hx List.mem_cons_self) he).elim
  | [i,j] =>
    have eq : par n.v [i,j] = fun x => xor (n.v x i) (n.v x j) := by
      funext x
      exact congrArg (xor _) (Bool.xor_false _)
    rw [eq] at he
    exact (h.no_pair_sum hq hd (hx List.mem_cons_self) (hx (by simp))
      (by simpa using hn) he).elim
  | _::_::_::_ => simp

theorem support (hs : SupportRows n q I J) (hd : 3 ≤ n.d q) :
    ∃ X, X ⊆ places n.X I ∧ X.Nodup ∧ 3 ≤ X.length ∧ Same σ.Dom (n.port q) (par n.v X) := by
  obtain ⟨X,hx,nd,eq⟩ := parity_support (places n.X I)
  have e : par n.v (places n.X I) = par n.v X := funext (fun z => eq (n.v z))
  have hm : Same σ.Dom (n.port q) (par n.v (places n.X I)) :=
    h.fit.run.lin.isolate h.fit.run.holds hs.aux hs.perm hs.iso
  rw [e] at hm
  exact ⟨_,hx,nd,h.support_size hs.aux hd (fun _ hl => (places.mem.mp (hx hl)).2) nd hm,hm⟩

end MainCase
end KnuthNet
