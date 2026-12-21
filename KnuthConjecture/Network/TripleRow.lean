import KnuthConjecture.Network.SingleOccurrence

set_option autoImplicit false

/-! # A degree-four sum of three primary signals -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

structure Trio (σ : State145) (n : Net) (a : Nat → Nat) (q i j u : Nat) (r : Row) : Prop
    extends MainCase σ n a where
  turn : PivotRow n q r
  row : r.Perm [q,i,j,u]
  left : i ∈ n.X
  right : j ∈ n.X
  third : u ∈ n.X
  heavy : ∀ t ∈ r, t ∈ n.X → n.d t = 2

namespace Trio
variable (h : Trio σ n a q i j u r)
include h

theorem swap : Trio σ n a q j i u r :=
  ⟨h.toMainCase,h.turn,h.row.trans ((List.Perm.swap _ _ _).cons _),
    h.right,h.left,h.third,h.heavy⟩

theorem rotate : Trio σ n a q i u j r :=
  ⟨h.toMainCase,h.turn,h.row.trans (((List.Perm.swap _ _ _).cons _).cons _),
    h.left,h.third,h.right,h.heavy⟩

theorem distinct : i ≠ j ∧ i ≠ u ∧ j ≠ u := by
  have nd := (List.nodup_cons.mp (h.row.nodup_iff.mp
    (h.basic.normal.distinct _ h.turn.row))).2
  simp at nd
  exact ⟨nd.1.1,nd.1.2,nd.2⟩

theorem ne : a i ≠ a j := fun e => h.distinct.1 (h.reads.injective h.opt
  (nonconstant h.inst (by have := h.big;omega)) h.left h.right e)

theorem real : a i ∈ σ.Re := real_of_mem h.inst (h.reads _ h.left).1

theorem label : Same σ.Dom (n.port q)
    (fun x => xor (xor (n.v x i) (n.v x j)) (n.v x u)) := by
  have hx := h.fit.run.holds _ h.turn.row
  rw [show par n.v r = par n.v [q,i,j,u] from funext (fun x => par_perm h.row (n.v x))] at hx
  change Fixed σ.Dom (fun x => xor (n.v x q) (xor (n.v x i) (xor (n.v x j)
    (xor (n.v x u) false)))) at hx
  unfold Same Net.port wire
  simpa only [Bool.xor_false,Bool.xor_assoc] using hx

end Trio

structure TripleRow (σ : State145) (n : Net) (a : Nat → Nat) (q i j u : Nat) (r : Row) : Prop
    extends Trio σ n a q i j u r where
  four : n.d q = 4

theorem SingleOccurrence.triple (h : SingleOccurrence σ n a q I J) :
    ∃ r i j u, TripleRow σ n a q i j u r := by
  obtain ⟨r,hr,i,ir,ix,j,jr,jx,ne⟩ := primary_pair
    (fun _ e => h.basic.normal.distinct _ (h.rows.row e)) h.many
  obtain ⟨u,ux,perm⟩ := h.quartet h.pack h.rows (by rw [h.four];decide) h.one
    (fun _ e => (h.at_four h.pack h.rows h.four e).1) hr ir ix jr jx ne
  refine ⟨_,_,_,_,⟨h.toMainCase,h.rows.pivot h.fit.run hr,perm,ix,jx,
    ux,?_⟩,h.four⟩
  intro t ht hx
  have ⟨hw,le⟩ := h.at_four h.pack h.rows h.four hr
  have len : r.length = 4 := perm.length_eq
  have := h.degrees hx
  apply Classical.byContradiction
  intro he
  have hm := List.length_pos_of_mem (privateInputs.mem.mpr
    ⟨ht,hx,show n.d t = 1 by omega⟩ : t ∈ privateInputs n.X n.R n.P r)
  unfold rowWeight at hw
  omega

namespace TripleRow
variable (h : TripleRow σ n a q i j u r)
include h

theorem swap : TripleRow σ n a q j i u r :=
  ⟨h.toTrio.swap,h.four⟩

theorem rotate : TripleRow σ n a q i u j r :=
  ⟨h.toTrio.rotate,h.four⟩

theorem clear (hs : Sub σ τ) (he : Same τ.Dom (n.port i) (n.port j))
    (hf : Fixed τ.Dom (n.port u)) :
    ∃ S P, Move τ.Dom n.v n.X n.Y n.R n.P n.X (n.Y.erase q) S P ∧
      cost n.X (n.Y.erase q) S P + 5 = n.linearCost ∧
      ∀ t ∈ [i,j,u], (S.flatten ++ P).count t = 1 := by
  have fix := (h.label.restrict hs.dom).fixed (Fixed.xor he hf)
  obtain ⟨S,P,hm,_,fee,hc⟩ := h.turn.clear (h.fit.sub hs).run h.basic fix
  have count (x) (hx : x ∈ [q,i,j,u]) :=
    count_once (h.basic.normal.distinct _ h.turn.row) (h.row.mem_iff.mpr hx)
  rw [h.four,count _ List.mem_cons_self,h.row.length_eq] at fee
  refine ⟨_,_,hm,by simpa using fee,?_⟩
  intro l hl
  have lx : l ∈ n.X := (show [i,j,u] ⊆ n.X by simp [h.left,h.right,h.third]) hl
  have hr := List.mem_cons_of_mem q hl
  have := hc _ lx
  rw [count l hr,h.heavy _ (h.row.mem_iff.mpr hr) lx] at this
  omega

end TripleRow
end KnuthNet
