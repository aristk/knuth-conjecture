import KnuthConjecture.Network.SevenFirst
import KnuthConjecture.Network.SignedInputs
import KnuthConjecture.Network.SixGrid
import KnuthConjecture.Network.Row

set_option autoImplicit false

/-! # The two signed characters outside a basis -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

open TableSearch

/-- A signed product. The phase is the sign at the all-positive input. -/
structure Extra where
  phase : Bool
  vars : List Nat

def Extra.val (p : Extra) (t : Bits) := xor p.phase (parityOver p.vars t)

def Extra.has (p : Extra) (x : Nat) := p.vars.contains x

structure Fits (p : Extra) (L : List Nat) : Prop where
  nd : p.vars.Nodup
  sub : p.vars ⊆ L
  size : 2 ≤ p.vars.length

def answer (k : Int) (L : List Nat) (p q : Extra) (t : Bits) :=
  decide ((k + (L.map (fun i => signZ (t i))).sum + signZ (p.val t) + signZ (q.val t)) % 3 = 0)

structure Problem (k : Int) (L : List Nat) (p q : Extra) : Prop where
  nd : L.Nodup
  left : Fits p L
  right : Fits q L
  diff : ¬p.vars.Perm q.vars
  fast : Fast (answer k L p q) L

def Split (k : Int) (L : List Nat) (p q : Extra) :=
  ∃ x y a b d, L.Perm [x,y,a,b,d] ∧ p.vars.Perm [x,y] ∧ q.vars.Perm [a,b] ∧
    (k + signZ p.phase + signZ q.phase) % 3 = 0

def Cheap (f : Quint → Bool) :=
  ∃ D s v U G o, Active D s U G v o ∧ Nonempty (Model D s v U f quint) ∧ G.length ≤ 5

variable {k : Int} {P R : Extra} {L T S : List Nat} {x y i j a b d : Nat} {e : Bool}

theorem Problem.swap (h : Problem k L P R) : Problem k L R P := by
  have eq : answer k L R P = answer k L P R := by
    funext t
    rw [answer,answer,Int.add_right_comm _ (signZ (R.val _))]
  exact ⟨h.nd,h.right,h.left,fun pm => h.diff pm.symm,eq.symm ▸ h.fast⟩

theorem Split.swap (h : Split k L P R) : Split k L R P := by
  obtain ⟨x,y,a,b,d,l,p,q,c⟩ := h
  exact ⟨a,b,x,y,d,l.trans ((List.perm_append_comm (l₁ := [x,y]) (l₂ := [a,b])).append_right [d]),
    q,p,by rw [Int.add_right_comm];exact c⟩

theorem Fits.pair (h : Fits P L) (sub : P.vars ⊆ [i,j]) : P.vars.Perm [i,j] :=
  perm_of_nodup_subset145 _ _ h.nd (fun _ hi => sub hi) h.size

theorem Fits.sorted (h : Fits P L) (nd : L.Nodup) : P.vars.Perm (L.filter P.has) :=
  perm_of_nodup_subset145 _ _ h.nd (fun _ hi => List.mem_filter.mpr
    ⟨h.sub hi,List.contains_iff_mem.mpr hi⟩)
    (nodup_length_le145 _ _ (nd.sublist List.filter_sublist)
      (fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp m).2))

theorem Fits.order (h : Fits P L) (nd : L.Nodup) (pm : L.Perm T) :
    P.vars.Perm (T.filter P.has) := (h.sorted nd).trans (pm.filter _)

theorem Fits.expand (h : Fits P L) (nd : L.Nodup) (pm : L.Perm T) (t : Bits) :
    P.val t = xor P.phase (parityOver T (fun r => if P.has r then t r else false)) := by
  rw [Extra.val,par_perm (h.order nd pm),par_filter]

theorem Problem.len (h : Problem k L P R) : L.length = 5 := h.fast.len

theorem Problem.trio (h : Problem k L P R) (pm : L.Perm (x::y::T)) :
    ∃ a b d, T = [a,b,d] := by
  have := pm.length_eq
  rw [h.len,List.length_cons,List.length_cons] at this
  match T with
  | [a,b,d] => exact ⟨a,b,d,rfl⟩
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at this

end KnuthNet.Seven
