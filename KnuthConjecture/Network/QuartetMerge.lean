import KnuthConjecture.Network.PositiveSum
import KnuthConjecture.Network.CubeGate

set_option autoImplicit false

/-! # Identifying two positive signs yields the four-input test -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

def merge (t : Quad) : Quint := (W t,A t,!B t,!B t,!C t)

theorem ident (c) : pos c ∘ merge = sumTest c quad := by
  funext t
  change task false c (W t,A t,!B t,!B t,!C t) = _
  rw [score,fourSum,show fourth false (!B t) (!B t) (!C t) = !C t by simp [fourth],
    signZ_not,signZ_not,Bool.eq_iff_iff,decide_eq_true_iff,sumTest,decide_eq_true_iff]
  simp only [quad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem dirs {a : Quint → Bool} (ha : a ∈ names false) :
    Direct ((a ∘ merge) ∘ Control.point) := by
  have dep : last false ∘ merge = fun x => !C x := by
    funext x
    simp [last,product,data,F,H,J,merge,A,B,C,X,Y,Z]
  have x : Direct (fun x => !x 2) := by simpa using (Direct.bit 2).phase true
  have y : Direct (fun x => !x 3) := by simpa using (Direct.bit 3).phase true
  simp only [names,data,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Direct.bit 0
  · exact Direct.bit 1
  · rw [dep];exact y
  · exact x
  · exact x
  exact y

theorem price_merged {L : List (Quint → Bool)} (c) (sub : L ⊆ names false) :
    Lower (pos c ∘ merge) (pull merge L) (if c then 7 else 6) := by
  rw [ident]
  apply projected_four
  intro l m
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp m
  exact dirs (sub h)

theorem positive_full (c) : Lower (pos c) (names false) (if c then 7 else 6) :=
  Lower.of_pull merge (price_merged _ (fun _ x => x))

theorem quint_sub (p : Bool) : quint ⊆ names p := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact List.mem_cons_self
  rcases List.mem_cons.mp hx with rfl|hx
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem available (c) : Lower (pos c ∘ merge) (pull merge quint) (if c then 7 else 6) :=
  price_merged _ (quint_sub _)

theorem data_gate (q : Bool → Bool → Bool) :
    Lower (pos true) (pair q F H :: quint) 7 := by
  apply Lower.of_pull merge
  rw [ident]
  apply projected_four true
  intro l m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  rcases List.mem_cons.mp h with rfl|h
  · change Direct (fun x => q (!x 2) (!x 2))
    rcases Edit.unary_phase (fun i => q (!i) (!i)) with ⟨p,hp⟩|⟨p,hp⟩
    · rw [show (fun x : Bits => q (!x 2) (!x 2)) = (fun _ => p) from funext (fun _ => hp _)]
      exact Direct.const _
    rw [show (fun x : Bits => q (!x 2) (!x 2)) = (fun x => xor p (x 2)) from funext (fun _ => hp _)]
    exact (Direct.bit _).phase _
  exact dirs (quint_sub _ h)

#print axioms positive_full
#print axioms data_gate

end KnuthNet.Restriction.Block
