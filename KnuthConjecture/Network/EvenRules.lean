import KnuthConjecture.Network.AgreementPrice

set_option autoImplicit false

/-! # Two corners on a parity section

A counterexample has at most five ternary constraints and uses
at least five fewer positions than two per variable. We allow
an arbitrary linear parity test that vanishes on both constants.
Identifying the two ends of any binary constraint preserves these
bounds and the form of the test. -/

namespace KnuthNet.Agreement

open KnuthMatrix

def Uniform (U : List Nat) (x : Bits) : Prop := ∀ i ∈ U, ∀ j ∈ U, x i = x j

structure Even (f : Sig) : Prop where
  const : ∀ b, f (fun _ => b) = false
  add : ∀ x y, f (fun i => xor (x i) (y i)) = xor (f x) (f y)

structure Bad (C : List Rule) (U : List Nat) (f : Sig) : Prop where
  nd : U.Nodup
  cover : C.flatMap names ⊆ U
  even : Even f
  rigid : ∀ x, Holds C x → f x = false → Uniform U x
  short : (C.flatMap names).length + 5 ≤ 2 * U.length
  few : (C.filter triple).length ≤ 5

def Minimal (C : List Rule) (U : List Nat) : Prop :=
  ∀ {T V g}, Bad T V g → C.length + U.length ≤ T.length + V.length

variable {i j : Nat} {U : List Nat} {C : List Rule} {f : Sig}

theorem Bad.minimum (h : Bad C U f) : ∃ T V g, Bad T V g ∧ Minimal T V := by
  induction e : C.length + U.length using Nat.strongRecOn generalizing C U f with
  | ind n ih =>
    by_cases m : Minimal C U
    · exact ⟨_,_,_,h,m⟩
    unfold Minimal at m
    obtain ⟨T,V,g,hh,le⟩ : ∃ T V g, Bad T V g ∧ T.length + V.length < n := by
      apply Classical.byContradiction
      intro none
      exact m (fun {T V g} b => Nat.le_of_not_gt fun lt => none ⟨T,V,g,b,by omega⟩)
    exact ih _ le hh rfl

theorem Bad.size (h : Bad C U f) : 3 ≤ U.length := by have := h.short;omega

def rename (a : Nat → Nat) : Rule → Rule
  | .copy i j => .copy (a i) (a j)
  | .imp i j => .imp (a i) (a j)
  | .meet i j k p => .meet (a i) (a j) (a k) p

theorem Bad.contract (h : Bad C U f) (m : Minimal C U) {r : Rule} (hr : r ∈ C)
    (n : names r = [i,j]) (row : ∀ x, x i = x j → Rule.ok x r) : False := by
  have sub : [i,j] ⊆ U := n ▸ (fun l hl => h.cover (List.mem_flatMap.mpr ⟨r,hr,hl⟩) :
    names r ⊆ U)
  let a (l : Nat) := if l = i then j else l
  let V := if i = j then U else U.erase i
  have va (k) (hk : k ∈ U) : a k ∈ V := by
    by_cases e : i = j
    · simp [V,a,e]; split <;> simp_all
    rw [show V = _ from ite_eq_right e]
    by_cases p : k = i
    · simpa [a,p] using (List.mem_erase_of_ne (Ne.symm e)).mpr (sub (by simp : j ∈ [i,j]))
    simpa [a,p] using (List.mem_erase_of_ne p).mpr hk
  have back (k) (hk : k ∈ V) : k ∈ U ∧ a k = k := by
    unfold V at hk
    split at hk
    · rename_i e; simp [a,e,hk,eq_comm]
    have ne : k ≠ i := fun e => h.nd.not_mem_erase (e ▸ hk)
    exact ⟨List.erase_subset hk,by simp [a,ne]⟩
  let T := C.erase r
  let g (x : Bits) := f (x ∘ a)
  have size := (List.perm_cons_erase hr).length_eq
  change C.length = T.length + 1 at size
  have dim : V.length ≤ U.length ∧ U.length ≤ V.length + 1 := by
    have hi := sub (by simp : i ∈ [i,j])
    unfold V
    split
    · simp
    rw [List.length_erase_of_mem hi]
    omega
  suffices hh : Bad (T.map (rename a)) V g by
    have lt := m hh
    rw [List.length_map] at lt
    omega
  constructor
  · unfold V;split
    · exact h.nd
    exact h.nd.erase i
  · intro l hl
    obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp hl
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    have e : names (rename a t) = (names t).map a := by cases t <;> rfl
    rw [e] at mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact va _ (h.cover (List.mem_flatMap.mpr ⟨_,List.erase_subset ht,hk⟩))
  · exact ⟨h.even.const,fun x y => h.even.add (x ∘ a) (y ∘ a)⟩
  · intro x hx ex k hk l hl
    have all : Holds C (x ∘ a) := by
      intro t ht
      rcases List.mem_cons.mp ((List.perm_cons_erase hr).mem_iff.mp ht) with rfl|u
      · apply row; simp [a]
      have hh := hx _ (List.mem_map_of_mem u)
      cases t <;> exact hh
    have := h.rigid _ all ex _ (back k hk).1 _ (back l hl).1
    simpa only [Function.comp_apply,(back k hk).2,(back l hl).2] using this
  · have eq : (fun t => (names (rename a t)).length) = fun t => (names t).length := by
      funext t; cases t <;> rfl
    have k := ((List.perm_cons_erase hr).map (fun r => (names r).length)).sum_nat
    rw [← List.length_flatMap,← List.length_flatMap,List.flatMap_cons,List.length_append,n] at k
    change (C.flatMap names).length = 2 + (T.flatMap names).length at k
    rw [List.flatMap_map,List.length_flatMap,eq,← List.length_flatMap]
    have := h.short
    omega
  have e : triple ∘ rename a = triple := by funext t; cases t <;> rfl
  rw [List.filter_map,List.length_map,e]
  exact Nat.le_trans (List.erase_sublist.filter _).length_le h.few

end KnuthNet.Agreement
