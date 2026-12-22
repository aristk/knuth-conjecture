import KnuthConjecture.Network.OddMajority

set_option autoImplicit false

/-! # The two outside signs are private in a cheaper circuit -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}
open Edit

variable {L : List (Trio → Bool)} {d : Nat}

def lift3 (x : Quint) : Trio := x.2.2
def coords (L : List (Trio → Bool)) := Q :: V :: pull lift3 L
def rem (L : List (Trio → Bool)) := W :: pull (@Prod.snd Bool Trio) L
def dup (x : Quad → Bool) : Twin Quad := (x,x)

theorem change_outside (r : Trio) :
    outside true true (true,r) ≠ outside true true (false,r) := by
  change neg true (true,true,X r,Y r,Z r) ≠ neg true (true,false,X r,Y r,Z r)
  rw [formula,formula]
  cases major (X r) (Y r) (Z r) <;> decide

theorem no_double {E : Marks Quad}
    (b : Build E (outside true true,outside true false) ((rem L).map dup) (d+1))
    (majorCost : Lower (apply3 major) L d)
    (bound : Lower (outside true true) (rem L) (d+1)) : False := by
  have full := needs_of_lower (fun t => fun | 0 => W t | 1 => A t | 2 => B t | _ => C t)
    Control.point (fun _ => rfl) bound
  have data : Lower (outside true true ∘ reset W) L d := by
    apply Lower.sample id majorCost (by simp [pull])
    refine ⟨true,fun t => ?_⟩
    change neg true (true,false,X t,Y t,Z t) = xor true (major (X t) (Y t) (Z t))
    rw [formula]
    cases major (X t) (Y t) (Z t) <;> rfl
  have cost := needs_of_lower (fun t => fun | 0 => X t | 1 => Y t | _ => Z t)
    (fun b => (b 0,b 1,b 2)) (fun _ => rfl) data
  let T := (pull (@Prod.snd Bool Trio) L).map dup
  have flat : ∀ a ∈ T, Flat a := by
    intro a ma
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ma
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    exact fun _ => ⟨rfl,rfl⟩
  have fl : Flips (outside true true) := change_outside
  have eq : firstOn id T = pull (@Prod.snd Bool Trio) L := by
    simp [firstOn,T,dup,List.map_map,Function.comp_def]
  have e : firstOn (reset W) T = L := by
    simp [firstOn,T,pull,dup,List.map_map,Function.comp_def,reset]
  have price : Needs (outside true true) (W :: firstOn id T) (d+1) := by rw [eq];exact full
  have alt : Needs (outside true true ∘ reset W) (firstOn (reset W) T) d := by rw [e];exact cost
  obtain ⟨p,hp⟩ := b.slope fl (fun _ => Ne.symm Bool.false_ne_true)
    ⟨true,fun _ => rfl⟩ flat price alt
  have x : true = xor p false := hp (false,false,false)
  have y : false = xor p false := hp (true,true,true)
  exact Bool.false_ne_true (y.trans x.symm)

def fixed (p : Bool) (x : Quad) : Quint := (p,x)

theorem rest (L) (p) : pull (fixed p) (V :: pull lift3 L) = rem L := by
  simp [pull,V,fixed,lift3,rem,List.map_map,Function.comp_def]

theorem outside_once (m : Model D s v U (neg c) (coords L)) (h : Active D s U G v o)
    (hi : i ∈ U) (e : m.label i = Q)
    (majorCost : Lower (apply3 major) L d) (bound : Lower (outside c true) (rem L) (d+1))
    (small : G.length < d + fee c) : (refs G o).count i = 1 := by
  have pm := m.perm.trans ((List.perm_cons_erase hi).map _)
  rw [List.map_cons,e] at pm
  have low : Lower (neg c ∘ fixed true) (pull (fixed true) (V :: pull lift3 L)) (d+1) := by
    rw [rest]
    exact bound
  have cost := low.charge m h.chain h.live h.sound h.result h.nd hi pm.cons_inv
    ⟨true,by rw [e];intros;rfl⟩
  have pos := List.count_pos_iff.mpr (h.used _ hi)
  cases c
  · rw [fee,ite_eq_right Bool.false_ne_true] at small
    omega
  apply Classical.byContradiction
  intro twice
  have read (j) (hj : j ∈ U) (ne : j ≠ i) :
      slices (fixed true) (fixed false) (m.label j) ∈ (rem L).map dup := by
    have mem := pm.cons_inv.mem_iff.mpr (List.mem_map_of_mem (f := m.label)
      (h.nd.mem_erase_iff.mpr ⟨ne,hj⟩))
    rcases List.mem_cons.mp mem with e'|mem
    · rw [e'];exact List.mem_cons_self
    obtain ⟨x,mx,e'⟩ := List.mem_map.mp mem
    rw [← e']
    exact List.mem_map_of_mem (f := dup) (List.mem_cons_of_mem _ (List.mem_map_of_mem mx))
  obtain ⟨E,k,_,len,b⟩ := extract m h hi (fixed true) (fixed false)
    ⟨true,false,by rw [e];intro x;exact ⟨rfl,rfl⟩⟩ low.changes read
  have num : k = d+1 := by rw [fee,ite_eq_left rfl] at small;omega
  rw [num] at b
  exact no_double b majorCost bound

#print axioms outside_once

end KnuthNet.Restriction.Block
