import KnuthConjecture.Network.SwitchBound
import KnuthConjecture.Network.EditChain

set_option autoImplicit false

/-! # The two restrictions left by a mixed XOR at zero bias -/

namespace KnuthNet.Restriction.Switches

open KnuthMatrix KnuthChart Control Degree

open Edit

def left (t : Quad) := W t == major (!A t) (B t) (C t)
def right (t : Quad) := (W t == A t) && !agree3 (A t) (B t) (C t)
def mixed (s : Quint) := if Q s then right s.2 else left s.2

theorem on_data : Lower (left ∘ fun r : Trio => (false,r)) trio 4 := by
  let t (r : Trio) := (!X r,Y r,Z r)
  apply Lower.sample t (majority.phase true)
  · apply List.Perm.of_eq
    simp [pull,Function.comp_def,t,trio]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨true,fun x => ?_⟩
  simp [left,W,A,B,C,t,X,Y,Z,apply3]

theorem ctrl_essential : ¬Determines left [A,B,C] :=
  needs_control false false false (Ne.symm Bool.false_ne_true)

theorem left_price : Lower left quad 5 :=
  Lower.fix ctrl_essential .rfl (fun x : Trio => (false,x)) ⟨false,fun _ => rfl⟩ on_data

theorem right_ess : Essential right quad := by
  apply Essential.cons (needs_control false false true (Ne.symm Bool.false_ne_true))
    (fun t : Trio => (false,t)) ⟨false,fun _ => rfl⟩
  change Essential (right ∘ fun r : Trio => (false,r)) [X,Y,Z]
  refine Essential.cons ?_ (fun t : Bool × Bool => (false,t)) ⟨false,fun _ => rfl⟩ ?_
  · intro det
    have := det (false,false,true) (true,false,true)
      (by intro a ha;rcases (by simpa using ha : a = Y ∨ a = Z) with rfl|rfl <;> rfl)
    contradiction
  refine Essential.cons ?_ (fun t : Bool => (false,t)) ⟨false,fun _ => rfl⟩ ?_
  · intro det
    have := det (false,false) (true,false) (by intro a ha;obtain rfl := List.mem_singleton.mp ha;rfl)
    contradiction
  refine Essential.cons ?_ (fun _ : Unit => false) ⟨false,fun _ => rfl⟩ ?_
  · intro det
    have := det false true (by simp)
    contradiction
  intro a R hp
  have := hp.length_eq
  simp [pull] at this

theorem mixed_ess : Essential mixed quint := by
  apply Essential.cons (f := mixed) (a := Q) (R := pull (@Prod.snd Bool Quad) quad) _
    (fun t : Quad => (true,t)) ⟨true,fun _ => rfl⟩ right_ess
  intro det
  have := det (false,false,false,false,false) (true,false,false,false,false) (by
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl)
  contradiction

def signals : List (Twin Quad) := [(W,W),(A,A),(B,B),(C,C)]

theorem no_switch {E : Marks Quad} (b : Build E (left,right) signals 5) : False := by
  have full : Needs left quad 5 :=
    needs_of_lower (fun t => fun | 0 => W t | 1 => A t | 2 => B t | _ => C t)
      point (fun _ => rfl) left_price
  have data := needs_of_lower (fun t => fun | 0 => X t | 1 => Y t | _ => Z t)
    (fun b => (b 0,b 1,b 2)) (fun _ => rfl) on_data
  have h : Flips left := by
    intro x
    simp [left,W,A,B,C]
  have flat : ∀ a ∈ ([(A,A),(B,B),(C,C)] : List (Twin Quad)), Flat a := by
    intro a m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> exact fun _ => ⟨rfl,rfl⟩
  obtain ⟨p,hp⟩ := b.slope h (fun _ => Ne.symm Bool.false_ne_true) ⟨true,fun _ => rfl⟩
    flat full data
  have e : false = xor p false := hp (false,false,false)
  have f : false = xor p true := hp (false,false,true)
  simp at e f
  exact Bool.false_ne_true (e.symm.trans f)

theorem mixed_price : Lower mixed quint 7 := by
  have chg := mixed_ess.changes (by decide)
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨H,r,h,le⟩ := m.active chg mixed_ess ch snd ans nd
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (m.perm.mem_iff.mp List.mem_cons_self)
  have pm := m.perm.trans ((List.perm_cons_erase hi).map _)
  rw [List.map_cons,eq] at pm
  let t (b : Bool) (x : Quad) : Quint := (b,x)
  have low : Lower (mixed ∘ t false) (pull (t false) (pull (@Prod.snd Bool Quad) quad)) 5 :=
    left_price
  have price := low.charge m h.chain h.live h.sound h.result h.nd hi pm.cons_inv
    ⟨false,by rw [eq];intros;rfl⟩
  have read (j) (hj : j ∈ U) (ne : j ≠ i) : slices (t false) (t true) (m.label j) ∈ signals := by
    have mem := pm.cons_inv.mem_iff.mpr (List.mem_map_of_mem (f := m.label)
      (h.nd.mem_erase_iff.mpr ⟨ne,hj⟩))
    obtain ⟨a,ma,e⟩ := List.mem_map.mp mem
    rw [← e]
    exact List.mem_map_of_mem (f := fun a => (a,a)) ma
  obtain ⟨E,k,_,len,b⟩ := extract m h hi (t false) (t true)
    ⟨false,true,by rw [eq];intro x;exact ⟨rfl,rfl⟩⟩ low.changes read
  have := List.count_pos_iff.mpr (h.used _ hi)
  apply Nat.le_of_not_gt
  intro lt
  have num : k = 5 := by omega
  rw [num] at b
  exact no_switch b

#print axioms mixed_price

end KnuthNet.Restriction.Switches
