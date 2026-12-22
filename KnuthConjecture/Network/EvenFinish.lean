import KnuthConjecture.Network.EvenLeaves
import KnuthConjecture.Network.TrioDegree

set_option autoImplicit false

/-! # If all leaves are results, the remaining parity is quadratic

After fixing all but three free variables, rigidity would force
this quadratic function to detect a single point up to phase. -/

namespace KnuthNet.Agreement

open KnuthMatrix

open Restriction Restriction.Edit

variable {C T : List Rule} {r s : Rule} {U V : List Nat} {f : Sig}
    {i j a b c : Nat} {p q : Bool} {z : Bits}

theorem Even.quadratic (hf : Even f) (w : Nat → Trio → Bool)
    (degree : ∀ i, Quadratic (w i)) :
    Quadratic (fun x => f (fun i => w i x)) := by
  intro t u
  let d (i : Nat) := diff t (w i)
  let p := fun i => (degree i t u).choose
  have hp (i) := (degree i t u).choose_spec
  refine ⟨f p,fun x => ?_⟩
  have eq (y : Trio) :
      diff t (fun z => f (fun i => w i z)) y = f (fun i => d i y) := (hf.add _ _).symm
  rw [eq,eq,← hf.add]
  exact congrArg f (funext fun i => hp i _)

def value (w : Nat → Trio → Bool) : Rule → Trio → Bool
  | .meet a b _ p => pair (merge p) (w a) (w b)
  | _ => fun _ => false

theorem Core.free (h : Core C U f) (m : r ∈ C) (d : Hits r a b c p) :
    a ∉ C.map out := by
  intro e
  have k := h.all.mem_iff.mpr e
  exact Mark.impossible (p := p) (r := r)
    ⟨m,_,_,_,d,eq_of_beq (List.mem_filter.mp k).2⟩ h

theorem Core.assign (h : Core C U f) (w : Nat → Trio → Bool) (lo : ∀ i, Linear (w i)) :
    ∃ z : Nat → Trio → Bool, (∀ i, Quadratic (z i)) ∧ (∀ i ∉ C.map out, z i = w i) ∧
      (∀ r ∈ C, z (out r) = value w r) ∧ (∀ x, Holds C (fun i => z i x)) := by
  classical
  let z (i : Nat) := if e : ∃ r ∈ C, out r = i then value w e.choose else w i
  have inp (i) (off : i ∉ C.map out) : z i = w i := by
    have ne : ¬∃ r ∈ C, out r = i := fun e => off (List.mem_map.mpr e)
    simp [z,ne]
  have result (r) (m : r ∈ C) : z (out r) = value w r := by
    have u : uses C (out r) = 1 :=
      eq_of_beq (List.mem_filter.mp (h.all.mem_iff.mpr (List.mem_map_of_mem m))).2
    have e : ∃ s ∈ C, out s = out r := ⟨r,m,rfl⟩
    have me := e.choose_spec.1
    have same := only u m (h.web.output m) me
      (by have hm := h.web.output me;rw [e.choose_spec.2] at hm;exact hm)
    simp [z,e,same]
  refine ⟨z,?_,inp,result,?_⟩
  · intro i
    by_cases q : i ∈ C.map out
    · obtain ⟨r,m,rfl⟩ := List.mem_map.mp q
      rw [result r m]
      obtain ⟨a,b,c,p,rfl⟩ := h.web.shape _ m
      exact (lo a).binary (lo b) _
    rw [inp i q]
    exact (lo _).quadratic
  intro x r m
  have eq := result r m
  obtain ⟨a,b,c,p,rfl⟩ := h.web.shape _ m
  have d : Hits (.meet a b c p) a b c p := .inl rfl
  change z c = _ at eq
  rw [d.ok]
  simp only [eq,value,pair,inp _ (h.free m d),inp _ (h.free m d.swap)]

theorem Core.four (h : Core C U f) :
    ∃ i j k l, i ∈ U ∧ j ∈ U ∧ k ∈ U ∧ l ∈ U ∧ i ∉ C.map out ∧ j ∉ C.map out ∧
      k ∉ C.map out ∧ l ∉ C.map out ∧ j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  have m := h.all.length_eq
  rw [List.length_map] at m
  have := h.degree.1
  have v := h.short
  rw [h.web.length] at v
  obtain ⟨i,hi,e⟩ := member_elsewhere h.nd (L := C.map out)
    (by rw [List.length_map];omega)
  obtain ⟨j,hj,g⟩ := member_elsewhere h.nd (L := i :: C.map out)
    (by simp only [List.length_cons,List.length_map];omega)
  obtain ⟨k,hk,u⟩ := member_elsewhere h.nd (L := [i,j] ++ C.map out)
    (by simp only [List.length_append,List.length_cons,List.length_nil,List.length_map];omega)
  obtain ⟨l,hl,t⟩ := member_elsewhere h.nd (L := [i,j,k] ++ C.map out)
    (by simp only [List.length_append,List.length_cons,List.length_nil,List.length_map];omega)
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at g u t
  exact ⟨i,j,k,l,hi,hj,hk,hl,e,g.2,u.2,t.2,g.1,u.1.1,u.1.2,t.1.1,t.1.2.1,t.1.2.2⟩

theorem Core.impossible (h : Core C U f) : False := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,ui,uj,uk,ul,ji,ki,kj,li,lj,lk⟩ := h.four
  let w (a : Nat) : Trio → Bool := if a = i then X else if a = j then Y else
    if a = k then Z else fun _ => false
  have lo (a) : Linear (w a) := by
    unfold w
    split
    · exact .input (by simp [trio])
    split
    · exact .input (by simp [trio])
    split
    · exact .input (by simp [trio])
    exact .const _
  obtain ⟨z,deg,inp,res,all⟩ := h.assign w lo
  apply not_disj
  have zero (a) : z a (false,false,false) = false := by
    have root (b) : w b (false,false,false) = false := by unfold w; repeat' first | rfl | split
    by_cases q : a ∈ C.map out
    · obtain ⟨r,m,rfl⟩ := List.mem_map.mp q
      rw [res r m]
      obtain ⟨x,y,c,p,rfl⟩ := h.web.shape _ m
      simp only [value,pair,root]
      cases p <;> rfl
    rw [inp _ q,root]
  have eq : disj = fun x => f (fun a => z a x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      apply (show ∀ x : Bool, (x = false → False) → x = true by simp)
      intro no
      have u := h.rigid _ (all x) no
      have a := u _ hi _ hl
      have b := u _ hj _ hl
      have c := u _ hk _ hl
      simp only [inp _ ui,inp _ uj,inp _ uk,inp _ ul] at a b c
      simp [w,ji,ki,kj,li,lj,lk] at a b c
      simp [disj,a,b,c] at yes
    intro yes
    apply (show ∀ x : Bool, (x = false → False) → x = true by simp)
    intro no
    have xx : x = (false,false,false) := by
      rcases x with ⟨a,b,c⟩
      simpa [disj,X,Y,Z,and_assoc] using no
    rw [xx,funext zero,h.even.const] at yes
    contradiction
  rw [eq]
  exact h.even.quadratic _ deg

theorem Bad.impossible (h : Bad C U f) : False := by
  obtain ⟨T,V,g,b,m⟩ := h.minimum
  exact Core.impossible ⟨b,m⟩

#print axioms Bad.impossible

end KnuthNet.Agreement
