import KnuthConjecture.Network.EvenCore

set_option autoImplicit false

/-! # A leaf at an input determines a blocking value

As long as the three variables in this constraint are held at
that value, the leaf can supply either parity. All other variables
must therefore stay fixed as well. -/

namespace KnuthNet.Agreement

open KnuthMatrix

variable {C T : List Rule} {r s : Rule} {U V : List Nat} {f : Sig}
    {i j a b c : Nat} {p q : Bool} {z : Bits}

def Mark (C : List Rule) (r : Rule) (p : Bool) : Prop :=
  r ∈ C ∧ ∃ a b c, Hits r a b c p ∧ uses C a = 1

def FixedAt (U : List Nat) (z : Bits) (p : Bool) := ∀ i ∈ U, z i = p

def Pin (C : List Rule) (U : List Nat) (r : Rule) (p : Bool) :=
  ∀ z, Holds C z → FixedAt (names r) z p → FixedAt U z p

theorem Hits.private_input (d : Hits r a b c p) (m : r ∈ C) (k : uses C a = 1) :
    b ≠ a ∧ c ≠ a := by
  have e := (unique k m d.read).1
  rcases d with rfl|rfl <;> simp [names,List.count_cons] at e <;>
    constructor <;> rintro rfl <;> simp at e <;> omega

theorem Mark.pin (t : Mark C r p) (h : Core C U f) : Pin C U r p := by
  obtain ⟨m,a,b,c,d,low⟩ := t
  obtain ⟨nb,nc⟩ := d.private_input m low
  have ha := h.web.args m d.read
  have hb := h.web.args m d.swap.read
  intro z hz hold
  by_cases e : f z = false
  · exact fun i hi => (h.rigid _ hz e i hi b hb).trans (hold _ d.swap.read)
  have he : f (flip z a) = false := by rw [h.even.flip,h.odd ha low];simpa using e
  have ok : Holds C (flip z a) := by
    intro s ms
    by_cases ne : s = r
    · subst s
      apply d.ok.mpr
      have eq := hold _ (d.mem.mpr (.inr (.inr rfl)))
      simp [flip,set,nb,nc,eq,hold _ d.swap.read,merge]
    exact Rule.transfer (hz _ ms) (fun j hj => by
      have n : j ≠ a := fun e => ne (only low m d.read ms (e ▸ hj))
      simp [flip,set,n])
  intro i hi
  by_cases k : i = a
  · exact k.symm ▸ hold _ d.read
  have hh := h.rigid _ ok he i hi b hb
  simpa [flip,set,k,nb,hold _ d.swap.read] using hh

theorem Mark.branch (t : Mark C r p) (h : Core C U f) : 2 ≤ uses C (out r) := by
  obtain ⟨m,a,b,c,d,low⟩ := t
  rw [d.out]
  have mc : c ∈ names r := d.mem.mpr (.inr (.inr rfl))
  have pos : 0 < uses C c := List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨r,m,mc⟩)
  apply Nat.le_of_not_gt
  intro small
  have u : uses C c = 1 := by omega
  have ha := h.web.args m d.read
  have hc := h.web.args m mc
  obtain ⟨nb,nc⟩ := d.private_input m low
  have bc : b ≠ c := by
    have e := (unique u m mc).1
    rintro rfl
    rcases d with rfl|rfl <;> simp [names,List.count_cons] at e <;> omega
  let z : Bits := fun _ => !p
  have even : f (flip (flip z a) c) = false := by
    rw [h.even.flip,h.even.flip,h.odd ha low,h.odd hc u,h.even.const]
    rfl
  have ok : Holds C (flip (flip z a) c) := by
    intro s ms
    by_cases eq : s = r
    · subst s
      apply d.ok.mpr
      simp [flip,z,set,nb,nc,Ne.symm nc,bc,merge]
    exact Rule.transfer (constant C (!p) _ ms) (fun j hj => by
      have x : j ≠ a := fun e => eq (only low m d.read ms (e ▸ hj))
      have y : j ≠ c := fun e => eq (only u m mc ms (e ▸ hj))
      simp [flip,set,x,y,z])
  have := h.rigid _ ok even a ha b (h.web.args m d.swap.read)
  simp [flip,z,set,nb,Ne.symm nc,bc] at this

end KnuthNet.Agreement
