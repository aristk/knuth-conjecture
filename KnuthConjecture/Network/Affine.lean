import KnuthConjecture.Network.Net

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

def Affine (D : Domain) (s : Sig) : Prop :=
  ∃ l : Sig, BoolLinearForm l ∧ Same D s l

variable {X Y P : List Nat} {R I J : Rows} {v : Values} {s t : Sig} {D : Domain} {q : Nat}

theorem Affine.xor (h : Affine D s) (k : Affine D t) :
    Affine D (fun x => Bool.xor (s x) (t x)) := by
  obtain ⟨f, hf, hs⟩ := h
  obtain ⟨g, hg, ht⟩ := k
  refine ⟨fun x => Bool.xor (f x) (g x), ⟨by simp [hf.zero, hg.zero], ?_⟩, hs.xor ht⟩
  intro x y
  simp only [hf.map_xor, hg.map_xor]
  exact xor_exchange _ _ _ _

#print axioms Affine.xor

theorem Affine.parity {a : Row} (h : ∀ i ∈ a, Affine D (wire v i)) : Affine D (par v a) := by
  induction a with
  | nil => exact ⟨fun _ => false, ⟨rfl, fun _ _ => rfl⟩, Same.refl _ _⟩
  | cons i a ih =>
    exact (h i List.mem_cons_self).xor (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

#print axioms Affine.parity

/-- Sum the isolating equations on two evaluations. The unknown part reduces
    to the difference at q, so the input part gives the same difference. -/
theorem Lin.isolate (h : Lin X Y R P) (hv : Holds D v R) (hq : q ∈ Y)
    (hp : R.Perm (I ++ J)) (hi : Isolates Y I q) :
    Same D (wire v q) (par v (I.flatten.filter (fun i => X.contains i))) := by
  apply Same.of_diff
  intro x hx y hy
  let z := xorDir (v x) (v y)
  have zero : parityOver I.flatten z = false :=
    par_rows_zero (fun r hr => hv.diff hx hy (hp.mem_iff.mpr (List.mem_append_left _ hr)))
  let u : Bits := fun i => if i ∈ Y then z i else false
  have su : Supported Y u := fun i hn => by simp [u, hn]
  have aux : parityOver (I.flatten.filter (fun i => !(X.contains i))) z = z q := by
    have uq : u q = z q := by simp [u, hq]
    rw [par_filter, ← uq, ← hi u su]
    apply par_congr
    intro i hm
    have hr : i ∈ R.flatten := hp.flatten.mem_iff.mpr (by
      rw [List.flatten_append]
      exact List.mem_append_left _ hm)
    rcases List.mem_append.mp (h.rows i hr) with hx | hy
    · simp [hx, u, h.avoid hx]
    · simp [hy, u, h.out hy]
  rw [← par_perm (List.filter_append_perm (fun i => X.contains i) I.flatten) z,
    par_append, aux] at zero
  unfold wire par
  rw [← parityOver_xor]
  exact (bxor_false145 zero).symm

#print axioms Lin.isolate

theorem Lin.affine (h : Lin X Y R P) (hv : Holds D v R)
    (ha : ∀ i ∈ X, Affine D (wire v i)) : ∀ i ∈ X ++ Y, Affine D (wire v i) := by
  intro i hi
  rcases List.mem_append.mp hi with hx | hy
  · exact ha i hx
  obtain ⟨I, J, hp, his⟩ := h.square.inverse_rows hy
  have eq := h.isolate hv hy hp his
  have he : Affine D (par v (I.flatten.filter (fun j => X.contains j))) := by
    apply Affine.parity
    intro j hj
    exact ha j (by simpa using (List.mem_filter.mp hj).2)
  obtain ⟨l, hl, hs⟩ := he
  exact ⟨l, hl, eq.trans hs⟩

#print axioms Lin.affine

end KnuthNet
