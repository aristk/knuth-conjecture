import KnuthConjecture.Network.GateMasks

set_option autoImplicit false

/-! # The mixed difference test for algebraic degree

A parity functional on rows is blind to degree below k if it
annihilates every product of fewer than k input signals. Replacing
any input by its negation changes only lower-degree terms. Thus
each new direction in a mixed difference raises k by one.
-/

namespace KnuthNet.Degree

open KnuthMatrix KnuthChart

def monomial (v : Values) (L : List Nat) : Sig := fun x => L.all (v x)

structure Parity (D : Domain) (F : Sig → Bool) : Prop where
  congr : ∀ {s t : Sig}, (∀ x, D x → s x = t x) → F s = F t
  add : ∀ s t, F (fun x => xor (s x) (t x)) = xor (F s) (F t)

def Blind (F : Sig → Bool) (v : Values) (U : List Nat) (k : Nat) : Prop :=
  ∀ L ⊆ U, L.length < k → F (monomial v L) = false

variable {σ : State145} {D : Domain} {F : Sig → Bool} {v w : Values}
  {U L R : List Nat} {s t p : Sig} {i k : Nat} {x z : Bits}

theorem Parity.zero (h : Parity D F) : F (fun _ => false) = false := by
  simpa using h.add (fun _ => false) (fun _ => false)

theorem Parity.flip (h : Parity D F) (hp : F p = false) (hs : Same D s t) :
    F (fun x => s x && p x) = F (fun x => t x && p x) := by
  obtain ⟨b,hb⟩ := hs.phase
  cases b
  · exact h.congr fun x hx => by rw [hb x hx,Bool.false_xor]
  have e := h.add (fun x => t x && p x) p
  rw [hp,Bool.xor_false] at e
  apply Eq.trans _ e
  exact h.congr fun x hx => by
    rw [hb x hx]
    cases p x <;> simp

theorem Blind.mixed (h : Blind F v U k) (par : Parity D F)
    (hs : ∀ j ∈ U, Same D (wire w j) (wire v j)) (hl : L ⊆ U) (hr : R ⊆ U)
    (len : L.length + R.length ≤ k) :
    F (fun x => monomial w L x && monomial v R x) = F (monomial v (L ++ R)) := by
  induction L generalizing R with
  | nil => unfold monomial; simp
  | cons j L ih =>
    have sub : L ⊆ U := fun _ e => hl (List.mem_cons_of_mem _ e)
    have mem : j ∈ U := hl List.mem_cons_self
    have ext : j :: R ⊆ U := List.cons_subset.mpr ⟨mem,hr⟩
    rw [List.length_cons] at len
    have eq := par.flip ((ih sub hr (by omega)).trans
      (h _ (List.append_subset.mpr ⟨sub,hr⟩) (by rw [List.length_append]; omega))) (hs j mem)
    have he := ih sub ext (by rw [List.length_cons]; omega)
    unfold monomial at eq he ⊢
    simp only [wire,List.all_cons,List.all_append,List.cons_append] at eq he ⊢
    simpa only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm] using
      (show F (fun x => w x j && (L.all (w x) && R.all (v x))) =
       F (fun x => L.all (v x) && (v x j && R.all (v x))) by
        rw [eq]
        apply Eq.trans _ he
        exact par.congr (fun _ _ => Bool.and_left_comm _ _ _))

theorem Blind.translate (h : Blind F v U k) (par : Parity D F)
    (hs : ∀ j ∈ U, Same D (wire w j) (wire v j)) (hl : L ⊆ U) (len : L.length ≤ k) :
    F (monomial w L) = F (monomial v L) := by
  have := h.mixed par hs hl (List.nil_subset U) (by simpa)
  unfold monomial at this ⊢
  simpa using this

def delta (z : Bits) (s : Sig) : Sig := fun x => xor (s x) (s (xorDir x z))

def test (x : Bits) : List Bits → Sig → Bool
  | [], s => s x
  | z :: Z, s => test x Z (delta z s)

variable {Z : List Bits}

theorem test_parity (hx : σ.Dom x) (hs : ∀ z ∈ Z, Shift σ z) :
    Parity σ.Dom (test x Z) := by
  induction Z with
  | nil => exact ⟨fun he => he _ hx,fun _ _ => rfl⟩
  | cons z Z ih =>
    have p := ih (fun _ hm => hs _ (List.mem_cons_of_mem _ hm))
    constructor
    · intro s t e
      apply p.congr
      intro y hy
      simp only [delta,e y hy,e _ (dom_translate hy (hs _ List.mem_cons_self))]
    intro s t
    rw [test,test,test,← p.add]
    exact p.congr fun _ _ => xor_exchange _ _ _ _

theorem affine_blind (hx : σ.Dom x) (hs : ∀ z ∈ Z, Shift σ z)
    (lin : ∀ z ∈ Z, ∀ i ∈ U, Same σ.Dom (fun y => v (xorDir y z) i) (wire v i)) :
    Blind (test x Z) v U Z.length := by
  induction Z with
  | nil => intro L _ h; contradiction
  | cons z Z ih =>
    have sub (t) (ht : t ∈ Z) := hs t (List.mem_cons_of_mem _ ht)
    have p := test_parity hx sub
    have low := ih sub (fun _ hm => lin _ (List.mem_cons_of_mem _ hm))
    let w : Values := fun y => v (xorDir y z)
    intro L hl len
    have e := low.translate (w := w) p (lin z List.mem_cons_self) hl
      (by rw [List.length_cons] at len;omega)
    change test x Z (fun y => xor (monomial v L y) (monomial w L y)) = false
    rw [p.add,e,Bool.xor_self]

#print axioms affine_blind

end KnuthNet.Degree
