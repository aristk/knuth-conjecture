import KnuthConjecture.Network.HardFace

set_option autoImplicit false

/-! # Four available inputs of an odd five-tuple

The weight-one and weight-three tests restrict to majority up to
phase at every zero face. Thus five gates would make every input
private. The three rows 00, 01 and 11 exclude a private pair.
-/

namespace KnuthNet.Restriction

variable {α : Type} {L R : List (α → Bool)} {f a b : α → Bool}

theorem distinct_at {q : Bool → Bool → Bool} (h : Determines f (pair q a b :: R))
    (x y : α) (rest : ∀ l ∈ R, l x = l y) (ne : f x ≠ f y) :
    q (a x) (b x) ≠ q (a y) (b y) := by
  intro eq
  apply ne
  exact h _ _ (fun l hl => by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact eq
    exact rest _ hl)

theorem odd_rows (c : Bool) : Rows (five 4 true c) W A [B,C] := by
  intro q h
  have h1 : q false false ≠ q false true :=
    distinct_at h (false,false,true,false) (false,true,true,false) (by simp [B,C,Y,Z])
      (by cases c <;> first | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true)
  have h2 : q false false ≠ q true true :=
    distinct_at h (false,false,false,false) (true,true,false,false) (by simp [B,C,Y,Z])
      (by cases c <;> first | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true)
  have h3 : q false true ≠ q true true :=
    distinct_at h (false,true,false,false) (true,true,false,false) (by simp [B,C,Y,Z])
      (by cases c <;> first | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true)
  exact (three_values (fun p : Bool × Bool => q p.1 p.2)
    (false,false) (false,true) (true,true)).elim h1 (fun t => t.elim h2 h3)

theorem odd_face (c : Bool) : Hard Trio (five 4 true c) W [A,B,C] 4 :=
  ⟨fun t => (false,t),⟨false,fun _ => rfl⟩,negative c false (.inl rfl)⟩

theorem odd_four (c : Bool) : Lower (five 4 true c) quad 6 := by
  have sym : Exchangeable (five 4 true c) [W,A,B,C] := quad_symm _ _
  have rows := sym.rows (odd_rows c)
  have ess : Essential (five 4 true c) quad := by
    intro x R hp
    cases R with
    | nil => have := hp.length_eq; simp [quad] at this
    | cons y R => exact (rows _ _ _ hp).essential
  exact by_cofactor (ess.changes (by decide)) (by decide) ess.missing
    (sym.hard (odd_face c)) (fun _ _ _ hp => (rows _ _ _ hp).join)

#print axioms odd_four

theorem Lower.discard {β : Type} {d : Nat} (t : β → α)
    (fix : ∃ c, ∀ x, a (t x) = c) (low : Lower (f ∘ t) (pull t R) d) :
    Lower f (a :: R) d := by
  obtain ⟨x,y,ne⟩ := low.changes
  have ch : Changes f := ⟨_,_,ne⟩
  refine ⟨ch,?_⟩
  intro D s v U G o hc hs hr nd m
  obtain ⟨H,r,chain,sound,ans,live,_,le⟩ := hc.trim_live hs hr (m.varies ch)
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (m.perm.mem_iff.mp List.mem_cons_self)
  have hp := m.perm.trans ((List.perm_cons_erase hi).map _)
  rw [List.map_cons,he] at hp
  have := low.charge m chain live sound ans nd hi hp.cons_inv (by rw [he];exact fix)
  omega

end KnuthNet.Restriction
