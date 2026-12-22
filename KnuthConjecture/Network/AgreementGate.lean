import KnuthConjecture.Network.AgreementCost

set_option autoImplicit false

/-! # How a gate constrains the choices of endpoints -/

namespace KnuthNet.Agreement

open KnuthMatrix

def side (x y : Bits) (p : Bool) : Bits := if p then y else x

def moves (x y : Bits) (v : Values) (i : Nat) := xor (v x i) (v y i)

def Follow (x y : Bits) (v : Values) (z u : Bits) (i : Nat) : Prop :=
  v u i = v (side x y (z i)) i

def triple : Rule → Bool
  | .meet .. => true
  | _ => false

def crossing (x y : Bits) (v : Values) (g : Box) : Bool :=
  !g.conj && moves x y v g.a && moves x y v g.b

def Step (x y : Bits) (D : Domain) (v : Values) (g : Box) (C : List Rule) : Prop :=
  (C.flatMap names).length + (!moves x y v g.a).toNat + (!moves x y v g.b).toNat ≤
    2 + (moves x y v g.dst).toNat ∧
  (C.filter linked).length ≤ (crossing x y v g).toNat + (moves x y v g.dst).toNat ∧
  (C.filter triple).length ≤ (moves x y v g.dst).toNat ∧
  (C.flatMap names ⊆ [g.a,g.b,g.dst].filter (moves x y v)) ∧
  ∀ z, Holds C z → ∀ u, D u → Follow x y v z u g.a → Follow x y v z u g.b →
    Follow x y v z u g.dst

variable {x y u z : Bits} {D : Domain} {v : Values} {i : Nat} {g : Box}

theorem inside (hx : D x) (hy : D y) (p) : D (side x y p) := by
  cases p <;> assumption

theorem stay (h : moves x y v i = false) (p q) :
    v (side x y p) i = v (side x y q) i := by
  have := bxor_false145 h
  cases p <;> cases q <;> simp [side,this]

theorem signed (h : moves x y v i = true) (p a) :
    xor a (v (side x y p) i) = xor (xor a (v x i)) p := by
  have e : v y i ≠ v x i := by
    intro eq
    simp [moves,eq] at h
  cases p <;> simp [side,Bool.eq_not_of_ne e]

theorem gate_agree (h : g.ok D v) (hx : D x) (hy : D y) (a : v x g.a = v y g.a)
    (b : v x g.b = v y g.b) : v x g.dst = v y g.dst := by
  unfold Box.ok Op at h
  split at h
  · obtain ⟨p,q,e⟩ := h
    exact e.agree hx hy (by simp [wire,a,b])
  exact h.agree hx hy (by simp [wire,a,b])

private theorem double (h : g.ok D v) (hx : D x) (hy : D y)
    (l : moves x y v g.a = true) (r : moves x y v g.b = true) :
    ∃ C, Step x y D v g C := by
  by_cases k : g.conj = true
  · rw [Box.ok,Op,ite_eq_left k] at h
    obtain ⟨p,q,e⟩ := h
    let a := xor p (v x g.a)
    let b := xor q (v x g.b)
    by_cases same : a = b
    · have change : moves x y v g.dst = true := by
        have d := e.diff hx hy
        have m := signed l true p
        have n := signed r true q
        change xor p (v y g.a) = xor a true at m
        change xor q (v y g.b) = xor b true at n
        change moves x y v g.dst = xor (a && b)
          (xor p (v y g.a) && xor q (v y g.b)) at d
        rw [d,m,n,same]
        simp
      refine ⟨[.meet g.a g.b g.dst a],by simp [names,l,r,change],
        by simp [linked,List.filter_cons,change],by simp [List.filter_cons,triple,change],by simp [names,l,r,change],?_⟩
      intro z yes u hu left right
      have eq : z g.dst = merge a (z g.a) (z g.b) := yes _ List.mem_cons_self
      apply e.agree hu (inside hx hy (z g.dst))
      unfold Follow at left right
      simp only [wire,left,right,signed l,signed r]
      change (xor a (z g.a) && xor b (z g.b)) =
        (xor a (z g.dst) && xor b (z g.dst))
      rw [← same,eq,merge]
      simp
    have ne := Bool.eq_not_of_ne same
    let f := if a then Rule.imp g.b g.a else Rule.imp g.a g.b
    refine ⟨[f],by cases ha : a <;> simp [f,ha,names,l,r],
      by cases ha : a <;> simp [f,ha,linked],by cases ha : a <;> simp [f,ha,triple],?_,?_⟩
    · cases ha : a <;> simp [f,ha,names,List.subset_def,l,r]
    intro z yes u hu left right
    have eq : Rule.ok z f := yes _ List.mem_cons_self
    apply e.agree hu (inside hx hy (z g.dst))
    unfold Follow at left right
    simp only [wire,left,right,signed l,signed r]
    change (xor a (z g.a) && xor b (z g.b)) =
      (xor a (z g.dst) && xor b (z g.dst))
    have inv : b = !a := by simp [ne]
    rw [inv]
    cases ha : a <;> simp [f,ha,Rule.ok] at eq ⊢ <;> rcases eq with eq|eq <;> simp [eq]
  refine ⟨[.copy g.a g.b],by simp [names,l,r],by simp [List.filter_cons,linked,k,crossing,l,r],
    by simp [triple],by simp [names,List.subset_def,l,r],?_⟩
  intro z yes u hu left right
  have eq : z g.a = z g.b := yes _ List.mem_cons_self
  rw [Box.ok,Op,ite_eq_right k] at h
  apply h.agree hu (inside hx hy (z g.dst))
  unfold Follow at left right
  have pair (t) : xor (v (side x y t) g.a) (v (side x y t) g.b) = xor (v x g.a) (v x g.b) := by
    have i := signed l t false
    have j := signed r t false
    simp only [Bool.false_xor] at i j
    rw [i,j,xor_exchange]
    simp
  simp only [wire,left,right,eq,pair]

theorem step (h : g.ok D v) (hx : D x) (hy : D y) : ∃ C, Step x y D v g C := by
  by_cases ne : moves x y v g.a = true ∧ moves x y v g.b = true
  · exact double h hx hy ne.1 ne.2
  have pos : moves x y v g.a = false ∨ moves x y v g.b = false := by
    by_cases a : moves x y v g.a = true <;> simp_all
  by_cases eq : moves x y v g.dst = false
  · refine ⟨[],?_,by simp,by simp,by simp,?_⟩
    · have a := Bool.toNat_le (moves x y v g.a |>.not)
      have b := Bool.toNat_le (moves x y v g.b |>.not)
      simp only [List.flatMap_nil,List.length_nil]; omega
    intro z _ u hu l r
    obtain ⟨p,hp,hq⟩ : ∃ p, v u g.a = v (side x y p) g.a ∧
        v u g.b = v (side x y p) g.b := by
      rcases pos with a|b
      · exact ⟨_,l.trans (stay a _ _),r⟩
      exact ⟨_,l,r.trans (stay b _ _)⟩
    exact (gate_agree h hu (inside hx hy p) hp hq).trans (stay eq _ _)
  have f : moves x y v g.dst = true := by simpa using eq
  have lone : ¬(moves x y v g.a = false ∧ moves x y v g.b = false) := by
    rintro ⟨a,b⟩
    have := gate_agree h hx hy (bxor_false145 a) (bxor_false145 b)
    simp [moves,this] at f
  rcases pos with a|b
  · have b : moves x y v g.b = true := by simpa [a] using lone
    refine ⟨[.copy g.b g.dst],by simp [names,a,b,f],
      by simp [linked,List.filter_cons,f],by simp [triple],by simp [names,a,b,f],?_⟩
    intro z yes u hu l r
    have e : z g.b = z g.dst := yes _ List.mem_cons_self
    exact gate_agree h hu (inside hx hy (z g.dst)) (l.trans (stay a _ _)) (e ▸ r)
  have a : moves x y v g.a = true := by simpa [b] using lone
  refine ⟨[.copy g.a g.dst],by simp [names,a,b,f],
    by simp [linked,List.filter_cons,f],by simp [triple],by simp [names,a,b,f],?_⟩
  intro z yes u hu l r
  have e : z g.a = z g.dst := yes _ List.mem_cons_self
  exact gate_agree h hu (inside hx hy (z g.dst)) (e ▸ l) (r.trans (stay b _ _))

end KnuthNet.Agreement
