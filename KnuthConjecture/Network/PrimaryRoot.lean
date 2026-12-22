import KnuthConjecture.Network.TrioInputs

set_option autoImplicit false

/-! # A primary cannot feed the final gate

If one input to the last gate is a primary, the gate must be XOR
on the majority restriction. The other input still has odd weight
on every face. Its other restriction is quadratic. -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

def threshold : Signal := (maj,disj)

variable {E : Cost} {a b d t f u : Signal} {L : List Signal} {n : Nat}

theorem From.use (h : From E L a) (low : Lower f.1 (L.map Prod.fst) (n+1)) :
    Lower f.1 ((a :: L).map Prod.fst) n := by
  obtain ⟨_,i,_,j,g⟩ := h
  obtain ⟨q,e⟩ := g.base
  exact advance low (List.mem_map_of_mem i) (List.mem_map_of_mem j) q e

theorem Root.no_short (h : Root E a b f) (low : Lower f.1 (L.map Prod.fst) 2)
    (ma : a ∈ L) (mb : b ∈ L) : False := by
  obtain ⟨d,g,_,_,e,_,_⟩ := h
  exact finish3 ((show From E L d from ⟨_,ma,_,mb,g⟩).use low)
    (a := d.1) List.mem_cons_self _ (congrFun e)

theorem basic_cost : Lower threshold.1 (basic.map Prod.fst) 4 := majority

theorem last_cost (first : From E basic t) (next : From E (t :: basic) b)
    (last : From E (b :: t :: basic) d) :
    Lower threshold.1 ((d :: b :: t :: basic).map Prod.fst) 1 :=
  last.use (next.use (first.use basic_cost))

theorem exclude_primary (first : From E basic t) (next : From E (t :: basic) b)
    (last : From E (b :: t :: basic) d) (ha : a ∈ basic)
    (hu : u ∈ d :: b :: t :: basic) (h : Root E a u threshold) : False := by
  obtain ⟨q,e,op⟩ := h.normal basic_cost.changes
  have one := (basic_in ha).1
  have two := (basic_in ha).2
  have full : Full threshold.1 := full_maj
  have ufull : Full u.1 := full.remove one q e
  have able : From E (b :: t :: basic) u := by
    rcases List.mem_cons.mp hu with rfl|e
    · exact last
    exact .copy e
  have quad := first.third next able ufull
  have tr : ∀ i j, q i j = xor (q i false) j := fun i => phase (full.transmit one e i)
  have both : BothArgs q := by
    refine ⟨⟨false,?_⟩,⟨false,full.transmit one e false⟩⟩
    intro id
    apply finish3 (last_cost first next last) (a := u.1) (List.mem_map_of_mem hu) (q true)
    intro x
    rw [e,tr (a.1 x),tr true (u.1 x)]
    cases a.1 x <;> simp only [id]
  obtain ⟨x,y,z,_,_,_,out⟩ := op both
  have l := (Linear.input two).map (fun i => q (x i) false)
  have k := (l.quadratic.add (quad.map y)).map z
  apply not_disj
  have eq : disj = z ∘ pair xor ((fun i => q (x i) false) ∘ a.2) (y ∘ u.2) :=
    funext fun _ => (out _).trans (congrArg z (tr _ _))
  rw [eq]
  exact k

#print axioms exclude_primary

end KnuthNet.Restriction.Edit
