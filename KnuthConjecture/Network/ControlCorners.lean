import KnuthConjecture.Network.CornerCount

set_option autoImplicit false

/-! # The two constant data words with the control turned on -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {g : Box}

def edge (b : Bool) : Quad := (true,b,b,b)

abbrev Panel (D : Domain) (s : Sig) (v : Values) (U : List Nat) :=
  Model D s v U (control true) quad

def corner (m : Panel D s v U) (b : Bool) : Bits := m.row (edge b)

def paired (m : Panel D s v U) : Box → Bool :=
  crossing (corner m false) (corner m true) v

theorem data (m : Panel D s v U) (hi : i ∈ U) (e : m.label i = W) :
    [A,B,C].Perm ((U.erase i).map m.label) :=
  (show quad.Perm (W :: (U.erase i).map m.label) by
    simpa [e] using m.perm.trans ((List.perm_cons_erase hi).map m.label)).cons_inv

theorem values (m : Panel D s v U) (hi : i ∈ U) (e : m.label i = W)
    (hj : j ∈ U) (ne : j ≠ i) : ∃ a ∈ trio, ∀ b t, m.label j (b,t) = a t := by
  have ha := (data m hi e).mem_iff.mpr (List.mem_map_of_mem ((List.mem_erase_of_ne ne).mpr hj))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ha|ha|ha
  · exact ⟨X,by simp [trio],by rw [ha]; intros; rfl⟩
  · exact ⟨Y,by simp [trio],by rw [ha]; intros; rfl⟩
  exact ⟨Z,by simp [trio],by rw [ha]; intros; rfl⟩

theorem switched (m : Panel D s v U) (hi : i ∈ U) (e : m.label i = W)
    (hj : j ∈ U) :
    moves (corner m false) (corner m true) v j = (j != i) := by
  obtain ⟨p,hp⟩ := m.read j hj
  by_cases ne : j = i
  · subst j
    simp [corner,moves,edge,hp,e,W]
  obtain ⟨a,ma,eq⟩ := values m hi e hj ne
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at ma
  rcases ma with rfl|rfl|rfl <;> simp [corner,moves,edge,hp,eq,X,Y,Z,ne]

theorem equality_edge : Edge (control true) quad (edge false) (edge true) := by
  refine ⟨?_,rfl,rfl,?_⟩
  · intro T l
    change T.length = 4 at l
    match T with
    | [a,b,c,d] => exact ⟨(a,b,c,d),rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at l
  rintro ⟨w,x,y,z⟩ fixed out
  have hw : w = true := fixed W List.mem_cons_self rfl
  subst w
  change (!agree3 x y z) = false at out
  simp [agree3] at out
  obtain ⟨rfl,rfl⟩ := out
  cases x
  · exact .inl rfl
  exact .inr rfl

theorem pair_count (m : Panel D s v U)
    (h : Active D s U G v o) (sm : G.length ≤ 5) : 2 ≤ (G.filter (paired m)).length := by
  have l : U.length = 4 := by
    have := m.perm.length_eq.symm
    rw [List.length_map] at this
    exact this
  exact equality_edge.paired m h (by omega)

#print axioms pair_count

end KnuthNet.Restriction.Control
