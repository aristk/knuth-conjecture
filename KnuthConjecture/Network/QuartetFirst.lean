import KnuthConjecture.Network.FirstCost
import KnuthConjecture.Network.QuartetMerge
import KnuthConjecture.Network.QuartetSwitch

set_option autoImplicit false

/-! # The first gate when three signs of the positive quartet are read -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}

theorem outside_rows (c) : Rows (pos c) Q V data := by
  intro q det
  have eq {a b d e : Bool} (h : q a b = q d e) (x : Trio) :
      pos c (a,b,x) = pos c (d,e,x) := by
    apply det
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact h
    simp only [data,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> rfl
  rcases three_values (fun p : Bool × Bool => q p.1 p.2)
    (false,false) (false,true) (true,true) with h|h|h
  · have := eq h (false,false,true)
    cases c <;> contradiction
  · have := eq h (false,false,false)
    cases c <;> contradiction
  cases c
  · have := eq h (false,false,true)
    contradiction
  have := eq h (false,false,false)
  contradiction

theorem once (m : Model D s v U (pos c) quint) (h : Active D s U (g :: G) v o)
    (hi : i ∈ U) (read : g.reads i) (ei : m.label i = Q) (len : G.length ≤ 6) :
    i ∉ refs G o :=
  m.once h hi read len (R := V :: data) (by rw [ei];exact .rfl) (side c)
    ⟨false,by rw [ei];intros;rfl⟩ (zero_price c)

theorem private_second (m : Model D s v U (pos c) quint) (h : Active D s U (g :: G) v o)
    (hj : j ∈ U) (read : g.reads j) (ej : m.label j = V) (len : G.length ≤ 6) :
    j ∉ refs G o := by
  let t (r : Quint) : Quint := (V r,Q r,r.2.2)
  have same : pos c ∘ t = pos c := by
    funext ⟨u,v,x,y,z⟩
    change task false c (v,u,x,y,z) = task false c (u,v,x,y,z)
    rw [score,score,Int.add_left_comm (signZ v)]
  let n := m.recode t (.swap _ _ _) same
  apply once n h hj read _ len
  change m.label j ∘ t = Q
  rw [ej]
  rfl

theorem disjoint (m : Model D s v U (pos c) quint) (h : Active D s U (g :: G) v o)
    (ord : Order g i j) (ei : m.label i = Q) (ej : m.label j = V) (len : G.length ≤ 6) :
    False := by
  obtain ⟨hi,hj,ne⟩ := ord.mem h
  have l := once m h hi ord.read.1 ei len
  have r := private_second m h hj ord.read.2 ej len
  have := ord.both m h ei ej .rfl l r ((outside_rows c).join (d := 7))
  omega

theorem one_data (m : Model D s v U (pos c) quint) (h : Active D s U (g :: G) v o)
    (ord : Order g i j) (ei : m.label i = Q) (ej : m.label j = F) (len : G.length ≤ 6) :
    False := by
  have l := once m h (ord.mem h).1 ord.read.1 ei len
  suffices 7 ≤ G.length by omega
  apply ord.left m h ei ej (R := V :: data) .rfl l
  intro q op _ det
  rcases op with rfl|⟨a,b,rfl⟩
  · exact changed_price c
  apply (mixed_words c b).elim
  apply det
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · simp [pair,corner,F,A,X]
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (show t ∈ pull (@Prod.snd Bool Quad) quad from ht)
  rfl

theorem two_data (m : Model D s v U (pos c) quint) (h : Active D s U (g :: G) v o)
    (ord : Order g i j) (ei : m.label i = F) (ej : m.label j = H) (len : G.length ≤ 6)
    (mode : c = true ∨ g.conj = false) : False := by
  obtain ⟨q,_,op,gate⟩ := ord.binary m h ei ej
  rcases mode with rfl|sum
  · have := m.remaining h h.nd (fun _ x => x) (fun _ x _ => x) m.perm gate (fun _ => data_gate q)
    omega
  have := m.kill h merge (available c) gate ⟨false,by
    intro x
    rw [op sum]
    exact Bool.xor_self _⟩
  cases c <;> simp at this <;> omega

theorem first (m : Model D s v U (pos c) quint) (h : Active D s U (g :: G) v o)
    (len : G.length ≤ 6) (mode : c = true ∨ g.conj = false) : False := by
  obtain ⟨r,er⟩ := (symm false c).locate m h.chain.1 h.chain.2.1 (h.different g List.mem_cons_self)
  have no (i j) (ord : Order g i j) (e : Ends Q V F H (r.label i) (r.label j)) : False := by
    rcases e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact disjoint r h ord a b len
    · exact one_data r h ord a b len
    exact two_data r h ord a b len mode
  exact er.elim (no _ _ (.inl ⟨rfl,rfl⟩)) (no _ _ (.inr ⟨rfl,rfl⟩))

theorem positive_free : Lower (pos true) quint 8 := by
  have chg := (seven_or_more true).changes
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨g,H,r,h,le⟩ := m.start chg (pos_ess true).missing ch snd ans nd lt (by decide)
  exact first m h (by omega) (.inl rfl)

#print axioms first
#print axioms positive_free

end KnuthNet.Restriction.Block
