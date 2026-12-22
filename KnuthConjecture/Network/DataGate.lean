import KnuthConjecture.Network.FirstPrivate
import KnuthConjecture.Network.MarkedPair

set_option autoImplicit false

/-! # Data inputs can only enter XORs below the claimed cost -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}
variable {k : Nat} {t : Box}

theorem separate (m : Model D s v U (neg c) quint) (h : Active D s U G v o)
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) (ei : m.label i ∈ data) (ej : m.label j ∈ data)
    (one : (refs G o).count i = 1) (hg : g ∈ G) (hr : g.reads i) (hs : g.reads j) :
    g.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro hand
  obtain ⟨r,l,w⟩ := (symm true c).choose m ei ej (fun id => ne (m.injective distinct hi hj id))
  obtain ⟨a,b,d,f⟩ := Box.and_phases (h.sound g hg) hand hr hs ne
  obtain ⟨p,hp⟩ := r.read j hj
  rw [w] at hp
  let z := xor p b
  let t (x : Bool) : Quint := (true,true,x,z,!z)
  have change : neg c (t false) ≠ neg c (t true) := by
    unfold t
    rw [formula,formula]
    cases z <;> cases c <;> intro k <;> contradiction
  have pm : quint.Perm [r.label i,Q,V,H,J] := by
    rw [l]
    exact List.perm_middle (l₁ := [Q,V])
  apply r.discriminate h hi pm hg hr one change (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> rfl)
  rw [f _ (r.valid _),f _ (r.valid _)]
  simp [hp,t,H,B,Y,z]

theorem meet_data (m : Model D s v U (neg c) quint) (h : Active D s U G v o)
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) (ei : m.label i ∈ data) (ej : m.label j ∈ data)
    (small : G.length < 4 + fee c) (many : 3 ≤ (refs G o).count i + (refs G o).count j)
    (hg : g ∈ G) (hand : g.conj = true) (hr : g.reads i) :
    (refs G o).count i = 2 ∧ ∃ t ∈ G, t.reads i ∧ t.reads j ∧ t ≠ g := by
  obtain ⟨_,_,_,cost,_⟩ := data_cost m h hi hj ne ei ej false
  have := List.count_pos_iff.mpr (h.used _ hj)
  obtain ⟨r,e,k⟩ := (symm true c).choose m ei ej (fun id => ne (m.injective distinct hi hj id))
  have p : quint.Perm [r.label i,r.label j,Q,V,J] := by
    rw [e,k]
    exact (List.perm_append_comm (l₁ := [Q,V]) (l₂ := [F,H])).append_right [J]
  obtain ⟨t,ht,ri,rj⟩ := Lower.meet (remaining c) r h hi hj ne p
    (by rw [e];intros;rfl) (fun b => ⟨!b,by rw [k];intros;rfl⟩) (by omega) hg hand hr
  have pos := List.count_pos_iff.mpr (h.used _ hi)
  have two : (refs G o).count i = 2 := by
    by_cases one : (refs G o).count i = 1
    · have eq := (sole_of_count hg hr one).only t ht ri
      have := separate m h hi hj ne ei ej one ht ri rj
      exact (Bool.false_ne_true (this.symm.trans (eq ▸ hand))).elim
    omega
  have zero := separate m h hj hi ne.symm ej ei (by omega) ht rj ri
  exact ⟨by omega,t,ht,ri,rj,fun eq => Bool.false_ne_true (zero.symm.trans (eq ▸ hand))⟩

theorem repeated_xor (m : Model D s v U (neg c) quint) (h : Active D s U G v o)
    (hi : i ∈ U) (ei : m.label i ∈ data) (small : G.length < 4 + fee c)
    (many : 2 ≤ (refs G o).count i) (hg : g ∈ G) (hr : g.reads i) : g.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro hand
  obtain ⟨r,e,_⟩ := (symm true c).single m ei
  obtain ⟨j,hj,b⟩ := List.mem_map.mp (r.perm.mem_iff.mp
    (show H ∈ quint by change H ∈ [Q,V,F,H,J]; simp))
  obtain ⟨k,hk,d⟩ := List.mem_map.mp (r.perm.mem_iff.mp
    (show J ∈ quint by change J ∈ [Q,V,F,H,J]; simp))
  have ij : i ≠ j := by
    intro eq
    have := e.symm.trans (eq.symm ▸ b : r.label i = H)
    exact Bool.false_ne_true (congrFun this (false,false,false,true,false))
  have ik : i ≠ k := by
    intro eq
    have := e.symm.trans (eq.symm ▸ d : r.label i = J)
    exact Bool.false_ne_true (congrFun this (false,false,false,false,true))
  have jk : j ≠ k := by
    intro eq
    have := b.symm.trans (eq.symm ▸ d : r.label j = J)
    exact Bool.false_ne_true (congrFun this (false,false,false,false,true))
  have := List.count_pos_iff.mpr (h.used _ hj)
  have := List.count_pos_iff.mpr (h.used _ hk)
  obtain ⟨cnt,t,ht,ri,rj,ne⟩ := meet_data r h hi hj ij (by simp [e,data]) (by simp [b,data])
    small (by omega) hg hand hr
  obtain ⟨_,u,hu,si,sk,nu⟩ := meet_data r h hi hk ik (by simp [e,data]) (by simp [d,data])
    small (by omega) hg hand hr
  have eq := two_only hg hr (Nat.le_of_eq cnt) ht ri ne hu si nu
  subst u
  rcases Box.inputs ri rj ij with ⟨a,b⟩|⟨a,b⟩ <;> rcases sk with e|e
  · exact ik (e.trans a).symm
  · exact jk (e.trans b).symm
  · exact jk (e.trans a).symm
  exact ik (e.trans b).symm

theorem data_xor (m : Model D s v U (neg c) quint) (h : Active D s U (t :: G) v o)
    (hi : i ∈ U) (ei : m.label i ∈ data) (small : (t :: G).length < 4 + fee c)
    (hg : g ∈ t :: G) (hr : g.reads i) : g.conj = false := by
  obtain ⟨j,hj,many⟩ := some_repeated m h
  by_cases ne : i = j
  · subst j
    exact repeated_xor m h hi ei small many hg hr
  have ej : m.label j ∈ data := by
    have mem : m.label j ∈ Q :: V :: data := m.perm.mem_iff.mpr (List.mem_map_of_mem hj)
    rcases List.mem_cons.mp mem with x|mem
    · have := control_once m h hj (.inl x) small
      omega
    rcases List.mem_cons.mp mem with x|mem
    · have := control_once m h hj (.inr x) small
      omega
    exact mem
  apply Bool.eq_false_iff.mpr
  intro hand
  have := List.count_pos_iff.mpr (h.used _ hi)
  have := (meet_data m h hi hj ne ei ej small (by omega) hg hand hr).1
  obtain ⟨_,_,_,cost,_⟩ := data_cost m h hi hj ne ei ej false
  omega

#print axioms data_xor

end KnuthNet.Restriction.Block
