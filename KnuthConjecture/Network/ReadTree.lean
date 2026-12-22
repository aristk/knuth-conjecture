import KnuthConjecture.Network.FirstPair

set_option autoImplicit false

/-! # A formula with one distinguished input

The list records the other leaves with multiplicities. The separate
counter records uses of the distinguished input. Gates and output
phases are unrestricted. A program with no repeated gate output
unfolds to a tree with precisely the given leaf counts.
-/

namespace KnuthNet.Restriction

open KnuthMatrix TableSearch

variable {α β : Type} {L R T : List (α → Bool)} {a b c f : α → Bool} {k d : Nat}

inductive Tree (c : α → Bool) : List (α → Bool) → Nat → (α → Bool) → Prop
  | leaf (a : α → Bool) (u : Bool → Bool) : Tree c [a] 0 (u ∘ a)
  | mark (u : Bool → Bool) : Tree c [] 1 (u ∘ c)
  | fork {L R T : List (α → Bool)} {k d : Nat} {a b : α → Bool}
      (q : Bool → Bool → Bool) (left : Tree c L k a) (right : Tree c R d b)
      (hp : T.Perm (L ++ R)) : Tree c T (k+d) (pair q a b)

theorem Tree.map (h : Tree c L k f) (u : Bool → Bool) : Tree c L k (u ∘ f) := by
  cases h with
  | leaf a r => exact .leaf a (u ∘ r)
  | mark r => exact .mark (u ∘ r)
  | fork q x y p => exact .fork (fun i j => u (q i j)) x y p

theorem Tree.perm (h : Tree c L k f) (hp : L.Perm T) : Tree c T k f := by
  cases h with
  | leaf a r => rw [List.perm_singleton.mp hp.symm]; exact .leaf _ _
  | mark r => rw [List.perm_nil.mp hp.symm]; exact .mark _
  | fork q x y p => exact .fork q x y (hp.symm.trans p)

theorem Tree.pull (h : Tree c L k f) (t : β → α) :
    Tree (c ∘ t) (Restriction.pull t L) k (f ∘ t) := by
  induction h with
  | leaf a u => exact .leaf (a ∘ t) u
  | mark u => exact .mark u
  | fork q _ _ p ih jh =>
    refine .fork q ih jh ?_
    unfold Restriction.pull
    rw [← List.map_append]
    exact p.map _

namespace Tree

variable {D : Domain} {s : Sig} {v : Values} {W U : List Nat} {G : Program}
    {i j o : Nat} {row : α → Bits}

private inductive Forest (c : α → Bool) (v : Values) (row : α → Bits) :
    List Nat → List (α → Bool) → Nat → Prop
  | nil : Forest c v row [] [] 0
  | cons {W : List Nat} {i : Nat} {L R : List (α → Bool)} {k d : Nat}
      (h : Tree c L k (fun x => v (row x) i)) (t : Forest c v row W R d) :
      Forest c v row (i :: W) (L ++ R) (k+d)

private theorem Forest.pop (h : Forest c v row W L k) (hi : i ∈ W) :
    ∃ V A B m n, W.Perm (i :: V) ∧ L.Perm (A ++ B) ∧ k = m+n ∧
      Tree c A m (fun x => v (row x) i) ∧ Forest c v row V B n := by
  induction h with
  | nil => contradiction
  | @cons W j J R d k t _ ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_,_,_,_,_,.rfl,.rfl,rfl,t,by assumption⟩
    obtain ⟨V,A,B,m,n,hp,he,hk,u,l⟩ := ih hi
    refine ⟨_,_,_,_,_,(hp.cons _).trans (.swap _ _ _),?_,by omega,u,.cons t l⟩
    refine (he.append_left J).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

private theorem Forest.run (ok : ∀ x, D (row x)) (h : Forest c v row W L k)
    (chain : Chain U G o) (sound : Sound D v G)
    (perm : (W ++ ids G).Perm (refs G o)) :
    Tree c L k (fun x => v (row x) o) := by
  induction G generalizing W U L k with
  | nil =>
    simp only [ids,List.map_nil,List.append_nil,refs] at perm
    have := List.perm_singleton.mp perm
    subst W
    cases h with
    | cons t h => cases h; simpa using t
  | cons g G ih =>
    have ha := perm.mem_iff.mpr (show g.a ∈ refs (g::G) o from List.mem_cons_self)
    obtain ⟨V,A,T,m,n,hp,he,hk,t,l⟩ := h.pop
      ((List.mem_append.mp ha).resolve_right (chain.sep chain.1))
    have step := ((hp.append_right _).symm.trans perm).cons_inv
    have hb := step.mem_iff.mpr (show g.b ∈ g.b :: refs G o from List.mem_cons_self)
    obtain ⟨Z,B,R,p,q,hz,hr,hn,u,r⟩ := l.pop
      ((List.mem_append.mp hb).resolve_right (chain.sep chain.2.1))
    have ps : ((g.dst :: Z) ++ ids G).Perm (refs G o) :=
      List.perm_middle.symm.trans (((hz.append_right _).symm.trans step).cons_inv)
    have node : Tree c (A ++ B) (m+p) (fun x => v (row x) g.dst) := by
      have op := sound.head
      unfold Box.ok Op at op
      split at op
      · obtain ⟨a,b,e⟩ := op
        obtain ⟨d,hd⟩ := e.phase
        rw [show (fun x => v (row x) g.dst) = pair (fun i j => xor d (corner a b i j))
          (fun x => v (row x) g.a) (fun x => v (row x) g.b) from funext fun _ => hd _ (ok _)]
        exact .fork _ t u .rfl
      obtain ⟨d,hd⟩ := op.phase
      rw [show (fun x => v (row x) g.dst) = pair (fun i j => xor d (xor i j))
        (fun x => v (row x) g.a) (fun x => v (row x) g.b) from funext fun _ => hd _ (ok _)]
      exact .fork _ t u .rfl
    rw [hk,hn,← Nat.add_assoc]
    apply (ih (.cons node r) chain.2.2.2 sound.tail ps).perm
    rw [List.append_assoc]
    exact ((hr.append_left _).symm.trans he.symm)

private theorem start (m : Model D s v U f L) (sub : W ⊆ U) :
    Forest c v m.row W (W.map m.label) 0 := by
  induction W with
  | nil => exact .nil
  | cons i W ih =>
    obtain ⟨p,hp⟩ := m.read i (sub List.mem_cons_self)
    have t : Tree c [m.label i] 0 (fun x => v (m.row x) i) := by
      rw [show (fun x => v (m.row x) i) = xor p ∘ m.label i from funext hp]
      exact .leaf _ _
    exact .cons t (ih (fun _ hm => sub (List.mem_cons_of_mem _ hm)))

theorem repeated (m : Model D s v U f L) (h : Active D s U G v o)
    (hi : i ∈ U) (perm : (i :: (U ++ ids G)).Perm (refs G o)) :
    Tree (m.label i) ((U.erase i).map m.label) 2 f := by
  obtain ⟨p,hp⟩ := m.read i hi
  have t : Tree (m.label i) [] 1 (fun x => v (m.row x) i) := by
    rw [show (fun x => v (m.row x) i) = xor p ∘ m.label i from funext hp]
    exact .mark _
  have tree := (Forest.cons t (.cons t (start m (W := U.erase i) List.erase_subset))).run
    m.valid h.chain h.sound ((((List.perm_cons_erase hi).symm.append_right _).cons i).trans perm)
  obtain ⟨b,hb⟩ := h.result.symm.phase
  obtain ⟨a,ha⟩ := m.out
  have eq : f = xor (xor b a) ∘ (fun x => v (m.row x) o) := by
    funext x
    have e := hb _ (m.valid x)
    simp only [wire,ha] at e
    simp only [Function.comp_apply, e, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have t' := tree.map (xor (xor b a))
  rw [← eq] at t'
  exact t'

end Tree

end KnuthNet.Restriction
