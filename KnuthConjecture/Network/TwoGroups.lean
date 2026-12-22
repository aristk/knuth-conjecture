import KnuthConjecture.Network.OneControl

set_option autoImplicit false

/-! # Two interchangeable controls and a symmetric group of data inputs -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
    {L R : List (α → Bool)} {u w a b f : α → Bool} {i j : Nat}

def TwoGroups (f u w : α → Bool) (L : List (α → Bool)) :=
  ∀ x y, [u,w].Perm [x,y] → ∀ T, L.Perm T →
    ∃ t : α → α, x ∘ t = u ∧ y ∘ t = w ∧ pull t T = L ∧ f ∘ t = f

theorem TwoGroups.of_perm
    (h : ∀ x y, [u,w].Perm [x,y] → ∀ T, L.Perm T →
      ∃ t : α → α, u ∘ t = x ∧ w ∘ t = y ∧ pull t L = T ∧ f ∘ t = f) :
    TwoGroups f u w L := by
  intro x y xy T p
  obtain ⟨V,hv,lab⟩ := permute_read p p.length_eq.symm
  obtain ⟨t,e,k,r,same⟩ := h _ _ xy _ hv
  refine ⟨t,?_,?_,lab (fun a => a ∘ t) r,same⟩
  all_goals
    rcases perm_two xy with ⟨eq,r'⟩|⟨eq,r'⟩ <;> cases eq <;> cases r' <;> assumption

theorem pair_perm (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    U.Perm (i :: j :: (U.erase i).erase j) :=
  (List.perm_cons_erase hi).trans ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hj)).cons _)

def Model.recode (m : Model D s v U f L) (t : α → α)
    (pm : L.Perm (pull t L)) (out : f ∘ t = f) : Model D s v U f L := by
  refine ⟨m.row ∘ t,fun _ => m.valid _,fun j => m.label j ∘ t,?_,?_,?_⟩
  · have h := pm.trans (m.perm.map (fun x => x ∘ t))
    rw [List.map_map] at h
    exact h
  · intro j hj
    obtain ⟨p,hp⟩ := m.read j hj
    exact ⟨p,fun _ => hp _⟩
  obtain ⟨p,hp⟩ := m.out
  exact ⟨p,fun x => (hp (t x)).trans (congrArg (xor p) (congrFun out x))⟩

def Ends (u w a b x y : α → Bool) : Prop :=
  (x = u ∧ y = w) ∨ (x = u ∧ y = a) ∨ (x = a ∧ y = b)

theorem TwoGroups.locate (h : TwoGroups f u w (a :: b :: L))
    (m : Model D s v U f (u :: w :: a :: b :: L)) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) :
    ∃ r : Model D s v U f (u :: w :: a :: b :: L),
      Ends u w a b (r.label i) (r.label j) ∨ Ends u w a b (r.label j) (r.label i) := by
  have pm := m.perm.trans ((pair_perm hi hj ne).map _)
  let S := a :: b :: L
  let P :=
    ∃ r : Model D s v U f (u :: w :: S), Ends u w a b (r.label i) (r.label j) ∨
      Ends u w a b (r.label j) (r.label i)
  have change (x y) (xy : [u,w].Perm [x,y]) (T) (pt : S.Perm T)
      (k : ∀ t : α → α, x ∘ t = u → y ∘ t = w → pull t T = S →
        Ends u w a b (m.label i ∘ t) (m.label j ∘ t) ∨
        Ends u w a b (m.label j ∘ t) (m.label i ∘ t)) :
      P := by
    obtain ⟨t,e,r,z,same⟩ := h _ _ xy _ pt
    have eq : pull t (x :: y :: T) = u :: w :: S := by
      change x ∘ t :: y ∘ t :: pull t T = _
      rw [e,r,z]
    have perm : (u :: w :: S).Perm (pull t (u :: w :: S)) := by
      have l := (xy.append pt).map (fun x => x ∘ t)
      exact (l.trans (.of_eq eq)).symm
    exact ⟨m.recode t perm same,k t e r z⟩
  have ctrl (x y) (xy : [u,w].Perm [x,y]) (k l)
      (ord : k = i ∧ l = j ∨ k = j ∧ l = i) (hx : x = m.label k)
      (T) (p : (y :: S).Perm (m.label l :: T)) : P := by
    have choose (t : α → α) (e : x ∘ t = u) (r : m.label l ∘ t = w ∨ m.label l ∘ t = a) :
        Ends u w a b (m.label i ∘ t) (m.label j ∘ t) ∨
        Ends u w a b (m.label j ∘ t) (m.label i ∘ t) := by
      rw [hx] at e
      have endp : Ends u w a b (m.label k ∘ t) (m.label l ∘ t) :=
        r.imp (fun g => ⟨e,g⟩) (fun g => .inl ⟨e,g⟩)
      rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl endp
      exact .inr endp
    rcases List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self) with e|mem
    · exact change x y xy S .rfl (fun t hk e' _ => choose t hk (.inl (e ▸ e')))
    classical
    have pe := List.perm_cons_erase mem
    have q := ((p.trans (pe.cons _)).trans (.swap _ _ _)).cons_inv
    exact change x y xy _ q (fun t hk _ ht => choose t hk (.inr (List.cons.inj ht).1))
  rcases first_or_rest pm with ⟨e,p⟩|⟨e,p⟩|⟨V,p,_⟩
  · exact ctrl u w .rfl i j (.inl ⟨rfl,rfl⟩) e _ p
  · exact ctrl u w .rfl j i (.inr ⟨rfl,rfl⟩) e _ p
  rcases first_or_rest p with ⟨e,q⟩|⟨e,q⟩|⟨R,q,_⟩
  · exact ctrl w u (.swap _ _ _) i j (.inl ⟨rfl,rfl⟩) e _ ((q.cons u).trans (.swap _ _ _))
  · exact ctrl w u (.swap _ _ _) j i (.inr ⟨rfl,rfl⟩) e _ ((q.cons u).trans (.swap _ _ _))
  apply change u w .rfl _ q
  intro t _ _ hr
  exact .inl (.inr (.inr ⟨(List.cons.inj hr).1,(List.cons.inj (List.cons.inj hr).2).1⟩))

end KnuthNet.Restriction
