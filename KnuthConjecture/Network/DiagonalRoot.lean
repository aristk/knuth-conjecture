import KnuthConjecture.Network.MixedRow

set_option autoImplicit false

/-! # An XOR at the output would leave the second restriction quadratic -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

variable {E : Cost} {a b d t : Signal} {p q r : Bool → Bool → Bool}

theorem Planar.quad {f : TB} (h : Planar f) : Quadratic f := by
  have e : f = pair (fun i j => f (i,j,false)) X Y := funext fun ⟨i,j,k⟩ => h i j k
  exact e.symm ▸ (Linear.input (a := X) (by simp [trio])).binary
    (Linear.input (a := Y) (by simp [trio])) _

theorem same_gate (h : Gate E (same X) (same Y) t) (p : Bool → Bool → Bool)
    (e : ∀ i j k, t.1 (i,j,k) = p i j) (both : BothArgs p) :
    ∃ u v, May E X u ∧ May E Y v ∧ ∀ i j k, t.2 (i,j,k) = p (u i) (v j) := by
  obtain ⟨g,eg,og⟩ := h.normal
  have he : g = p := funext fun i => funext fun j => (eg (i,j,false)).symm.trans (e _ _ _)
  subst g
  obtain ⟨u,v,hu,hv,eq⟩ := og both
  exact ⟨u,v,hu,hv,fun _ _ _ => eq _⟩

theorem xor_branch (h : Gate E (same X) (same Y) t)
    (flat : Planar b.1) (k : Gate E (same Z) t d)
    (er : ∀ x, maj x = r (b.1 x) (d.1 x))
    (open_row : ∀ i, r i false ≠ r i true) : Linear t.2 := by
  obtain ⟨q,eq⟩ := k.base
  have f := faces_of_gates flat h.planar.1 (q := q) eq er
  let T i j := t.1 (i,j,false)
  have st (i) : q false (T i i) = q true (T i i) := by
    apply Classical.byContradiction
    intro ne
    have e := rigid ne ((f.diag i false).trans (f.diag i true).symm)
    exact open_row _ ((e _).trans (e _).symm)
  have flip (i) : T i i = !T false true := by
    apply Bool.eq_not_of_ne
    intro e
    have v := st i
    rw [e] at v
    exact f.slope false v
  let p := fun i j => xor (!T false true) (xor i j)
  have val (i j k) : t.1 (i,j,k) = p i j := by
    rw [h.planar.1 i j k]
    change T i j = _
    by_cases ne : i = j
    · subst j; simp [p,flip]
    rw [Bool.eq_not_of_ne (Ne.symm ne)]
    have v : T i (!i) = T false true := by
      cases i
      · rfl
      exact f.shared.1.symm
    rw [v]
    simp [p]
  have both : BothArgs p := ⟨⟨false,by simp [p]⟩,⟨false,by simp [p]⟩⟩
  obtain ⟨u,v,_,_,alt⟩ := same_gate h p val both
  rw [show t.2 = xor (!T false true) ∘ pair xor (u ∘ X) (v ∘ Y)
    from funext fun ⟨i,j,l⟩ => alt i j l]
  exact (((Linear.input (by simp [trio])).map _).add ((Linear.input (by simp [trio])).map _)).map _

theorem corner_root (h : Gate E (same X) (same Y) t) (l : From E (plane t) b)
    (k : Gate E (same Z) t d) (w : Root E b d threshold) :
    ∃ i j p u v s, (∀ x, maj x = xor p (corner i j (b.1 x) (d.1 x))) ∧
      May E b.1 u ∧ May E d.1 v ∧ May E maj s ∧
      ∀ x, disj x = s (xor p (corner i j (u (b.2 x)) (v (d.2 x)))) := by
  obtain ⟨r,er,alt⟩ := w.normal basic_cost.changes
  obtain ⟨f,g⟩ := From.planar h l
  obtain ⟨q,eq⟩ := k.base
  have ff := faces_of_gates f h.planar.1 (q := q) eq er
  have both : BothArgs r := by
    refine ⟨?_,⟨_,ff.output false⟩⟩
    apply Classical.byContradiction
    intro he
    have e (i j) : r i j = r false j := by
      cases i
      · rfl
      exact Eq.symm (Classical.byContradiction fun c => he ⟨j,c⟩)
    have first : From E basic t := ⟨_,by simp [basic],_,by simp [basic],h⟩
    apply first.not_full
    exact full_maj.remove (a := Z) (by simp [trio]) (fun i j => r false (q i j))
      (by intro x;change threshold.1 x = _;rw [er,eq,e];rfl)
  obtain ⟨u,v,s,m,n,o,high⟩ := alt both
  rcases binary_shape r with ⟨_,e⟩|⟨_,e⟩|⟨p,e⟩|⟨i,j,p,e⟩
  · obtain ⟨i,hi⟩ := both.2
    exact (hi (by rw [e,e])).elim
  · obtain ⟨j,hj⟩ := both.1
    exact (hj (by rw [e,e])).elim
  · have tg := xor_branch h f k er (by intro i;rw [e,e];simp)
    obtain ⟨a,ea⟩ := k.alt
    have dg : Quadratic d.2 := by
      rw [show d.2 = pair a Z t.2 from funext ea]
      exact (Linear.input (by simp [trio])).binary tg _
    apply not_disj.elim
    rw [show disj = s ∘ xor p ∘ pair xor (u ∘ b.2) (v ∘ d.2) from
      funext fun x => (high x).trans (congrArg s (e _ _))]
    exact (((g.quad.map _).add (dg.map _)).map _).map _
  exact ⟨i,j,p,u,v,s,fun x => (er x).trans (e _ _),m,n,o,
    fun x => (high x).trans (congrArg s (e _ _))⟩

end KnuthNet.Restriction.Edit
