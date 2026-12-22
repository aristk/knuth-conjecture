import KnuthConjecture.Network.MajorityLevel

set_option autoImplicit false

/-! # A single extra literal cannot make the majority slice an AND of affine inputs -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

variable {f g h m n : Fn} {b p q : Bool}

def Near (m : Fn) := ∃ r, Literal r ∧ Const (add goal (add m r))

theorem Near.change (hr : Const (add goal (add m f))) {t v} (e : f t = f v)
    (diff : goal t ≠ goal v) : m t ≠ m v := by
  obtain ⟨_,h⟩ := hr
  intro eq
  have he := (h t).trans (h v).symm
  simp only [add,eq,e,Bool.xor_left_inj] at he
  exact diff he

theorem Near.mixed (hm : Near m) (u z p) : ∃ x, m (u,x,!z,z) = p := by
  obtain ⟨r,l,h⟩ := hm
  have ne := Near.change h (l.lin.still u false true (!z) z) (by rw [Majority.mixed,Majority.mixed];simp)
  by_cases eq : m (u,false,!z,z) = p
  · exact ⟨false,eq⟩
  exact ⟨true,(Bool.eq_not_of_ne ne.symm).trans (by rw [Bool.eq_not_of_ne eq,Bool.not_not])⟩

theorem Near.equal (hm : Near m) (p) : ∃ u z, m (u,false,z,z) = p := by
  have alt (u z) (e : m (false,false,false,false) ≠ m (u,false,z,z)) :
      ∃ u z, m (u,false,z,z) = p := by
    by_cases h : m (false,false,false,false) = p
    · exact ⟨false,false,h⟩
    exact ⟨u,z,(Bool.eq_not_of_ne e.symm).trans (by rw [Bool.eq_not_of_ne h,Bool.not_not])⟩
  obtain ⟨_,⟨a,r,mem,rfl⟩,h⟩ := hm
  rcases mem with rfl|rfl|rfl|rfl
  · exact alt false true (Near.change h rfl (by rw [same,same];decide))
  all_goals exact alt true false (Near.change h rfl (by rw [same,same];decide))

theorem Near.span (hm : Near m) (l : Lin f) (pin : Pinned m p f) : Const f := by
  obtain ⟨a,r,s,e⟩ := l
  obtain ⟨d,h⟩ := pin
  have eq (u z) : xor (a u) (xor (r (!z)) (s z)) = d := by
    obtain ⟨x,hx⟩ := hm.mixed u z p
    exact (e _ _ _ _).symm.trans (h _ hx)
  obtain ⟨u,z,hz⟩ := hm.equal p
  have both : r z = r (!z) := Bool.xor_left_inj.mp (Bool.xor_right_inj.mp
    (((e _ _ _ _).symm.trans (h _ hz)).trans (eq u z).symm))
  have er (y) : r y = r z := by
    by_cases k : y = z
    · rw [k]
    rw [Bool.eq_not_of_ne k,both]
  refine ⟨d,?_⟩
  rintro ⟨v,x,y,w⟩
  rw [e,er y,← er (!w),eq]

theorem Near.not_linear (hm : Near m) (b) : ¬Lin (cut b m) := by
  obtain ⟨r,l,c⟩ := hm
  intro line
  apply Majority.not_linear b
  have off : Const (cut b (add goal (add m r))) := by
    obtain ⟨p,hp⟩ := c
    exact ⟨p,fun _ => hp _⟩
  rw [cut_add,cut_add,l.lin.cut_eq] at off
  have := off.lin.add (line.add l.lin)
  rwa [show add (add (cut b goal) (add (cut b m) r)) (add (cut b m) r) = cut b goal
    from funext fun _ => by simp [add]] at this

#print axioms Near.span

end KnuthNet.Restriction.Majority
