import KnuthConjecture.Network.EvenPin

set_option autoImplicit false

/-! # Deleting a leaf that is a result

If fixing one specified constraint at a constant forces the whole
assignment, this remains true after deleting any other constraint
whose result occurs nowhere else. -/

namespace KnuthNet.Agreement

open KnuthMatrix

variable {C T : List Rule} {r s : Rule} {U V : List Nat} {f : Sig}
    {i j a b c : Nat} {p q : Bool} {z : Bits}

theorem Pin.live (pin : Pin C U r p) (m : r ∈ C) : U ⊆ C.flatMap names := by
  intro i hi
  apply Classical.byContradiction
  intro no
  have fixed : FixedAt (names r) (set (fun _ => p) i (!p)) p := by
    intro j hj
    have ne : j ≠ i := fun e => no (List.mem_flatMap.mpr ⟨r,m,e ▸ hj⟩)
    simp [set,ne]
  have := pin _ ((constant C p).set no _) fixed i hi
  simp [set] at this

theorem Web.solve (w : Web C U) (m : s ∈ C) (k : uses C (out s) = 1) :
    Solve s (out s) := by
  have cnt := (unique k m (w.output m)).1
  obtain ⟨a,b,c,p,rfl⟩ := w.shape _ m
  have na : a ≠ c := by rintro rfl;simp [out,names,List.count_cons] at cnt <;> omega
  have nb : b ≠ c := by rintro rfl;simp [out,names,List.count_cons] at cnt <;> omega
  exact fun z => ⟨merge p (z a) (z b),by simp [Rule.ok,out,set,na,nb]⟩

theorem Pin.drop (pin : Pin C U r p) (m : r ∈ C) (w : Web C U)
    (n : s ∈ C) (k : uses C (out s) = 1) (ne : r ≠ s) :
    Pin (C.erase s) (U.erase (out s)) r p := by
  intro z hz hold
  obtain ⟨b,hb⟩ := w.solve n k z
  have all : Holds C (set z (out s) b) := by
    intro t ht
    rcases List.mem_cons.mp ((List.perm_cons_erase n).mem_iff.mp ht) with rfl|e
    · exact hb
    exact hz.set (unique k n (w.output n)).2 _ _ e
  have fix : FixedAt (names r) (set z (out s) b) p := by
    intro j hj
    have off : j ≠ out s := fun e => ne (only k n (w.output n) m (e ▸ hj))
    simpa [set,off] using hold _ hj
  intro i hi
  have off : i ≠ out s := fun e => w.nd.not_mem_erase (e ▸ hi)
  simpa [set,off] using pin _ all fix i (List.erase_subset hi)

theorem Pin.inside (pin : Pin C U r p) (m : r ∈ C) (w : Web C U)
    (n : s ∈ C) (k : uses C a = 1) (d : Hits s a b c p) : s = r := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨nb,nc⟩ := d.private_input n k
  let z := set (fun _ => p) a (!p)
  have ok : Holds C z := by
    intro u mu
    by_cases e : u = s
    · subst u; apply d.ok.mpr; simp [z,set,nc,nb,merge]
    exact Rule.transfer (constant C p _ mu) (fun i hi => by
      have off : i ≠ a := fun eq => e (only k n d.read mu (eq ▸ hi))
      simp [z,set,off])
  have still : FixedAt (names r) z p := by
    intro i hi
    have off : i ≠ a := fun eq => ne (only k n d.read m (eq ▸ hi)).symm
    simp [z,set,off]
  have := pin _ ok still _ (w.args n d.read)
  simp [z,set] at this

theorem Pin.together (pin : Pin C U r p) (m : r ∈ C) (w : Web C U)
    (n : s ∈ C) (ne : s ≠ r) : ∃ i ∈ names s, uses C i ≠ 1 := by
  apply Classical.byContradiction
  intro no
  have low (i) (hi : i ∈ names s) : uses C i = 1 :=
    Classical.byContradiction (fun e => no ⟨_,hi,e⟩)
  let z : Bits := fun i => if i ∈ names s then !p else p
  have off {t : Rule} (e : t ∈ C) (diff : t ≠ s) : FixedAt (names t) z p := by
    intro i hi
    have h : i ∉ names s := fun a => diff (only (low _ a) n a e hi)
    simp [z,h]
  have all : Holds C z := by
    intro t ht
    by_cases eq : t = s
    · subst t
      exact Rule.transfer (constant C (!p) _ n) (fun _ hi => by simp [z,hi])
    exact Rule.transfer (constant C p _ ht) (off ht eq)
  have v := pin _ all (off m (Ne.symm ne)) _ (w.args n (w.output n))
  simp [z,w.output n] at v

theorem Pin.two (pin : Pin C U r p) (m : r ∈ C) (w : Web C U)
    (n : s ∈ C) (ne : s ≠ r) :
    ∃ B : List Nat, B.length ≤ 2 ∧ ∀ i ∈ names s, uses C i = 1 → i ∈ B := by
  obtain ⟨i,hi,notone⟩ := pin.together m w n ne
  refine ⟨(names s).erase i,?_,fun j hj k =>
    (List.mem_erase_of_ne (show j ≠ i from fun e => notone (e ▸ k))).mpr hj⟩
  rw [List.length_erase_of_mem hi]
  obtain ⟨a,b,c,b',rfl⟩ := w.shape _ n
  simp [names]

/-- Two such constraints with opposite blocking values would cover
    every leaf that is read as an input. Eliminate a result outside
    the two constraints and the shortage only increases. -/
theorem incompatible (w : Web C U) (l : 3 * C.length + 5 ≤ 2 * U.length)
    (m : r ∈ C) (n : s ∈ C) (ne : r ≠ s)
    (a : Pin C U r false) (b : Pin C U s true) : False := by
  induction e : C.length using Nat.strongRecOn generalizing C U with
  | ind k ih =>
    subst k
    obtain ⟨L,hL,pL⟩ := b.two n w m ne
    obtain ⟨R,hR,pR⟩ := a.two m w n (Ne.symm ne)
    have bound := w.many (a.live m)
    have nd : (leaves C U).Nodup := w.nd.filter _
    obtain ⟨i,hi,off⟩ := member_elsewhere nd (L := L ++ R)
      (by rw [List.length_append];omega)
    obtain ⟨mi,li⟩ := List.mem_filter.mp hi
    have low : uses C i = 1 := eq_of_beq li
    obtain ⟨t,mt,hit⟩ := List.mem_flatMap.mp (a.live m mi)
    have rt : r ≠ t := fun eq => off (List.mem_append_left _ (pL i (eq.symm ▸ hit) low))
    have st : s ≠ t := fun eq => off (List.mem_append_right _ (pR i (eq.symm ▸ hit) low))
    have outEq : i = out t := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨x,y,p,d⟩ := w.role mt hit diff
      cases p
      · exact rt (a.inside m w mt low d).symm
      exact st (b.inside n w mt low d).symm
    subst i
    have rem := w.drop (unique low mt hit).2
    have lc := List.length_erase_of_mem mt
    have lu := List.length_erase_of_mem mi
    have := List.length_pos_of_mem mt
    exact ih _ (by rw [lc];omega) rem (by omega)
      ((List.mem_erase_of_ne rt).mpr m) ((List.mem_erase_of_ne st).mpr n)
      (a.drop m w mt low rt) (b.drop n w mt low st) rfl

theorem Mark.alone (t : Mark C r p) (h : Core C U f) (n : s ∈ C)
    (u : uses C i = 1) (d : Hits s i b c q) : s = r := by
  by_cases e : p = q
  · subst q;exact (t.pin h).inside t.1 h.web n u d
  have l := h.short
  rw [h.web.length] at l
  have pp := t.pin h
  have qq := Mark.pin (r := s) (p := q) ⟨n,i,b,c,d,u⟩ h
  apply Classical.byContradiction
  intro ne
  cases p <;> cases q
  · contradiction
  · exact incompatible h.web l t.1 n (Ne.symm ne) pp qq
  · exact incompatible h.web l n t.1 ne qq pp
  contradiction

end KnuthNet.Agreement
