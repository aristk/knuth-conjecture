import KnuthConjecture.Network.ColorRules
import KnuthConjecture.Network.Tidy

set_option autoImplicit false

/-! # Solvent normalization with row colors -/

namespace KnuthNet

open KnuthMatrix

variable {X Y P Q Z L W : List Nat} {R S I J : Rows} {r s : Row} {q p : Nat} {D : Domain}
    {v : Values}

structure ColorReduction (D : Domain) (v : Values) (X Y : List Nat) (R : Rows) (P Z : List Nat)
    (S : Rows) (Q : List Nat) : Prop extends Simplifies D v X Y R P Z S Q where
  paid : Solvent Z S Q
  test : RowTest D v X R S

namespace ColorReduction

theorem refl (h : Lin X Y R P) (hv : Holds D v R) (hp : Solvent Y R P) :
    ColorReduction D v X Y R P Y R P := ⟨.refl h hv,hp,.refl⟩

variable (h : ColorReduction D v X Y R P Z S Q)
include h

theorem perm (hp : S.Perm I) : ColorReduction D v X Y R P Z I Q :=
  ⟨h.toSimplifies.perm hp,fun _ e => by rw [← (hp.flatten.append_right Q).count_eq];exact h.paid _ e,
    h.test.trans (.perm hp)⟩

omit h in
theorem row (k : ColorReduction D v X Y R P Z (r::S) Q) (hp : r.Perm s) :
    ColorReduction D v X Y R P Z (s::S) Q := by
  refine ⟨k.toSimplifies.row hp,?_,k.test.trans (.row hp)⟩
  intro i hi
  rw [← (show ((r::S).flatten ++ Q).Perm ((s::S).flatten ++ Q) from
    (hp.append_right _).append_right _).count_eq]
  exact k.paid _ hi

omit h in
theorem one (k : ColorReduction D v X Y R P Z ([q] :: S) Q) (hq : q ∈ Z) :
    ∃ W J L, ColorReduction D v X Y R P W J L ∧ size J < size R := by
  obtain ⟨hl,hc⟩ := k.lin.short_one hq
  have hf := k.holds.single
  have hv := k.holds.subset (S := S) (fun _ hi => List.mem_cons_of_mem _ hi)
  have he := hv.fix hf
  have ht := Routes.fix hf Q
  have hs : size (S.map (fun r => r.filter (fun i => i != q))) < size ([q] :: S) := by
    unfold size
    rw [List.length_map, flat_filter_names]
    have := List.length_filter_le (fun i => i != q) S.flatten
    simp only [List.flatten_cons,List.length_cons,List.length_append,List.length_nil]
    omega
  have hh := Nat.lt_of_lt_of_le hs k.size_le
  refine ⟨_,_,_,⟨⟨hl,he,fun _ e => k.names _ (List.mem_of_mem_erase e),k.route.trans ht,
    Nat.le_trans hc k.cost_le,Nat.le_of_lt hh⟩,?_,k.test.trans (.one hf)⟩,hh⟩
  intro i hi
  obtain ⟨ne,mem⟩ := k.lin.square.cols.mem_erase_iff.mp hi
  rw [flat_filter_names,← List.filter_append,
    count_filter_keep (f := fun i => i != q) (i := i) (by simp [ne])]
  simpa [List.count_cons,ne,ne.symm] using k.paid i mem

omit h in
theorem two (k : ColorReduction D v X Y R P Z ([q,p] :: S) Q) (hq : q ∈ Z) (hp : q ≠ p) :
    let f := fun i : Nat => if i = q then p else i
    ColorReduction D v X Y R P (Z.erase q) (S.map (fun r => r.map f)) (Q.map f) ∧
      size (S.map (fun r => r.map f)) < size R := by
  intro f
  obtain ⟨hl,hc⟩ := k.lin.short_two hq hp
  have ha (i : Nat) : Same D (wire v i) (wire v (f i)) := rename_same k.holds.pair i
  have hv := k.holds.subset (S := S) (fun _ hi => List.mem_cons_of_mem _ hi)
  have he := hv.rename (f := f) (fun i _ => (ha i).symm)
  have ht := Routes.map (P := Q) (f := f) (fun i _ => ha i)
  have hs : size (S.map (fun r => r.map f)) < size ([q,p] :: S) := by
    unfold size
    rw [List.length_map,flat_map_names,List.length_map]
    simp
    omega
  have hh := Nat.lt_of_lt_of_le hs k.size_le
  refine ⟨⟨⟨hl,he,fun _ e => k.names _ (List.mem_of_mem_erase e),k.route.trans ht,
    Nat.le_trans hc k.cost_le,Nat.le_of_lt hh⟩,?_,k.test.trans (.two k.holds.pair ?_)⟩,hh⟩
  · intro i hi
    obtain ⟨ne,mem⟩ := k.lin.square.cols.mem_erase_iff.mp hi
    have hu := k.paid i mem
    rw [flat_map_names,← List.map_append]
    by_cases h' : i = p
    · subst i
      have := k.paid _ hq
      rw [count_merge hp]
      simp [hp,hp.symm] at hu this ⊢
      omega
    rw [count_merge_ne h' ne]
    simpa [List.count_cons,ne,ne.symm,h',Ne.symm h'] using hu
  rcases List.mem_append.mp (k.lin.rows p (by simp)) with hx | hy
  · exact .inl hx
  exact .inr (hl.square.det.mem ((List.mem_erase_of_ne hp.symm).mpr hy))

end ColorReduction

/-! ## Solvent normalization with equality control -/

theorem ColorReduction.glue (k : ColorReduction D v X Y R P Z ((q::r)::(q::s)::S) Q)
    (hq : q ∈ Z) (hr : q ∉ r) (hs : q ∉ s) (hS : q ∉ S.flatten) (hQ : q ∉ Q) :
    ∃ W J L, ColorReduction D v X Y R P W J L ∧ size J < size R := by
  obtain ⟨hl,hc⟩ := k.lin.glue hq hr hs hS hQ
  have lt : size ((r ++ s) :: S) < size ((q :: r) :: (q :: s) :: S) := by
    simp [size]
    omega
  have hh := Nat.lt_of_lt_of_le lt k.size_le
  refine ⟨_,_,_,⟨⟨hl,k.holds.glue,fun _ e => k.names _ (List.mem_of_mem_erase e),k.route,
    Nat.le_trans hc k.cost_le,Nat.le_of_lt hh⟩,?_,k.test.trans (.glue (k.holds _ List.mem_cons_self))⟩,hh⟩
  intro i hi
  obtain ⟨ne,mem⟩ := k.lin.square.cols.mem_erase_iff.mp hi
  simpa [List.count_cons,ne,ne.symm,Nat.add_assoc] using k.paid i mem

theorem Lin.color_normal (h : Lin X Y R P) (hv : Holds D v R) :
    ∃ Z S Q, Simplifies D v X Y R P Z S Q ∧ Normal Z S Q ∧
      (cost X Y R P = cost X Z S Q → Solvent Y R P → RowTest D v X R S) := by
  induction n : size R using Nat.strongRecOn generalizing Y R P with
  | ind n ih =>
    by_cases fully : Solvent Y R P
    · have step (k : ∃ W J L, ColorReduction D v X Y R P W J L ∧ size J < size R) :
          ∃ Z S Q, Simplifies D v X Y R P Z S Q ∧ Normal Z S Q ∧
            (cost X Y R P = cost X Z S Q → Solvent Y R P → RowTest D v X R S) := by
        obtain ⟨W,J,L,hk,lt⟩ := k
        obtain ⟨Z,S,Q,hh,hn,test⟩ := ih (size J) (by omega) hk.lin hk.holds rfl
        exact ⟨_,_,_,hk.toSimplifies.trans hh,hn,fun eq _ => hk.test.trans (test
          (by have := hk.cost_le;have := hh.cost_le;omega) hk.paid)⟩
      have start := ColorReduction.refl h hv fully
      by_cases nd : ∀ a ∈ R, a.Nodup
      · by_cases hw : WideRows R
        · by_cases hb : ∀ i ∈ Y, 2 ≤ R.flatten.count i → 3 ≤ (R.flatten ++ P).count i
          · exact ⟨_,_,_,start.toSimplifies,⟨nd,hw,fully,hb⟩,fun _ _ => .refl⟩
          apply step
          apply Classical.byContradiction
          intro no
          apply hb
          intro i hi hd
          apply Nat.le_of_not_gt
          intro lt
          rw [List.count_append] at lt
          obtain ⟨r,s,S,a,b,hp,e,f,ha,hb,hr⟩ := places_two (q := i) (by omega) nd
          have hu := (start.perm hp).row e
          have ht := ((hu.perm (List.Perm.swap _ _ _)).row f).perm (List.Perm.swap _ _ _)
          exact no (ht.glue hi ha hb hr (List.count_eq_zero.mp (by omega)))
        apply step
        apply Classical.byContradiction
        intro no
        apply hw
        intro r hr
        have k := start.perm (List.perm_cons_erase hr)
        apply Nat.le_of_not_gt
        intro short
        rcases short_case k.lin.square (nd r hr) short with ⟨i,hi,rfl⟩ | ⟨i,hi,j,ne,e⟩
        · exact no (k.one hi)
        exact no ⟨_,_,_,(k.row e).two hi ne⟩
      obtain ⟨r,hr,hno⟩ : ∃ r ∈ R, ¬r.Nodup := by
        apply Classical.byContradiction
        exact fun e => nd (fun r hr => Classical.byContradiction fun hn => e ⟨_,hr,hn⟩)
      obtain ⟨i,b,he⟩ := places_dup hno
      have hh := start.toSimplifies.front hr he
      have hs := hh.cancel.1
      obtain ⟨Z,S,Q,hk,hn⟩ := hs.lin.normalize hs.holds
      have lt := Nat.lt_of_le_of_lt hk.cost_le (Nat.lt_of_lt_of_le (cancel_lt hh.lin) hh.cost_le)
      exact ⟨_,_,_,hs.trans hk,hn,fun he => (Nat.ne_of_lt lt he.symm).elim⟩
    obtain ⟨Z,S,Q,hk,hn⟩ := h.normalize hv
    exact ⟨_,_,_,hk,hn,fun _ he => (fully he).elim⟩

#print axioms Lin.color_normal

end KnuthNet
