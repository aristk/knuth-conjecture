import KnuthConjecture.Network.SixCorners

set_option autoImplicit false

/-! # Realizing the two corners and all intermediate words -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open Agreement

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o : Nat} {L : List (Quint → Bool)} {f : Sig}

theorem quint_assign (T : List Bool) (l : T.length = 5) :
    ∃ t, quint.map (fun h => h t) = T := by
  match T with
  | [a,b,c,d,e] => exact ⟨(a,b,c,d,e),rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at l

theorem assign {α : Type} {L : List (α → Bool)} {l : Nat → α → Bool} (h : L.Perm (U.map l)) (z : Bits)
    (hi : ∀ T, (U.map z).Perm T → T.length = L.length → ∃ t, L.map (fun a => a t) = T) :
    ∃ t, ∀ i ∈ U, l i t = z i := by
  obtain ⟨T,pm,eq⟩ := permute_read h (V := U.map z) (by simp)
  obtain ⟨t,ht⟩ := hi T pm (pm.length_eq.symm.trans (by rw [h.length_eq]; simp))
  have p := eq (fun a => a t) ht
  rw [List.map_map,List.map_inj_left] at p
  exact ⟨_,p⟩

theorem xor_preserved {L R : List Bool} (p : L.Perm R) :
    L.foldr xor false = R.foldr xor false := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.foldr_cons,ih]
  | swap a b L => simp only [List.foldr_cons,Bool.xor_left_comm]
  | trans p q ih jh => exact ih.trans jh

theorem six_assign {l : Nat → Quint → Bool} {p : Bool}
    (h : (six p).Perm (U.map l)) (z : Bits) (e : parityOver U z = p) :
    ∃ t, ∀ i ∈ U, l i t = z i := by
  apply assign h z
  intro T perm len
  cases T with
  | nil => contradiction
  | cons b R =>
    obtain ⟨t,ht⟩ := quint_assign R (Nat.succ.inj len)
    have he := (xor_preserved perm).symm.trans
      (show (U.map z).foldr xor false = p from by simpa [parityOver,List.foldr_map] using e)
    refine ⟨t,?_⟩
    rw [six,List.map_cons,ht,extra,product,← List.foldr_map,ht,← he,List.foldr_cons]
    simp

theorem Model.opposite (m : Model D s v U (checkSix false false) L)
    (sub : L ⊆ six false)
    (fill : ∀ z, f z = false → ∃ t, ∀ i ∈ U, m.label i t = z i) :
    Corners D s v U (m.row (pure false)) (m.row (pure true)) f := by
  obtain ⟨p,hp⟩ := m.out
  have ends (i) (mi : i ∈ U) (b) : m.label i (pure b) = b :=
    pure_all _ _ (sub (m.perm.mem_iff.mpr (List.mem_map_of_mem mi)))
  have ok (b) : checkSix false false (pure b) = true := by cases b <;> rfl
  refine ⟨m.valid _,m.valid _,by rw [hp,hp,ok,ok],?_,?_⟩
  · intro i mi
    obtain ⟨q,hq⟩ := m.read i mi
    simp [moves,hq,ends i mi]
  intro z hz
  obtain ⟨t,ht⟩ := fill z hz
  refine ⟨m.row t,m.valid t,?_,?_⟩
  · intro i mi
    obtain ⟨q,hq⟩ := m.read i mi
    cases e : z i <;> simp [Follow,side,e,hq,ends i mi,ht _ mi]
  intro e
  rw [hp,hp,ok] at e
  exact (pure_only t (Bool.xor_right_inj.mp e)).imp (congrArg m.row) (congrArg m.row)

theorem Model.opposite_free (m : Model D s v U (checkSix false false) quint) :
    Corners D s v U (m.row (pure false)) (m.row (pure true)) (fun _ => false) :=
  m.opposite (fun _ i => List.mem_cons_of_mem _ i)
    (fun z _ => assign m.perm z fun T _ => quint_assign T)

theorem change_corners : Changes (checkSix false false) :=
  ⟨pure false,(true,false,false,false,false),Ne.symm Bool.false_ne_true⟩

theorem Model.opposite_count (m : Model D s v U (checkSix false false) quint)
    (ch : Chain U G o) (nd : U.Nodup) (live : Live G o) (snd : Sound D v G)
    (ans : Same D s (wire v o)) (small : G.length ≤ 7) : (G.filter Box.conj).length ≤ 3 := by
  have v := m.perm.length_eq
  rw [List.length_map] at v
  change 5 = U.length at v
  have l := (m.opposite_free.cost ch nd live snd ans).2 (by omega)
  have := (List.filter_append_perm Box.conj G).length_eq
  rw [List.length_append] at this
  omega

theorem equal_quint : Lower (checkSix false false) quint 7 := by
  refine ⟨change_corners,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨H,r,h,t,a,live,_,le⟩ := ch.trim_live snd ans (m.varies change_corners)
  have v := m.perm.length_eq
  rw [List.length_map] at v
  change 5 = U.length at v
  have := (m.opposite_free.cost h nd live t a).1
  omega

theorem equal_six : Lower (checkSix false false) (six false) 7 := by
  refine ⟨change_corners,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨H,r,h,t,a,live,_,le⟩ := ch.trim_live snd ans (m.varies change_corners)
  have len : U.length = 6 := by have e := m.perm.length_eq.symm; rw [List.length_map] at e; exact e
  have p : Even (parityOver U) := by
    refine ⟨?_,fun _ _ => parityOver_xor _ _ _⟩
    intro b
    rw [parityOver_filter145]
    cases b
    · rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)];rfl
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),len]
    rfl
  have opp := m.opposite (List.Subset.refl _) (six_assign m.perm)
  exact Nat.le_trans (opp.even p h nd live t a len) le

#print axioms equal_quint
#print axioms equal_six

end KnuthNet.Restriction
