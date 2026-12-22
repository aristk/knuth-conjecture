import KnuthConjecture.Network.MergedSigns

set_option autoImplicit false

/-! # Choosing the two free signs of a direct summand -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {u i j t k r : Nat} {b : Bool} {z x : Bits} {W : List Nat}

theorem Relates.split (h : Relates σ [u,i,j]) (hw : [u,i,j] ⊆ W) :
    ∃ L, W.Perm (u::i::j::L) := by
  have hn := h.nd
  simp at hn
  have hu := hw (by simp : u ∈ [u,i,j])
  have hi := (List.mem_erase_of_ne (Ne.symm hn.1.1)).mpr (hw (by simp : i ∈ [u,i,j]))
  have hj := (List.mem_erase_of_ne (Ne.symm hn.2)).mpr
    ((List.mem_erase_of_ne (Ne.symm hn.1.2)).mpr (hw (by simp : j ∈ [u,i,j])))
  exact ⟨_,(List.perm_cons_erase hu).trans
    (((List.perm_cons_erase hi).trans ((List.perm_cons_erase hj).cons _)).cons _)⟩

theorem FlipPair.select (h : FlipPair σ i u) (b : Bool) :
    ∃ w, Shift σ w ∧ w i = b ∧ w u = b ∧
      ∀ t ∈ σ.Re, t ≠ i → t ≠ u → w t = false := by
  cases b
  · exact ⟨fun _ => false,⟨[],by funext t; simp [spanShift_nil_right37]⟩,rfl,rfl,fun _ _ _ _ => rfl⟩
  exact h

theorem Direct.choose (h : Direct σ u i j) (b c : Bool) :
    ∃ w, Shift σ w ∧ w i = b ∧ w j = c ∧
      ∀ t ∈ σ.Re, t ∉ [u,i,j] → w t = false := by
  obtain ⟨x,hx,ei,_,rx⟩ := h.left.select b
  obtain ⟨y,hy,ej,_,ry⟩ := h.right.select c
  obtain ⟨hi,hj,he⟩ := h.mobile.distinct
  refine ⟨_,hx.add hy,?_,?_,?_⟩
  · simp [xorDir,ei,ry _ h.rel.pair.left he hi]
  · simp [xorDir,ej,rx _ h.rel.pair.right he.symm hj]
  intro t ht hn
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hn
  simp [xorDir,rx t ht hn.2.1 hn.1,ry t ht hn.2.2 hn.1]

namespace Merged

variable (h : Merged σ τ W u i j)
include h

theorem flips (hm : k ∈ W) (hn : r ∈ W) (hf : FlipPair τ k r) : FlipPair σ k r := by
  obtain ⟨w,hw,hk,hr,rest⟩ := hf
  obtain ⟨hv,ei⟩ := h.cut.shift.mp hw
  have ej := rest j (by rw [h.real]; simp) (h.disjoint hm).2.2.symm (h.disjoint hn).2.2.symm
  have eu := h.rel.pair.dir (coordinateEvaluation_boolLinear _) hv
  rw [ei,ej,Bool.false_xor] at eu
  refine ⟨w,hv,hk,hr,?_⟩
  intro l hl ne ne'
  rcases List.mem_cons.mp (h.perm.mem_iff.mp hl) with rfl | ht
  · exact eu.symm
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ei
  exact rest _ (by rw [h.real]; exact ht) ne ne'

theorem new_triangle (hn : ¬HasDirect σ) (hd : Direct τ t k r) : ¬Relates σ [t,k,r] := by
  have sub := h.inside hd.rel
  have ht := sub (by simp : t ∈ [t,k,r])
  exact fun hr => hn ⟨t,k,r,hr,h.flips (sub (by simp)) ht hd.left,h.flips (sub (by simp)) ht hd.right⟩

theorem opposite (hn : ¬HasDirect σ) (hd : Direct τ t k r)
    (hx : σ.Dom x) (hb : signBit σ x i = !triple σ u i j) :
    parityOver [t,k,r] (signBit σ x) = !triple τ t k r := by
  have sub := h.inside hd.rel
  rw [h.cut.phase hd.rel (fun _ hm => h.old (sub hm)) (h.new_triangle hn hd) hx hb]
  exact congrArg Bool.not (par_congr (fun _ hm => by simp [signBit,xorDir,h.signs _ (sub hm)]))

theorem outer_sum {L : List Nat} (hd : Direct τ t k r) (wl : W.Perm (t::k::r::L)) (len : 6 < σ.Re.length)
    (c : Int) :
    ∃ y, σ.Dom y ∧ signBit σ y i = !triple σ u i j ∧
      signBit σ y k = !triple τ t k r ∧ signBit σ y r = !triple τ t k r ∧
      (L.map (term σ y)).sum % 3 ≠ c % 3 := by
  have perm : τ.Re.Perm (j :: t :: k :: r :: L) := (List.Perm.of_eq h.real).trans (wl.cons _)
  have size := h.perm.length_eq.trans (((wl.cons _).cons _).cons _).length_eq
  have nd := (List.nodup_append.mp
    (show ([j,t,k,r] ++ L).Nodup from perm.nodup_iff.mp h.clean.normal.Renodup))
  have sub : L ⊆ τ.Re := fun _ hm => perm.mem_iff.mpr (by simp [hm])
  obtain ⟨v,_,_,other⟩ := h.cut.other h.inst h.sep.real
  obtain ⟨x,hx,he⟩ := signs_vary h.clean sub nd.2.1 (by
    simp only [List.length_cons] at size
    intro e; rw [e] at size; simp at size; omega) (xorDir σ.sign v) c
  let d := !triple τ t k r
  let b l := xor (signBit σ (xorDir x v) l) d
  obtain ⟨w,hw,ek,er,rest⟩ := hd.choose (b k) (b r)
  obtain ⟨hy,hb⟩ := other _ (dom_translate hx hw)
  have bit (l) (hl : w l = b l) : signBit σ (xorDir (xorDir x w) v) l = d := by
    have eq (s x w v d : Bool) : w = xor (xor s (xor x v)) d →
        xor s (xor (xor x w) v) = d := by decide +revert
    exact eq (σ.sign l) (x l) (w l) (v l) d hl
  refine ⟨_,hy,hb,bit _ ek,bit _ er,?_⟩
  have same (l) (hl : l ∈ L) :
      term σ (xorDir (xorDir x w) v) l = signed (xorDir σ.sign v) x l := by
    have eq := rest _ (sub hl) (fun e => nd.2.2 _ (List.mem_cons_of_mem _ e) _ hl rfl)
    simp [term,signBit,signed,xorDir,eq,Bool.xor_comm,Bool.xor_left_comm]
  rw [List.map_congr_left same]
  exact he

/-- The gate in the projection blocks at the very value at which
    the other primary must be sensitive on the opposite side. -/
theorem sensitive (hn : ¬HasDirect σ) (hd : Direct τ t k r) (len : 6 < σ.Re.length) :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧ signBit σ x k = !triple τ t k r ∧
      target σ x ≠ target σ y ∧ ∀ l ∈ σ.Re, l ≠ t → l ≠ r → x l = y l := by
  obtain ⟨L,wl⟩ := hd.rel.split (h.inside hd.rel)
  let d := !triple τ t k r
  let c := signZ (triple σ u i j) - bias σ - signZ d
  obtain ⟨x,hx,he,hk,hr,ne⟩ := h.outer_sum hd wl len c
  have eq := h.opposite hn hd hx he
  simp only [parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false,hk,hr,
    Bool.xor_self] at eq
  have inside := h.inside hd.rel
  have ht := inside (by simp : t ∈ [t,k,r])
  have hw := inside (by simp : r ∈ [t,k,r])
  obtain ⟨z,hz,er,et,rest⟩ := h.flips hw ht hd.right
  have same (l) (hl : l ∈ σ.Re) (hlt : l ≠ t) (hlr : l ≠ r) :
      x l = xorDir x z l := by simp [xorDir,rest _ hl hlr hlt]
  refine ⟨x,_,hx,dom_translate hx hz,hk,?_,same⟩
  have nd := (List.nodup_append.mp
    (show ([t,k,r] ++ L).Nodup from wl.nodup_iff.mp
      (List.nodup_cons.mp (h.real ▸ h.clean.normal.Renodup : (j :: W).Nodup)).2))
  have rest' (l) (hl : l ∈ L) : term σ (xorDir x z) l = term σ x l := by
    have mem : l ∈ σ.Re := h.old (wl.mem_iff.mpr (by simp [hl]))
    have hh := same _ mem (nd.2.2 t (by simp) _ hl).symm (nd.2.2 r (by simp) _ hl).symm
    exact congrArg signZ ((signBit_eq σ l).mpr hh.symm)
  have ei := same _ h.sep.real (h.disjoint ht).2.1.symm (h.disjoint hw).2.1.symm
  have ek := same _ (h.old (inside (by simp : k ∈ [t,k,r])))
    hd.mobile.distinct.1 hd.mobile.distinct.2.2
  have ei' := ((signBit_eq σ i).mpr ei).symm.trans he
  have ek' := ((signBit_eq σ k).mpr ek).symm.trans hk
  have flip (l) (e : z l = true) (eg : signBit σ x l = d) : signBit σ (xorDir x z) l = !d := by
    rw [← eg]; simp [signBit,xorDir,e]
  intro bad
  have iff := Bool.eq_iff_iff.mp bad
  have neg : (!triple σ u i j) ≠ triple σ u i j := by simp
  rw [h.rel.formula h.inst h.perm hx,h.rel.formula h.inst h.perm (dom_translate hx hz),
    ite_eq_right (by rw [he]; exact neg),ite_eq_right (by rw [ei']; exact neg),
    sum_map_perm_int145 _ wl,sum_map_perm_int145 (term σ (xorDir x z)) wl] at iff
  simp only [List.map_cons,List.sum_cons,List.map_congr_left rest',term,eq,hk,hr,ek',
    flip _ et eq,flip _ er hr] at iff
  unfold c d at ne
  cases e : triple τ t k r <;> simp only [d,e,Bool.not_false,Bool.not_true,signZ,ite_false,ite_true,
    Bool.false_eq_true] at iff ne <;> omega

end Merged

#print axioms Merged.sensitive

end KnuthChart
