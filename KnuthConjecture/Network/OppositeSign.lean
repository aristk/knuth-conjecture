import KnuthConjecture.Network.BlockMotion

set_option autoImplicit false

/-! # Sensitivity of a projected triangle on the opposite side -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {u i j t : Nat} {b : Bool}

theorem IsolatedCut.sensitive (h : IsolatedCut σ τ t b) (ht : t ∈ σ.Re)
    (hf : TriangleFree σ) (hd : Direct τ u i j) (len : 4 < σ.Re.length)
    (hs : ∀ l ∈ τ.Re, τ.sign l = σ.sign l) :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧ signBit σ x i = !KnuthChart.triple τ u i j ∧
      target σ x ≠ target σ y ∧ ∀ l ∈ σ.Re, l ≠ u → l ≠ j → x l = y l := by
  let d := !KnuthChart.triple τ u i j
  let c := -signZ (!b) - bias σ - signZ d
  have inside (l) (hl : l ∈ [u,i,j]) := (h.real _).mp (hd.rel.real _ hl)
  obtain ⟨W,hw⟩ := hd.rel.split (fun _ hm => (inside _ hm).1)
  have notin : t ∉ [u,i,j] := fun e => (inside _ e).2 rfl
  have tw : t ∈ W := by
    have := hw.mem_iff.mp ht
    simp at notin this
    grind
  let L := W.erase t
  have perm : σ.Re.Perm (u::i::j::t::L) :=
    hw.trans ((((List.perm_cons_erase tw).cons _).cons _).cons _)
  have nd := List.nodup_append.mp
    (show ([u,i,j,t] ++ L).Nodup from perm.nodup_iff.mp h.inst.normal.Renodup)
  have old (l) (hl : l ∈ L) : l ∈ σ.Re := perm.mem_iff.mpr (by simp [hl])
  have sub : L ⊆ τ.Re := fun _ hm => (h.real _).mpr ⟨old _ hm,(nd.2.2 t (by simp) _ hm).symm⟩
  have nl : L ≠ [] := by intro e; rw [perm.length_eq,e] at len; simp at len
  obtain ⟨v,_,_,other⟩ := h.cut.other h.inst ht
  obtain ⟨a,ha,ne⟩ := signs_vary h.clean sub nd.2.1 nl (xorDir σ.sign v) c
  let r l := xor (signBit σ (xorDir a v) l) d
  obtain ⟨w,hw,ei,ej,rest⟩ := hd.choose (r i) (r j)
  let x := xorDir (xorDir a w) v
  obtain ⟨hx,hb⟩ := other _ (dom_translate ha hw)
  change σ.Dom x at hx
  change signBit σ x t = !b at hb
  have bit (l) (hl : w l = r l) : signBit σ x l = d := by
    have eq (s x w v d : Bool) : w = xor (xor s (xor x v)) d →
        xor s (xor (xor x w) v) = d := by decide +revert
    exact eq (σ.sign l) (a l) (w l) (v l) d hl
  have hi := bit _ ei
  have hj := bit _ ej
  have sum (l) (hl : l ∈ L) : term σ x l = signed (xorDir σ.sign v) a l := by
    have eq := rest _ (sub hl) (by intro e; exact nd.2.2 _ (by simp at e ⊢; grind) _ hl rfl)
    simp [x,term,signBit,signed,xorDir,eq,Bool.xor_comm,Bool.xor_left_comm]
  have hv : (L.map (term σ x)).sum % 3 ≠ c % 3 := by rw [List.map_congr_left sum]; exact ne
  have hu : signBit σ x u = d := by
    have he := h.cut.phase hd.rel (fun _ e => (inside _ e).1)
      (fun hr => hr.not_isolated (isolated_of_free hf (inside _ List.mem_cons_self).1)) hx hb
    have eq : parityOver [u,i,j] (signBit σ τ.x0) = KnuthChart.triple τ u i j :=
      par_congr (fun _ hm => by simp [signBit,xorDir,hs _ (hd.rel.real _ hm)])
    rw [eq] at he
    simpa only [parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false,hi,hj,
      Bool.xor_self] using he
  obtain ⟨z,hz,ej',eu',other'⟩ := hd.right
  have hσ := h.cut.shift.mp hz
  have same (l) (hl : l ∈ σ.Re) (hlt : l ≠ u) (hlr : l ≠ j) : x l = xorDir x z l := by
    by_cases e : l = t
    · simp [xorDir,e,hσ.2]
    simp [xorDir,other' _ ((h.real _).mpr ⟨hl,e⟩) hlr hlt]
  refine ⟨x,_,hx,dom_translate hx hσ.1,hi,?_,same⟩
  have same' (l) (hl : l ∈ L) : term σ (xorDir x z) l = term σ x l := by
    have hh := same _ (old _ hl) (nd.2.2 u (by simp) _ hl).symm (nd.2.2 j (by simp) _ hl).symm
    exact congrArg signZ ((signBit_eq σ l).mpr hh.symm)
  have ei' := same _ (inside _ (by simp : i ∈ [u,i,j])).1 hd.mobile.distinct.1 hd.mobile.distinct.2.2
  have hi' := ((signBit_eq σ i).mpr ei').symm.trans hi
  have hb' : signBit σ (xorDir x z) t = !b := by simpa [signBit,xorDir,hσ.2] using hb
  have flip (l) (e : z l = true) (eg : signBit σ x l = d) : signBit σ (xorDir x z) l = !d := by
    rw [← eg]; simp [signBit,xorDir,e]
  intro bad
  have iff := Bool.eq_iff_iff.mp bad
  rw [target_iff (inst11_of_inst37 h.inst),target_iff (inst11_of_inst37 h.inst),
    sum_map_perm_int145 _ perm,sum_map_perm_int145 (term σ (xorDir x z)) perm] at iff
  simp only [List.map_cons,List.sum_cons,List.map_congr_left same',term,hu,hi,hj,hb,hi',hb',
    flip _ eu' hu,flip _ ej' hj] at iff
  unfold c at hv
  cases b <;> cases e : d <;> simp only [e,Bool.not_false,Bool.not_true,signZ,ite_false,ite_true,
    Bool.false_eq_true] at iff hv <;> omega

#print axioms IsolatedCut.sensitive

end KnuthChart
