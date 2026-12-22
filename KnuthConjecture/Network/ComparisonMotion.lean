import KnuthConjecture.Network.Comparison

set_option autoImplicit false

/-! # Changing a direct summand across a comparison -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {i j k v w t u p : Nat} {b : Bool} {z x y : Bits} {W : List Nat}

theorem Face.sign_phase {l : Sig} (h : Face σ τ l b) (hr : Relates τ [u,i,j])
    (hs : ∀ t ∈ [u,i,j], τ.sign t = σ.sign t) (hx : σ.Dom x) :
    xor (signBit σ x u) (xor (signBit σ x i) (signBit σ x j)) =
      xor (triple τ u i j) (xor (l x) b) := by
  have he := h.frequency (h.old _ hr.pair.left) (h.old _ hr.pair.right)
    (h.old _ (hr.real _ List.mem_cons_self)) (fun _ hz =>
      hr.pair.dir (coordinateEvaluation_boolLinear _) hz)
    (difference_direction hx (h.sub.dom _ (base τ)))
  rw [h.linear.map_xor,((h.dom _).mp (base τ)).2] at he
  have eq : triple τ u i j =
      xor (signBit σ τ.x0 u) (xor (signBit σ τ.x0 i) (signBit σ τ.x0 j)) := by
    simp [triple,parityOver,signBit,xorDir,hs _ List.mem_cons_self,hs i (by simp),hs j (by simp)]
  rw [eq]
  apply bxor_false145
  rw [← Bool.xor_assoc,xor_exchange (signBit σ x u),xor_exchange (signBit σ x i)]
  have et (t) : xor (signBit σ x t) (signBit σ τ.x0 t) = xorDir x τ.x0 t := by
    unfold signBit xorDir
    rw [xor_exchange,Bool.xor_self,Bool.false_xor]
  rw [et,et,et,he,← Bool.xor_assoc (xorDir x τ.x0 u),Bool.xor_self,Bool.false_xor,Bool.xor_self]

namespace Comparison
variable (h : Comparison σ τ v w p b)
include h

theorem sign (hd : Direct τ u i j) (ht : t ∈ [u,i,j]) : τ.sign t = σ.sign t :=
  h.signs (hd.rel.real _ ht) (fun e => h.inside hd.rel (e ▸ ht))

theorem sensitive (hd : Direct τ u i j) (len : 5 < σ.Re.length) :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧ xor11 v w x = !b ∧ signBit σ x i = !triple τ u i j ∧
      target σ x ≠ target σ y ∧ ∀ l ∈ σ.Re, l ≠ u → l ≠ j → x l = y l := by
  let d := !triple τ u i j
  let c := -bias σ - signZ d
  obtain ⟨W,hw⟩ := hd.rel.remainder
  have vw : v ∈ W := (List.mem_append.mp (show v ∈ [u,i,j] ++ W from
    hw.mem_iff.mp h.kept)).resolve_left (h.inside hd.rel)
  let L := W.erase v
  have perm : σ.Re.Perm (w::u::i::j::v::L) := h.perm.trans
    ((hw.trans ((((List.perm_cons_erase vw).cons _).cons _).cons _)).cons _)
  have nd := List.nodup_append.mp
    (show ([w,u,i,j,v] ++ L).Nodup from perm.nodup_iff.mp h.inst.normal.Renodup)
  have sub : L ⊆ τ.Re := fun _ e => hw.mem_iff.mpr (by simp [List.mem_of_mem_erase e])
  have nl : L ≠ [] := by intro e;rw [perm.length_eq,e] at len;simp at len
  let v' := σ.dir p
  have hv : Shift σ v' := generator σ h.pivot
  obtain ⟨a,ha,ne⟩ := signs_vary h.clean sub nd.2.1 nl (xorDir σ.sign v') c
  let r l := xor (signBit σ (xorDir a v') l) d
  obtain ⟨e,he,ei,ej,rest⟩ := hd.choose (r i) (r j)
  let x := xorDir (xorDir a e) v'
  obtain ⟨ha',eq⟩ := (h.dom _).mp (dom_translate ha he)
  have hx : σ.Dom x := dom_translate ha' hv
  have hb : xor11 v w x = !b := by
    unfold x
    rw [h.linear.map_xor,eq,show xor11 v w v' = true from
      bne_iff_ne.mpr h.different,Bool.xor_true]
  have bit (l) (hl : e l = r l) : signBit σ x l = d := by
    have eq (s x w v d : Bool) : w = xor (xor s (xor x v)) d →
        xor s (xor (xor x w) v) = d := by decide +revert
    exact eq (σ.sign l) (a l) (e l) (v' l) d hl
  have hi := bit _ ei
  have hj := bit _ ej
  have sum (l) (hl : l ∈ L) : term σ x l = signed (xorDir σ.sign v') a l := by
    have eq := rest _ (sub hl) (by intro m; exact nd.2.2 _ (by simp at m ⊢; grind) _ hl rfl)
    simp [x,term,signBit,signed,xorDir,eq,Bool.xor_comm,Bool.xor_left_comm]
  have hc : (L.map (term σ x)).sum % 3 ≠ c % 3 := by rw [List.map_congr_left sum]; exact ne
  have hu : signBit σ x u = d := by
    have hh := h.sign_phase hd.rel (fun _ => h.sign hd) hx
    simpa [hi,hj,hb,d] using hh
  obtain ⟨z,hz⟩ := (h.mobile hd).right
  have same (l) (hl : l ∈ σ.Re) (hlt : l ≠ u) (hlr : l ≠ j) : x l = xorDir x z l := by
    simp [xorDir,hz.rest _ hl hlr hlt]
  refine ⟨x,_,hx,dom_translate hx hz.shift,hb,hi,?_,same⟩
  have same' (l) (hl : l ∈ L) : term σ (xorDir x z) l = term σ x l := by
    have hh := same _ (h.old _ (sub hl)) (nd.2.2 u (by simp) _ hl).symm (nd.2.2 j (by simp) _ hl).symm
    exact congrArg signZ ((signBit_eq σ l).mpr hh.symm)
  have ei' := same _ (h.old _ hd.rel.pair.left) hd.mobile.distinct.1 hd.mobile.distinct.2.2
  have hi' := ((signBit_eq σ i).mpr ei').symm.trans hi
  have opp (y) (hy : xor11 v w y = !b) : term σ y w = -term σ y v := by
    unfold term
    rw [Bool.eq_not_of_ne (h.opp hy).symm]
    cases signBit σ y v <;> decide
  have flip (l) (e : z l = true) (eg : signBit σ x l = d) : term σ (xorDir x z) l = signZ (!d) := by
    rw [← eg];simp [term,signBit,xorDir,e]
  intro bad
  have iff := Bool.eq_iff_iff.mp bad
  rw [target_iff (inst11_of_inst37 h.inst),target_iff (inst11_of_inst37 h.inst),
    sum_map_perm_int145 _ perm,sum_map_perm_int145 (term σ (xorDir x z)) perm] at iff
  simp only [List.map_cons,List.sum_cons,List.map_congr_left same',opp _ hb,
    opp _ (hz.translate h.linear hx hb).2,flip _ hz.second hu,flip _ hz.first hj] at iff
  simp only [term,hu,hi,hj,hi'] at iff hc
  unfold c at hc
  cases e : d <;> simp only [e,Bool.not_false,Bool.not_true,signZ,ite_false,ite_true,
    Bool.false_eq_true] at iff hc <;> omega

end Comparison

#print axioms Comparison.sensitive
end KnuthChart
