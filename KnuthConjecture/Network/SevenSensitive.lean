import KnuthConjecture.Network.RareSolo

set_option autoImplicit false

/-! # Sensitivity on a seven-sign relation -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {x z : Bits} {i j : Nat} {l : Sig} {W : List Nat}

structure SevenRelation (σ : State145) : Prop where
  inst : Inst37 σ
  rank : σ.Fp.length = 6
  length : σ.Re.length = 7
  rel : Relates σ σ.Re

def MatchOn (σ : State145) (i j : Nat) : Domain :=
  fun x => σ.Dom x ∧ signBit σ x i = signBit σ x j

theorem match_eq : MatchOn σ i j x ↔ σ.Dom x ∧ xor11 i j x = xor (σ.sign i) (σ.sign j) := by
  unfold MatchOn signBit xorDir xor11
  cases σ.sign i <;> cases σ.sign j <;> cases x i <;> cases x j <;> simp

namespace SevenRelation
variable (h : SevenRelation σ)
include h

theorem flip (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (ne : i ≠ j) : FlipPair σ i j :=
  h.rel.all_pairs h.inst (by rw [h.rank,h.length]) hi hj ne

theorem spare (size : W.length < 7) : ∃ t ∈ σ.Re, t ∉ W := by
  apply Classical.byContradiction
  intro hn
  have := nodup_length_le145 _ W h.inst.normal.Renodup
    (fun t ht => Classical.byContradiction fun e => hn ⟨t,ht,e⟩)
  rw [h.length] at this
  omega

theorem coordinates (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (ne : i ≠ j)
    (hs : ∀ v, Shift τ v ↔ Shift σ v ∧ xor11 i j v = false) :
    Coordinates τ (σ.Re.erase j) := by
  have separate {k} (hk : k ∈ σ.Re.erase j) (hn : i ≠ k) :
      ∃ z, Shift τ z ∧ z k = true ∧ z i = false := by
    obtain ⟨kj,hk⟩ := h.inst.normal.Renodup.mem_erase_iff.mp hk
    obtain ⟨t,ht,off⟩ := h.spare (W := [i,j,k]) (by simp)
    simp at off
    obtain ⟨z,hz,hk',_,rest⟩ := h.flip hk ht (Ne.symm off.2.2)
    have iz := rest _ hi hn (Ne.symm off.1)
    have jz := rest _ hj kj.symm (Ne.symm off.2.1)
    exact ⟨_,(hs _).mpr ⟨hz,by simp [xor11,iz,jz]⟩,hk',iz⟩
  have single : ∃ z, Shift τ z ∧ z i = true ∧
      ∀ k ∈ σ.Re.erase j, k ≠ i → z k = false := by
    obtain ⟨z,hz,zi,zj,off⟩ := h.flip hi hj ne
    refine ⟨_,(hs _).mpr ⟨hz,by simp [xor11,zi,zj]⟩,zi,fun k hk nk => ?_⟩
    obtain ⟨kj,hk⟩ := h.inst.normal.Renodup.mem_erase_iff.mp hk
    exact off _ hk nk kj
  obtain ⟨z,hz,zi,off⟩ := single
  refine ⟨h.inst.normal.Renodup.erase j,?_,?_,?_⟩
  · intro w hw zero
    obtain ⟨hw,eq⟩ := (hs w).mp hw
    apply hw.zero_of_real h.inst
    intro k hk
    by_cases kj : k = j
    · rw [kj,← bxor_false145 eq];exact zero _ ((List.mem_erase_of_ne ne).mpr hi)
    exact zero _ ((List.mem_erase_of_ne kj).mpr hk)
  · intro k hk
    by_cases nk : i = k
    · exact ⟨z,hz,nk ▸ zi⟩
    obtain ⟨_,hw,wk,_⟩ := separate hk nk
    exact ⟨_,hw,wk⟩
  intro k hk l hl kl
  by_cases ki : k = i
  · subst k;exact ⟨z,hz,by simp [zi,off l hl kl.symm]⟩
  by_cases li : l = i
  · subst l;exact ⟨z,hz,by simp [zi,off k hk kl]⟩
  obtain ⟨kj,hk⟩ := h.inst.normal.Renodup.mem_erase_iff.mp hk
  obtain ⟨t,ht,ht'⟩ := h.spare (W := [i,j,k,l]) (by simp)
  simp at ht'
  obtain ⟨w,hw,wk,_,rest⟩ := h.flip hk ht (Ne.symm ht'.2.2.1)
  have iw := rest _ hi (Ne.symm ki) (Ne.symm ht'.1)
  have jw := rest _ hj kj.symm (Ne.symm ht'.2.1)
  have lw := rest _ (List.mem_of_mem_erase hl) kl.symm (Ne.symm ht'.2.2.2)
  exact ⟨_,(hs _).mpr ⟨hw,by simp [xor11,iw,jw]⟩,by simp [wk,lw]⟩

end SevenRelation

/-! ## Sensitivity on the match plane for any two of seven signs -/

namespace SevenRelation
variable (h : SevenRelation σ)
include h

theorem match_chart (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (ne : i ≠ j) :
    ∃ τ, Inst37 τ ∧ τ.Re.length + 4 ≤ 2 * τ.Fp.length ∧ τ.Re = σ.Re.erase j ∧
      (∀ x, τ.Dom x ↔ MatchOn σ i j x) ∧ (∀ x, τ.Dom x → target τ x = target σ x) := by
  let c := xor (σ.sign i) (σ.sign j)
  let s : Bits := fun t => if t = i then !σ.sign t else σ.sign t
  have ht := inst11_of_inst37 h.inst
  obtain ⟨p,hp,ne'⟩ := ht.distinct _ (h.inst.normal.realSub _ hi) _
    (h.inst.normal.realSub _ hj) ne
  obtain ⟨ρ,hr,rank,dom,hs⟩ := impose ht (generator σ hp) (boolLinear_pair114 i j)
    (bne_iff_ne.mpr ne') c
  obtain ⟨τ,k⟩ := (h.coordinates hi hj ne hs).present hr s (bias σ)
  have f : τ.Fp.length = 5 := by rw [k.rank];have := h.rank;omega
  have m : τ.Re.length = 6 := by rw [k.real,List.length_erase_of_mem hj,h.length]
  have px : phi11 τ = 18 := by rw [k.phi,← k.rank,← k.real,f,m];rfl
  have here (x) : τ.Dom x ↔ MatchOn σ i j x :=
    (k.points x).trans ((dom x).trans match_eq.symm)
  refine ⟨τ,k.clean (by omega),by omega,k.real,here,?_⟩
  intro x hx
  have equal := ((here x).mp hx).2
  have e : term τ x i = -term σ x i := by
    unfold term signBit xorDir
    rw [k.signs]
    simp [s,signZ]
    split <;> simp_all
  have stay (w) (hw : w ∈ (σ.Re.erase j).erase i) : term τ x w = term σ x w := by
    have wi := ((h.inst.normal.Renodup.erase j).mem_erase_iff.mp hw).1
    unfold term signBit xorDir
    rw [k.signs]
    simp [s,wi]
  have perm := List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr hi)
  have eq : term σ x j = term σ x i := congrArg signZ equal.symm
  rw [Bool.eq_iff_iff,target_iff k.inst,target_iff ht,k.real,
    sum_map_perm_int145 _ perm,sum_map_perm_int145 _ (List.perm_cons_erase hj),
    List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
    sum_map_perm_int145 (term σ x) perm,List.map_cons,List.sum_cons,e,eq,List.map_congr_left stay]
  have := k.constant
  omega

theorem sensitive (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (ne : i ≠ j)
    (hz : Shift σ z) (zi : z i = true) (zj : z j = true)
    (off : ∀ t ∈ σ.Re, t ≠ i → t ≠ j → z t = false)
    (hl : Affine σ.Dom l) (hv : ¬Fixed (MatchOn σ i j) l)
    (even : ∀ x, σ.Dom x → l x = l (xorDir x z)) (b : Bool) :
    ∃ x, MatchOn σ i j x ∧ l x = b ∧ target σ x ≠ target σ (xorDir x z) := by
  obtain ⟨τ,ht,hk,real,dom,ans⟩ := h.match_chart hi hj ne
  have turn : Shift τ z := by
    apply Shift.of_dom (base τ)
    obtain ⟨hx,he⟩ := (dom _).mp (base τ)
    apply (dom _).mpr
    refine ⟨dom_translate hx hz,?_⟩
    simpa [signBit,xorDir,zi,zj] using he
  have solo : Solo τ i z := by
    rw [← List.mem_erase_of_ne ne,← real] at hi
    refine ⟨hi,turn,zi,?_⟩
    intro w hw wi
    obtain ⟨wj,hw⟩ := h.inst.normal.Renodup.mem_erase_iff.mp (real ▸ hw)
    exact off _ hw wi wj
  have sub (x) (hx : τ.Dom x) := ((dom x).mp hx).1
  obtain ⟨t,lin,same⟩ := hl
  obtain ⟨x,hx,he,diff⟩ := solo.affine_sensitive ht hk ⟨t,lin,same.restrict sub⟩
    (fun fixed => hv (fixed.restrict fun _ e => (dom _).mpr e)) (fun _ e => even _ (sub _ e)) b
  rw [ans x hx,ans _ (dom_translate hx turn)] at diff
  exact ⟨_,(dom _).mp hx,he,diff⟩

end SevenRelation

end KnuthChart
