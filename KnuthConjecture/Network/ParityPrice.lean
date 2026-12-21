import KnuthConjecture.Network.PaidIsolated

set_option autoImplicit false

/-! # The two parity faces of five independent signs

At least one of the two faces costs ten, even if all five
coordinates are available to the circuit. -/

namespace KnuthNet.Five

open KnuthMatrix KnuthChart TableSearch KnuthEquality

def oddList := neg true (codeXor four) :: four

set_option maxHeartbeats 6000000 in
theorem odd_check (c : Bool) :
    possible (goal c oddList) 5 four = false ∧ possible (goal c oddList) 4 oddList = false := by
  cases c <;> decide +kernel

variable {σ τ : State145} {m : Net} {l : Sig} {b c : Bool} {u p : Nat} {T : List Nat}

theorem odd_table (hi : Inst37 σ) (ho : Oriented σ b c) (hf : FreeOn σ σ.Re)
    (hp : σ.Re.Perm (u :: T)) (hm : σ.Re.length = 5)
    (hd : ∀ x, σ.Dom x → parityOver σ.Re (oriented σ b x) = true → τ.Dom x) :
    ∃ (e : Samples τ.Dom (target σ) (goal c oddList)) (f : Nat → Nat),
      (u :: T).map f = oddList ∧ T.map f = four ∧ ∀ j ∈ σ.Re, Shows e (coord j) (f j) := by
  obtain ⟨f,hv⟩ := Six.label_list (hp.nodup_iff.mp hi.normal.Renodup)
    (V := oddList) (by rw [← hp.length_eq,hm];rfl)
  have he : oddList.Perm (σ.Re.map f) := hv ▸ (hp.map f).symm
  obtain ⟨hu,ht⟩ := List.cons.inj hv
  have hh (i : Nat) : ∃ x, τ.Dom x ∧
      (i < 2048 → ∀ j ∈ σ.Re, oriented σ b x j = (f j).testBit i) := by
    let k := if i < 2048 then i else 0
    obtain ⟨x,hx,eq⟩ := hf.oriented b (fun j => (f j).testBit k)
    refine ⟨x,hd _ hx ?_,by intro h; simpa [k,h] using eq⟩
    rw [par_congr eq,par_perm hp]
    change xor ((f u).testBit k) (parityOver T _) = true
    rw [hu,neg_bit _ _ _ (by unfold k;split <;> omega),← ht,codeXor_bit]
    simp
  let row i := Classical.choose (hh i)
  have valid (i) := (Classical.choose_spec (hh i)).1
  have val (i) (h : i < 2048) := (Classical.choose_spec (hh i)).2 h
  refine ⟨samples c oddList row valid (fun i hl => ?_), f,hv,ht,fun j hj => ⟨xor (σ.sign j) b, ?_⟩⟩
  · rw [ho.target (inst11_of_inst37 hi),total,sum_map_perm_int145 _ he,List.map_map,
      List.map_congr_left (show ∀ j ∈ σ.Re,
        signZ (oriented σ b (row i) j) = signZ ((f j).testBit i) from
        fun j hj => congrArg signZ (val i hl j hj))]
    rfl
  · intro i hl
    change row i j = _
    rw [← val i hl j hj]
    change row i j = xor _ (oriented σ b (row i) j)
    simp [oriented,signBit,xorDir]

theorem odd_price (hi : Inst37 σ) (ho : Oriented σ b c) (hf : FreeOn σ σ.Re)
    (hm : σ.Re.length = 5)
    (hd : ∀ x, σ.Dom x → parityOver σ.Re (oriented σ b x) = true → τ.Dom x)
    (hs : Sub σ τ) (ht : τ.Fp.length = 4) (hx : τ.S ⊆ σ.Re)
    (hq : 14 ≤ phi11 τ) (h : Fit τ m) : 10 ≤ m.price := by
  apply Nat.le_of_not_gt
  intro hn
  have clean := clean_four h.inst hq (by omega)
  have nc := nonconstant clean (by omega)
  obtain ⟨n,opt,hb,le⟩ := h.best nc
  obtain ⟨a,ha⟩ := opt.src.reads
  have hv := (opt.toOpt.fit h.inst).two_inputs clean (by omega)
  have hs' := ha.span opt.run clean (by omega)
    (.inl (by rw [phi11,clean.noAux] at hq; omega))
  have := hs'.length
  have := opt.run.surplus hb
  have sub : n.X.map a ⊆ σ.Re := by
    intro i he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact hx (ha _ hj).1
  obtain ⟨W,hw⟩ := split_subset hi.normal.Renodup (ha.nd opt.toOpt nc) sub
  have hl := hw.length_eq
  rw [List.length_append,List.length_map] at hl
  obtain ⟨u,T,hp,he⟩ : ∃ u T, σ.Re.Perm (u :: T) ∧ (n.X.map a = T ∨ n.X.map a = u :: T) := by
    cases W with
    | nil =>
      rw [List.append_nil] at hw
      obtain ⟨u,T,e⟩ := List.exists_cons_of_ne_nil (show n.X.map a ≠ [] by
        intro e; have := hw.length_eq;rw [e] at this;simp [hm] at this)
      exact ⟨u,T,e ▸ hw,.inr e⟩
    | cons u W =>
      rw [List.length_cons] at hl
      have := List.eq_nil_of_length_eq_zero (show W.length = 0 by omega)
      subst W
      exact ⟨_,_,hw.trans List.perm_append_comm,.inl rfl⟩
  obtain ⟨e,f,hv',ht',he'⟩ := odd_table hi ho hf hp hm hd
  have lo : n.price ≤ 9 := by omega
  unfold Net.price at lo
  obtain ⟨g,G,v,o,act,len,eq⟩ := opt.toOpt.active hb nc (by unfold Net.surplus;omega) (by omega)
  have act' : Active τ.Dom (target σ) n.X (g :: G) v o :=
    {act with result := (sub_target (inst11_of_inst37 hi) hs).symm.trans act.result}
  have disp : Displays e v n.X (f ∘ a) := by
    intro j hj
    rw [eq j hj]
    exact (he' _ (hx (ha j hj).1)).same (ha _ hj).2
  rcases he with he | he
  · exact Bool.false_ne_true ((odd_check c).1.symm.trans
      (adequate e 5 act' disp (by omega) (by rw [← List.map_map,he,ht'])))
  have he' := congrArg List.length he
  rw [List.length_map,← hp.length_eq,hm] at he'
  exact Bool.false_ne_true ((odd_check c).2.symm.trans
    (adequate e 4 act' disp (by omega) (by rw [← List.map_map,he,hv'])))

theorem parity_bound (hi : Inst37 σ) (hm : σ.Re.length = 5)
    (ht : σ.Fp.length = 5) (hl : BoolLinearForm l) (hp : p ∈ σ.Fp)
    (he : l (σ.dir p) = true) (hs : Same σ.Dom l (parityOver σ.Re)) :
    ∃ d, ∀ m, Fit (cut11 σ l p d) m → 14 ≤ phi11 (cut11 σ l p d) → 10 ≤ m.price := by
  obtain ⟨b,c,hc⟩ := orientation σ
  have hf := FreeOn.of_span (W := σ.Re) hi (by omega) (fun _ hz => hz.zero_of_real hi)
  obtain ⟨y,hy,hy'⟩ := hf.oriented b (fun _ => true)
  have ho : parityOver σ.Re (oriented σ b y) = true := by
    rw [parityOver_filter145,List.filter_eq_self.mpr hy',hm]
    rfl
  have sub := X11.netCutSub (inst11_of_inst37 hi) hl hp he (l y)
  refine ⟨l y,fun _ h hq => odd_price hi hc hf hm ?_ sub ?_ ?_ hq h⟩
  · intro x hx hx'
    apply (cut_dom11 (inst11_of_inst37 hi) hl hp he _ _).mpr
    refine ⟨hx,hs.agree hx hy ?_⟩
    have hh := hx'.trans ho.symm
    unfold oriented signBit xorDir at hh
    simp only [parityOver_xor] at hh
    simpa using hh
  · have := cut_dim11 l hp (l y)
    omega
  · intro i hi'
    have hz := (mem_reps145 (sect145 σ l p (l y)) i).mp hi'
    exact real_of_mem hi ((mem_nz145 _ i).mp hz.1).1

#print axioms parity_bound



end KnuthNet.Five
