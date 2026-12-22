import KnuthConjecture.Network.OddFive
import KnuthConjecture.Network.OddSigns
import KnuthConjecture.Network.PaidIsolated

set_option autoImplicit false

/-! # The two parity faces of five independent signs

At least one of the two faces costs ten, even if all five
coordinates are available to the circuit. -/

namespace KnuthNet.Five

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ τ : State145} {m : Net} {l : Sig} {b c : Bool} {u p : Nat} {T : List Nat}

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
  have free : FreeOn σ (u :: T) := by
    intro w
    obtain ⟨x,hx,eq⟩ := hf w
    exact ⟨x,hx,fun _ e => eq _ (hp.mem_iff.mpr e)⟩
  have len := hp.length_eq
  rw [List.length_cons] at len
  obtain ⟨l,lab,real⟩ := odd_basis (inst11_of_inst37 hi) hp free (by omega) b
  have pm : (signedFive true).Perm (σ.Re.map l) := lab ▸ (hp.map l).symm
  have lo : n.price ≤ 9 := by omega
  unfold Net.price at lo
  obtain ⟨g,G,v,o,act,size,eq⟩ := opt.toOpt.active hb nc (by unfold Net.surplus;omega) (by omega)
  let D := sectionOdd σ b
  have incl (x) (hx : D x) : τ.Dom x := hd _ hx.1 hx.2
  have read (i) (hi : i ∈ n.X) : a i ∈ σ.Re ∧ Same D (wire v i) (coord (a i)) := by
    rw [eq _ hi]
    exact ⟨hx (ha _ hi).1,(ha _ hi).2.restrict incl⟩
  have sound := act.sound.restrict incl
  have ans := ((sub_target (inst11_of_inst37 hi) hs).symm.trans act.result).restrict incl
  have cost {L : List (Quad → Bool)} {d : Nat} (perm : L.Perm ((n.X.map a).map l))
      (low : Restriction.Lower (five 4 true c) L d) : d ≤ n.gates := by
    obtain ⟨model⟩ := signed (inst11_of_inst37 hi) ho l pm perm read real
    rw [as_five] at model
    have := low.cost act.chain sound ans act.nd model
    omega
  rcases he with he | he
  · have tail : T.map l = quad := (List.cons.inj lab).2
    have := cost (by rw [he,tail]) (odd_four c)
    omega
  have := cost (by rw [he,lab]) (odd_five c)
  have := congrArg List.length he
  rw [List.length_map,← hp.length_eq,hm] at this
  omega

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
