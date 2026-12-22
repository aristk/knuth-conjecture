import KnuthConjecture.Network.ParityDegree

set_option autoImplicit false

/-! # Charging ANDs to algebraic degree

In a product of signals a new wire need occur only once. Expanding
an XOR costs no degree, and expanding an AND costs at most one. If
we select the rows that block an AND, the selector costs one degree
and the blocked gate itself is free.
-/

namespace KnuthNet.Degree

open KnuthMatrix KnuthChart

variable {D : Domain} {F : Sig → Bool} {v : Values} {U L : List Nat}
  {s t p : Sig} {i j k o : Nat} {g : Box} {G : Program}

theorem Blind.mono (h : Blind F v U k) (le : j ≤ k) : Blind F v U j :=
  fun _ hs len => h _ hs (Nat.lt_of_lt_of_le len le)

theorem Blind.extend (h : Blind F v U k)
    (step : ∀ L ⊆ U, L.length + 1 < k → F (fun x => v x i && monomial v L x) = false) :
    Blind F v (i :: U) k := by
  intro L sub len
  by_cases mem : i ∈ L
  · let R := L.filter (fun j => j != i)
    have hr : R ⊆ U := by
      intro j hj
      obtain ⟨hm,ne⟩ := List.mem_filter.mp hj
      exact (List.mem_cons.mp (sub hm)).resolve_left (by simpa using ne)
    have short : R.length < L.length := by
      apply Nat.lt_of_not_ge
      intro he
      have eq : R = L := List.filter_sublist.eq_of_length_le he
      have : i ∈ R := eq.symm ▸ mem
      simp [R] at this
    have e : monomial v L = fun x => v x i && monomial v R x := by
      funext x
      unfold monomial
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true,Bool.and_eq_true]
      constructor
      · intro all
        exact ⟨all _ mem,fun _ e => all _ (List.mem_filter.mp e).1⟩
      rintro ⟨hi,all⟩ j hj
      by_cases he : j = i
      · exact he.symm ▸ hi
      exact all j (List.mem_filter.mpr ⟨hj,by simpa using he⟩)
    rw [e]
    exact step R hr (by omega)
  exact h L (fun _ hm => (List.mem_cons.mp (sub hm)).resolve_left
    (fun e => mem (e ▸ hm))) len

theorem Parity.and_same (par : Parity D F) (hp : F p = false)
    (hs : Same D s t) (he : F (fun x => t x && p x) = false) :
    F (fun x => s x && p x) = false := (par.flip hp hs).trans he

theorem Blind.factor (h : Blind F v U k) (hi : i ∈ U) (hl : L ⊆ U)
    (len : L.length + 1 < k) : F (fun x => v x i && monomial v L x) = false := by
  have := h _ (List.cons_subset.mpr ⟨hi,hl⟩) len
  unfold monomial at this ⊢
  simpa only [List.all_cons] using this

theorem Blind.phase (h : Blind F v U k) (par : Parity D F)
    (hi : i ∈ U) (hl : L ⊆ U) (len : L.length + 1 < k) (p : Bool) :
    F (fun x => xor p (v x i) && monomial v L x) = false :=
  par.and_same (h L hl (by omega)) (Same.of_phase (g := wire v i) (b := p)
    (fun _ _ => rfl)) (h.factor hi hl len)

theorem Blind.gate (h : Blind F v U k) (par : Parity D F)
    (ha : g.a ∈ U) (hb : g.b ∈ U) (ok : g.ok D v) :
    Blind F v (g.dst :: U) (k - g.conj.toNat) := by
  apply (h.mono (Nat.sub_le _ _)).extend
  intro L hl len
  have zero := h L hl (by omega)
  unfold Box.ok Op at ok
  split at ok
  · rename_i e
    rw [e, Bool.toNat_true] at len
    obtain ⟨a,b,op⟩ := ok
    apply par.and_same zero op
    simp only [wire,Bool.and_assoc]
    apply par.and_same (h.phase par hb hl (by omega) b)
      (Same.of_phase (g := wire v g.a) (b := a) (fun _ _ => rfl))
    have step := h.phase par hb (List.cons_subset.mpr ⟨ha,hl⟩) (by simp;omega) b
    simpa only [wire,monomial,List.all_cons,Bool.and_left_comm,Bool.and_comm,Bool.and_assoc] using step
  apply par.and_same zero ok
  have e := par.add (fun x => v x g.a && monomial v L x) (fun x => v x g.b && monomial v L x)
  rw [h.factor ha hl (by omega),h.factor hb hl (by omega),Bool.xor_self] at e
  apply Eq.trans _ e
  exact par.congr (fun x _ => by cases monomial v L x <;> simp [wire])

def focus (F : Sig → Bool) (p : Sig) (s : Sig) := F (fun x => p x && s x)

theorem Parity.focused (h : Parity D F) (p : Sig) :
    Parity (fun x => D x ∧ p x = true) (focus F p) := by
  constructor
  · intro l r e
    apply h.congr
    intro x hx
    cases hp : p x with
    | false => rfl
    | true => rw [e x ⟨hx,hp⟩]
  intro l r
  unfold focus
  rw [← h.add]
  exact h.congr fun x _ => by cases p x <;> simp

theorem Blind.focused (h : Blind F v U k) (par : Parity D F)
    (hi : i ∈ U) (same : Same D p (wire v i)) :
    Blind (focus F p) v U (k - 1) := by
  intro L sub len
  exact par.and_same (h _ sub (by omega)) same (h.factor hi sub (by omega))

theorem Blind.constant (h : Blind F v U k) (par : Parity D F) (fix : Fixed D (wire v i)) :
    Blind F v (i :: U) k := by
  apply h.extend
  intro L sub len
  obtain ⟨b,hb⟩ := fix
  have eq := par.congr (s := fun x => v x i && monomial v L x)
    (t := fun x => b && monomial v L x)
    (fun x hx => congrArg (fun c => c && monomial v L x) (hb _ hx))
  rw [eq]
  cases b
  · simpa only [Bool.false_and] using par.zero
  simp only [Bool.true_and]
  exact h L sub (by omega)

theorem Blind.output (h : Blind F v U k) (par : Parity D F)
    (hi : i ∈ U) (same : Same D s (wire v i)) (len : 1 < k) : F s = false := by
  have eq := h [] (List.nil_subset _) (by simp; omega)
  have he := h [i] (by simpa) (by simpa)
  have step := par.and_same eq same (by
    unfold monomial at he ⊢
    simpa [wire] using he)
  simpa [monomial] using step

theorem and_count_cons (g : Box) (G : Program) :
    ((g :: G).filter Box.conj).length = g.conj.toNat + (G.filter Box.conj).length := by
  cases e : g.conj <;> simp [e,Nat.add_comm]

theorem Blind.program (h : Blind F v U k) (par : Parity D F) (ch : Chain U G o)
    (snd : Sound D v G) (ans : Same D s (wire v o)) (len : (G.filter Box.conj).length + 1 < k) :
    F s = false := by
  induction G generalizing k U with
  | nil => exact h.output par ch ans len
  | cons g G ih =>
    rw [and_count_cons] at len
    exact ih (h.gate par ch.1 ch.2.1 snd.head) ch.2.2.2 snd.tail (by omega)

#print axioms Blind.program

/-- Suppose a translation preserves the answer, and choosing either
    representative of each pair leaves odd parity. At minimum AND
    count, every AND must see the same inputs on both points. -/
theorem Blind.preserve (h : Blind F v U k) (par : Parity D F)
    (ch : Chain U G o) (snd : Sound D v G) (ans : Same D s (wire v o))
    (len : (G.filter Box.conj).length + 1 < k)
    {t : Bits → Bits} (odd : ∀ p : Sig, (∀ x, D x → p (t x) = !p x) → focus F p s = true)
    (sub : ∀ x, D x → D (t x))
    (prim : ∀ i ∈ U, ∃ b, ∀ x, D x → xor (v x i) (v (t x) i) = b) :
    ∀ g ∈ G, g.conj = true → ∀ x, D x → v x g.a = v (t x) g.a ∧ v x g.b = v (t x) g.b := by
  induction G generalizing k U with
  | nil => simp
  | cons g G ih =>
    rw [and_count_cons] at len
    obtain ⟨a,ha⟩ := prim _ ch.1
    obtain ⟨b,hb⟩ := prim _ ch.2.1
    have fixed (e : g.conj = true) (x) (hx : D x) :
        v x g.a = v (t x) g.a ∧ v x g.b = v (t x) g.b := by
      have op := snd.head
      rw [Box.ok,Op,ite_eq_left e] at op
      obtain ⟨p,q,he⟩ := op
      have keep (i) (hi : i ∈ U) (l : Bool)
          (diff : ∀ y, D y → xor (v y i) (v (t y) i) = l)
          (r : Bool) (block : ∀ y, D y → v y i = r →
            (xor p (v y g.a) && xor q (v y g.b)) = false) :
          v x i = v (t x) i := by
        cases l
        · exact bxor_false145 (diff _ hx)
        let cond : Sig := fun y => xor (!r) (v y i)
        let E : Domain := fun y => D y ∧ cond y = true
        have hpar := par.focused cond
        have low := h.focused par hi (p := cond) (Same.of_phase (b := !r) (fun _ _ => rfl))
        have hf : Fixed E (wire v g.dst) := by
          apply (he.restrict (fun _ h => h.1)).fixed
          exact ⟨false,fun y hy => block y hy.1 (by symm;simpa [cond] using hy.2)⟩
        have no := (low.constant hpar hf).program hpar ch.2.2.2
          (snd.tail.restrict (fun _ h => h.1)) (ans.restrict (fun _ h => h.1)) (by
            rw [e,Bool.toNat_true] at len;omega)
        have yes := odd cond (fun y hy => by
          have ne : v (t y) i ≠ v y i := by
            intro eq
            have := diff y hy
            simp [eq] at this
          simp [cond,Bool.eq_not_of_ne ne])
        exact (Bool.false_ne_true (no.symm.trans yes)).elim
      exact ⟨keep _ ch.1 a ha p (by intro y _ h; simp [h]),
        keep _ ch.2.1 b hb q (by intro y _ h; simp [h])⟩
    have hh : ∃ c, ∀ x, D x → xor (v x g.dst) (v (t x) g.dst) = c := by
      have op := snd.head
      unfold Box.ok Op at op
      split at op
      · rename_i e
        obtain ⟨p,q,he⟩ := op
        refine ⟨false,fun x hx => ?_⟩
        obtain ⟨hu,hv⟩ := fixed e x hx
        exact (he.diff hx (sub x hx)).trans (by simp [wire,hu,hv])
      refine ⟨xor a b,fun x hx => ?_⟩
      exact (op.diff hx (sub x hx)).trans (by
        simp only [wire,xor_exchange (v x g.a) (v x g.b),ha _ hx,hb _ hx])
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact fixed
    exact ih (h.gate par ch.1 ch.2.1 snd.head) ch.2.2.2 snd.tail (by omega)
      (fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hh) (prim i)) _ hu

#print axioms Blind.preserve

end KnuthNet.Degree
