import KnuthConjecture.Network.Compile

set_option autoImplicit false

/-! # A finite search on pairs of assignments

A bit in the goal mask stands for a pair of rows with different answers.
Each available signal is stored as the two columns on these rows. At a
gate we try the five binary operations up to negation. An operand is
kept exactly when it occurs again. A branch can only succeed if the
remaining signals still distinguish every required pair.
-/

namespace KnuthNet.TableSearch

open KnuthMatrix

/-- Two blocks of 32 × 32 bits allow all pairs of rows on five bits. -/
def diff (x : Nat) := Nat.xor x (Nat.shiftRight x 1024)

def separation : List Nat → Nat
  | [] => 0
  | x :: L => Nat.lor (diff x) (separation L)

def gates (x y : Nat) (k : Nat → Bool) : Bool :=
  let z := Nat.land x y
  k (Nat.xor x y) || k z || k (Nat.xor x z) || k (Nat.xor y z) || k (Nat.lor x y)

def tryGate (t x y : Nat) (f : List Nat → Bool) (R : List Nat) : Bool :=
  gates x y fun z => Nat.beq (Nat.land (separation (z :: R)) t) t && f (z :: R)

/-- Filter the case when neither operand occurs in the suffix. -/
def trial (once : Bool) (t k : Nat) (f : List Nat → Bool) (x y : Nat) (R : List Nat) : Bool :=
  (once && tryGate t x y f R) ||
  match k with
  | 0 => false
  | b+1 => tryGate t x y f (x :: R) || tryGate t x y f (y :: R) ||
    (!Nat.beq b 0 && gates x y fun z => f (z :: x :: y :: R))

/-- Retaining an operand spends one of the occurrences in excess of a tree. -/
def step := trial true

def right (r : Nat → Nat → List Nat → Bool) (x : Nat) (A : List Nat) : List Nat → Bool
  | [] => false
  | y :: L => r x y (A ++ L) || right r x (y :: A) L

def pairs (r : Nat → Nat → List Nat → Bool) (A : List Nat) : List Nat → Bool
  | [] => false
  | x :: L => right r x A L || pairs r (x :: A) L

def possible (t : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | g+1, L =>
    if L.length < 2 then true else
    pairs (step t (g+2-L.length) (possible t g)) [] L

/-- Fix the order of the first operands before choosing the sample rows. -/
def first (t g x y : Nat) (R : List Nat) : Bool :=
  step t (g + 1 - (R.length + 2)) (possible t (g-1)) x y R

variable {x y t : Nat} {L R A : List Nat} {r : Nat → Nat → List Nat → Bool}

private theorem right_of_mem (h : y ∈ L)
    (hr : ∀ B, (A ++ L).Perm (y :: B) → r x y B = true) : right r x A L = true := by
  induction L generalizing A with
  | nil => contradiction
  | cons u L ih =>
    rw [right, Bool.or_eq_true]
    rcases List.mem_cons.mp h with e | h'
    · subst u
      exact .inl (hr _ List.perm_middle)
    exact .inr (ih h' fun B hb => hr B (List.perm_middle.trans hb))

theorem pairs_of_perm (hp : L.Perm (x :: y :: R))
    (hr : ∀ B, (A ++ L).Perm (x :: y :: B) → r x y B = true ∧ r y x B = true) :
    pairs r A L = true := by
  induction L generalizing R A with
  | nil => have := hp.length_eq; simp at this
  | cons u L ih =>
    rw [pairs, Bool.or_eq_true]
    by_cases ex : u = x
    · subst u
      exact .inl (right_of_mem (hp.cons_inv.mem_iff.mpr List.mem_cons_self) fun B hb =>
        (hr B (List.perm_middle.trans (hb.cons x))).1)
    by_cases ey : u = y
    · subst u
      have h := (hp.trans (.swap y x R)).cons_inv
      exact .inl (right_of_mem (h.mem_iff.mpr List.mem_cons_self) fun B hb =>
        (hr B ((List.perm_middle.trans (hb.cons y)).trans (.swap x y B))).2)
    have hu : u ∈ R := by simpa [ex, ey] using (hp.mem_iff.mp List.mem_cons_self)
    have ht : L.Perm (x :: y :: R.erase u) :=
      (((hp.trans (((List.perm_cons_erase hu).cons y).cons x)).trans
        ((List.Perm.swap u y _).cons x)).trans (.swap u x _)).cons_inv
    exact .inr (ih ht fun B hb => hr B (List.perm_middle.trans hb))

variable {D : Domain} {s u w : Sig} {b : Bool}

structure Samples (D : Domain) (s : Sig) (t : Nat) where
  row : Nat → Bits
  valid : ∀ i, D (row i)
  required : ∀ i, t.testBit i = true → i < 1024 ∧ s (row i) ≠ s (row (1024 + i))

/-- The order of the rows is common to all columns. -/
def Shows (e : Samples D s t) (u : Sig) (x : Nat) : Prop :=
  ∃ a : Bool, ∀ i, i < 2048 → u (e.row i) = xor a (x.testBit i)

variable {e : Samples D s t}

theorem Shows.same (h : Shows e u x) (he : Same D w u) : Shows e w x := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨a, ha⟩ := he.phase
  exact ⟨xor a c, fun i hi => by rw [ha _ (e.valid i), hc _ hi, Bool.xor_assoc]⟩

private theorem gates_and (e : Samples D s t) {k : Nat → Bool} (a b : Bool)
    (h : ∀ z, Shows e u z → k z = true)
    (he : ∀ i, i < 2048 → u (e.row i) =
      (xor a (x.testBit i) && xor b (y.testBit i))) : gates x y k = true := by
  simp only [gates, Bool.or_eq_true]
  cases a <;> cases b
  · exact .inl (.inl (.inl (.inr (h _ ⟨false, fun i hi => by
      simp [he _ hi, Nat.testBit_and]⟩))))
  · refine .inl (.inl (.inr (h _ ⟨false, ?_⟩)))
    intro i hi
    rw [he i hi]
    change _ = xor false ((x ^^^ (x &&& y)).testBit i)
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  · refine .inl (.inr (h _ ⟨false, ?_⟩))
    intro i hi
    rw [he i hi]
    change _ = xor false ((y ^^^ (x &&& y)).testBit i)
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> rfl
  refine .inr (h _ ⟨true, ?_⟩)
  intro i hi
  rw [he i hi]
  change _ = xor true ((x ||| y).testBit i)
  rw [Nat.testBit_or]
  cases x.testBit i <;> cases y.testBit i <;> rfl

theorem Shows.gates {v : Sig} {k : Nat → Bool} (hu : Shows e u x) (hv : Shows e v y)
    (ho : Op D b u v w) (h : ∀ z, Shows e w z → k z = true) : gates x y k = true := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨c, hc⟩ := hv
  cases b
  · simp only [TableSearch.gates, Bool.or_eq_true]
    refine .inl (.inl (.inl (.inl (h _ (Shows.same ⟨xor a c, ?_⟩
      (show Same D w (fun p => xor (u p) (v p)) from ho))))))
    intro i hi
    change xor (u (e.row i)) (v (e.row i)) = xor _ ((x ^^^ y).testBit i)
    rw [ha _ hi, hc _ hi, xor_exchange, Nat.testBit_xor]
  obtain ⟨d, f, he⟩ := (show ∃ d f, Same D w (fun p => xor d (u p) && xor f (v p)) from ho)
  apply gates_and e (xor d a) (xor f c) (u := fun p => xor d (u p) && xor f (v p))
    (fun z hz => h z (hz.same he))
  intro i hi
  rw [ha _ hi, hc _ hi, Bool.xor_assoc, Bool.xor_assoc]

private theorem diff_eq (hu : Shows e u x) {i : Nat} (hi : i < 1024)
    (hd : (diff x).testBit i = false) : u (e.row i) = u (e.row (1024+i)) := by
  obtain ⟨a, ha⟩ := hu
  change (x ^^^ (x >>> 1024)).testBit i = false at hd
  rw [Nat.testBit_xor, Nat.testBit_shiftRight] at hd
  rw [ha _ (by omega), ha _ (by omega), bxor_false145 hd]

private theorem uncovered {i : Nat} (h : (separation L).testBit i = false) (hx : x ∈ L) :
    (diff x).testBit i = false := by
  induction L with
  | nil => contradiction
  | cons y L ih =>
    change (diff y ||| separation L).testBit i = false at h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    exact ih h.2 hx

#print axioms Shows.gates

variable {v : Values} {o : Nat} {U : List Nat} {G : Program} {f : Nat → Nat} {g : Box}

structure Active (D : Domain) (s : Sig) (U : List Nat) (G : Program) (v : Values) (o : Nat) : Prop where
  chain : Chain U G o
  sound : Sound D v G
  result : Same D s (wire v o)
  live : Live G o
  used : ∀ i ∈ U, i ∈ refs G o
  nd : U.Nodup
  different : ∀ g ∈ G, g.a ≠ g.b

theorem Active.length (h : Active D s U G v o) : U.length ≤ G.length + 1 := by
  have hh := nodup_length_le145 (U ++ ids G) (refs G o) (h.chain.names h.nd) (by
    intro i hi
    rcases List.mem_append.mp hi with hm | hm
    · exact h.used _ hm
    obtain ⟨g, hg, rfl⟩ := mem_ids.mp hm
    exact h.live _ hg)
  rw [length_refs, List.length_append, ids, List.length_map] at hh
  omega

def Displays (e : Samples D s t) (v : Values) (U : List Nat) (f : Nat → Nat) :=
  ∀ i ∈ U, Shows e (wire v i) (f i)

theorem Displays.cover (he : Displays e v U f) (hl : L.Perm (U.map f))
    (h : ∀ x, D x → ∀ y, D y → (∀ i ∈ U, v x i = v y i) → s x = s y) :
    Nat.beq (Nat.land (separation L) t) t = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  change (separation L &&& t).testBit i = _
  rw [Nat.testBit_and]
  cases ht : t.testBit i
  · simp
  rw [Bool.and_true]
  apply Classical.byContradiction
  intro hn
  obtain ⟨hi, hno⟩ := e.required i ht
  apply hno
  apply h _ (e.valid i) _ (e.valid _)
  intro k hk
  exact diff_eq (he k hk) hi (uncovered (Bool.eq_false_iff.mpr hn)
    (hl.mem_iff.mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)))

theorem Active.cover (h : Active D s U G v o) (he : Displays e v U f) (hl : L.Perm (U.map f)) :
    Nat.beq (Nat.land (separation L) t) t = true := by
  exact he.cover hl (fun _ hx _ hy ha =>
    h.result.agree hx hy (h.chain.agree h.sound hx hy ha))

theorem Active.tail (h : Active D s U (g :: G) v o) (he : Displays e v U f)
    (hz : Shows e (wire v g.dst) x) (hsub : ∀ i ∈ R, i ∈ U)
    (hr : ∀ i ∈ U, i ∈ R ↔ i ∈ refs G o) (hn : R.Nodup) :
    ∃ d, Active D s (g.dst :: R) G v o ∧ Displays e v (g.dst :: R) d ∧
      (g.dst :: R).map d = x :: R.map f ∧ (∀ i ∈ R, d i = f i) := by
  have hc := h.chain.2.2.2
  have hu : g.dst ∉ R := fun hh => h.chain.2.2.1 (hsub _ hh)
  have tail : Chain (g.dst :: R) G o := by
    apply hc.change
    · intro i hi hm
      rcases List.mem_cons.mp hm with rfl | hu'
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ ((hr _ hu').mpr hi)
    intro i hi
    apply hc.sep
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (hsub _ hi)
  have used : ∀ i ∈ g.dst :: R, i ∈ refs G o := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.live.first h.chain
    exact (hr i (hsub i hi)).mp hi
  let d i := if i = g.dst then x else f i
  have eq (i) (hi : i ∈ R) : d i = f i := ite_eq_right (fun e : i = g.dst => hu (e ▸ hi))
  refine ⟨d, ⟨tail, h.sound.tail, h.result, h.live.tail h.chain, used,
    List.nodup_cons.mpr ⟨hu, hn⟩, fun g hg => h.different g (List.mem_cons_of_mem _ hg)⟩,
    ?_, by rw [List.map_cons, List.map_congr_left eq]; simp [d], eq⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · simpa [d] using hz
  rw [eq i hi]
  exact he i (hsub i hi)

def Adequate (e : Samples D s t) (m : Nat) (k : List Nat → Bool) : Prop :=
  ∀ {U G v o f L}, Active D s U G v o → Displays e v U f → G.length ≤ m →
    L.Perm (U.map f) → k L = true

theorem Active.trial_ok (h : Active D s U (g :: G) v o) (he : Displays e v U f)
    {i j m : Nat} {k : List Nat → Bool} {once : Bool}
    (ik : ∀ {V d K}, Active D s V G v o → Displays e v V d → K.Perm (V.map d) →
      (∀ r ∈ R, r ∈ V ∧ d r = f r) → k K = true)
    (hm : G.length ≤ m) (hf : i ∉ refs G o → j ∉ refs G o → once = true)
    (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a))
    (hu : U.Perm (i :: j :: R)) (hl : L.Perm (R.map f)) :
    trial once t (m + 2 - U.length) k (f i) (f j) L = true := by
  have hop : Op D g.conj (wire v i) (wire v j) (wire v g.dst) := by
    rcases hand with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.sound.head
    exact (show Op D _ _ _ _ from h.sound.head).swap
  have hnd := hu.nodup_iff.mp h.nd
  obtain ⟨hin, hnd'⟩ := List.nodup_cons.mp hnd
  obtain ⟨hjn, hnr⟩ := List.nodup_cons.mp hnd'
  have hi := hu.mem_iff.mpr List.mem_cons_self
  have hj := hu.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have sub (q) (hq : q ∈ R) := hu.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
  have mem (q) (hq : q ∈ U) :
      q ∈ refs G o ↔ q ∈ R ∨ q = i ∧ i ∈ refs G o ∨ q = j ∧ j ∈ refs G o := by
    by_cases hi' : q = i
    · subst q
      simp [show i ∉ R from fun hh => hin (List.mem_cons_of_mem _ hh),
        show i ≠ j from fun hh => hin (List.mem_cons.mpr (.inl hh))]
    by_cases hj' : q = j
    · subst q
      simp [hjn, hi']
    have hh : q ∈ R := (List.mem_cons.mp ((List.mem_cons.mp (hu.mem_iff.mp hq)).resolve_left
      hi')).resolve_left hj'
    have ht := h.used q hq
    have hh' : q ∈ refs G o := by
      rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [refs, hi', hj'] using ht
    simp [hh, hh']
  have ready (B C : List Nat) (hb : ∀ q ∈ B, q ∈ U) (hn : B.Nodup)
      (hr : ∀ q ∈ U, q ∈ B ↔ q ∈ refs G o) (hc : C.Perm (B.map f)) :
      B.length ≤ m ∧ tryGate t (f i) (f j) k C = true ∧
        gates (f i) (f j) (fun z => k (z :: C)) = true := by
    have run (z) (hz : Shows e (wire v g.dst) z) :
        B.length ≤ m ∧ Nat.beq (Nat.land (separation (z :: C)) t) t = true ∧
        k (z :: C) = true := by
      obtain ⟨d, ht, hd, heq, hd'⟩ := h.tail he hz hb hr hn
      have hp : (z :: C).Perm ((g.dst :: B).map d) := by rw [heq]; exact hc.cons z
      have hh := ht.length
      rw [List.length_cons] at hh
      refine ⟨by omega, ht.cover hd hp, ik ht hd hp ?_⟩
      intro r hr'
      have hB := (hr _ (sub r hr')).mpr ((mem r (sub r hr')).mpr (.inl hr'))
      exact ⟨List.mem_cons_of_mem _ hB, hd' _ hB⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Classical.byContradiction
      intro hn'
      have hl' : gates (f i) (f j) (fun _ => false) = true :=
        Shows.gates (he _ hi) (he _ hj) hop (fun z hz => (hn' (run z hz).1).elim)
      contradiction
    · exact Shows.gates (he _ hi) (he _ hj) hop fun z hz => Bool.and_eq_true_iff.mpr (run z hz).2
    exact Shows.gates (he _ hi) (he _ hj) hop fun z hz => (run z hz).2.2
  have len := hu.length_eq
  simp only [List.length_cons] at len
  rw [trial.eq_def, Bool.or_eq_true]
  by_cases ia : i ∈ refs G o
  · by_cases jb : j ∈ refs G o
    · have h := ready (i :: j :: R) (f i :: f j :: L) (fun _ => hu.mem_iff.mpr) hnd
        (fun q hq => by rw [mem q hq]; simp [ia, jb, or_comm, or_assoc])
        ((hl.cons _).cons _)
      have := h.1
      simp only [List.length_cons] at this
      right
      match hk : m + 2 - U.length with
      | 0 => omega
      | n+1 =>
        apply Bool.or_eq_true _ _ |>.mpr
        exact .inr (Bool.and_eq_true_iff.mpr ⟨by cases n <;> first | rfl | omega, h.2.2⟩)
    have h := ready (i :: R) (f i :: L) (by simp [hi]; exact sub)
      (List.nodup_cons.mpr ⟨fun h => hin (List.mem_cons_of_mem _ h), hnr⟩)
      (fun q hq => by rw [mem q hq]; simp [ia, jb, or_comm]) (hl.cons _)
    have := h.1
    rw [List.length_cons] at this
    right
    match hk : m + 2 - U.length with
    | 0 => omega
    | _+1 => simp [h.2.1]
  by_cases jb : j ∈ refs G o
  · have h := ready (j :: R) (f j :: L) (by simp [hj]; exact sub) hnd'
      (fun q hq => by rw [mem q hq]; simp [ia, jb, or_comm]) (hl.cons _)
    have := h.1
    rw [List.length_cons] at this
    right
    match hk : m + 2 - U.length with
    | 0 => omega
    | _+1 => simp [h.2.1]
  exact .inl (Bool.and_eq_true_iff.mpr ⟨hf ia jb, (ready R L sub hnr
    (fun q hq => by rw [mem q hq]; simp [ia, jb]) hl).2.1⟩)

private theorem Active.step_ok (h : Active D s U (g :: G) v o) (he : Displays e v U f)
    {i j m : Nat} {k : List Nat → Bool} (ik : Adequate e m k) (hm : G.length ≤ m)
    (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a))
    (hu : U.Perm (i :: j :: R)) (hl : L.Perm (R.map f)) :
    step t (m + 2 - U.length) k (f i) (f j) L = true :=
  h.trial_ok (once := true) (k := k) he (fun hr hd hp _ => ik hr hd hm hp)
    hm (fun _ _ => rfl) hand hu hl

theorem adequate (e : Samples D s t) (m : Nat) : Adequate e m (possible t m) := by
  induction m with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _
    rfl
  | succ m ih =>
    intro U G v o f L h he hm hl
    have len : L.length = U.length := by simpa using hl.length_eq
    rw [possible]
    split
    · rfl
    rename_i hsize
    cases G with
    | nil =>
      have := h.length
      rw [List.length_nil] at this
      omega
    | cons g G =>
      have hne := h.different g List.mem_cons_self
      have ha := h.chain.1
      have hb := (List.mem_erase_of_ne hne.symm).mpr h.chain.2.1
      have hp := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb).cons g.a)
      have hu := hl.trans (hp.map f)
      rw [List.map_cons, List.map_cons] at hu
      rw [len]
      apply pairs_of_perm hu
      intro B hB
      rw [List.nil_append] at hB
      have eq := (hB.symm.trans hu).cons_inv.cons_inv
      have hg := Nat.le_of_succ_le_succ hm
      exact ⟨h.step_ok he ih hg (.inl ⟨rfl, rfl⟩) hp eq,
        h.step_ok he ih hg (.inr ⟨rfl, rfl⟩) (hp.trans (.swap _ _ _)) eq⟩

theorem Active.first (h : Active D s U (g :: G) v o) (he : Displays e v U f) {i j m : Nat}
    (hm : (g :: G).length ≤ m) (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a))
    (hu : U.Perm (i :: j :: R)) (hl : L.Perm (R.map f)) :
    first t m (f i) (f j) L = true := by
  have hh := hu.length_eq
  have len := hl.length_eq
  rw [List.length_map] at len
  rw [List.length_cons, List.length_cons] at hh
  rw [List.length_cons] at hm
  rw [TableSearch.first, show m + 1 - (L.length + 2) = m - 1 + 2 - U.length by omega]
  exact h.step_ok he (adequate e _) (by omega) hand hu hl

#print axioms Active.first

end KnuthNet.TableSearch
