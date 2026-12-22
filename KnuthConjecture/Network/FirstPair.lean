import KnuthConjecture.Network.Restrictions

set_option autoImplicit false

/-! # The first gate on independent inputs

With n gates for n essential variables, at least one operand of
the first gate occurs just once. An AND can then hide that operand.
An XOR lets us change basis and continue with one fewer gate.
With only n−1 gates both operands are private.
-/

namespace KnuthNet.Restriction

open KnuthMatrix TableSearch

variable {α β : Type} {D : Domain} {s : Sig} {v : Values} {U T : List Nat}
  {o i j : Nat} {G : Program} {g : Box} {f a b : α → Bool} {L R : List (α → Bool)}

def pair (p : Bool → Bool → Bool) (a b : α → Bool) : α → Bool :=
  fun x => p (a x) (b x)

/-- A single bit cannot distinguish all the different cofactors. -/
def Rows (f a b : α → Bool) (R : List (α → Bool)) : Prop :=
  ∀ p : Bool → Bool → Bool, ¬Determines f (pair p a b :: R)

def Exposed (f b : α → Bool) (R : List (α → Bool)) : Prop :=
  ∀ c, ∃ x y, b x = c ∧ b y = c ∧ (∀ r ∈ R, r x = r y) ∧ f x ≠ f y

theorem Rows.swap (h : Rows f a b R) : Rows f b a R :=
  fun p => h (fun x y => p y x)

theorem Rows.perm (h : Rows f a b R) (he : R.Perm L) : Rows f a b L := by
  intro p hd
  exact h p fun x y eq => hd x y fun _ ht => eq _ ((he.cons _).mem_iff.mpr ht)

theorem Rows.essential (h : Rows f a b R) : ¬Determines f (b :: R) :=
  h (fun _ y => y)

theorem Exposed.essential (h : Exposed f b R) : ¬Determines f (b :: R) := by
  obtain ⟨x, y, hx, hy, rest, ne⟩ := h false
  exact fun det => ne (det x y (fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hx.trans hy.symm
    exact rest _ ht))

theorem essential_of_pairs (hl : 2 ≤ L.length)
    (h : ∀ a b R, L.Perm (a :: b :: R) → ¬Determines f (b :: R)) :
    Essential f L := by
  intro a R hp
  cases R with
  | nil => rw [hp.length_eq] at hl; contradiction
  | cons b R => exact h a b R hp

theorem Essential.changes (h : Essential f L) (hl : 0 < L.length) : Changes f := by
  apply Classical.byContradiction
  intro hc
  cases L with
  | nil => contradiction
  | cons a R => exact h a R .rfl (fun x y _ => Classical.byContradiction
      (fun ne => hc ⟨x, y, ne⟩))

private theorem room (h : Active D s U (g :: G) v o) (nd : T.Nodup) (sub : T ⊆ U)
    (use : ∀ i ∈ T, i ∈ refs G o) : T.length ≤ G.length := by
  have hc := h.chain.2.2.2
  have hl := h.live.tail h.chain
  have nd'' : (g.dst :: (T ++ ids G)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun hh => ?_, nd, hc.nd, ?_⟩
    · rcases List.mem_append.mp hh with hm | hm
      · exact h.chain.2.2.1 (sub hm)
      exact hc.sep List.mem_cons_self hm
    intro x hx y hy he
    subst y
    exact hc.sep (List.mem_cons_of_mem _ (sub hx)) hy
  have hh := nodup_length_le145 _ (refs G o) nd'' (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.live.first h.chain
    rcases List.mem_append.mp hi with hi | hi
    · exact use _ hi
    obtain ⟨b, hb, rfl⟩ := mem_ids.mp hi
    exact hl _ hb)
  rw [length_refs, List.length_cons, List.length_append, ids, List.length_map] at hh
  omega

theorem residual (h : Active D s U (g :: G) v o) (sub : T ⊆ U)
    (keep : ∀ i ∈ U, i ∈ refs G o → i ∈ T) : Chain (g.dst :: T) G o := by
  have hc := h.chain.2.2.2
  apply hc.change
  · intro i hr hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (keep _ hi hr)
  intro i hi
  apply hc.sep
  rcases List.mem_cons.mp hi with rfl | hi
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (sub hi)

def Model.next (m : Model D s v U f L) (sub : T ⊆ U) (fresh : g.dst ∉ U)
    (hv : ∃ p, ∀ x, v (m.row x) g.dst = xor p (a x)) :
    Model D s v (g.dst :: T) f (a :: T.map m.label) := by
  let l i := if i = g.dst then a else m.label i
  have eq (i) (hi : i ∈ T) : l i = m.label i :=
    ite_eq_right (fun e : i = g.dst => fresh (e ▸ sub hi))
  refine ⟨m.row, m.valid, l, ?_, ?_, m.out⟩
  · rw [List.map_cons, List.map_congr_left eq]
    simp [l]
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · simpa [l] using hv
  rw [eq i hi]
  exact m.read _ (sub hi)

def corner (a b x y : Bool) := xor a x && xor b y

def Binary (q : Bool → Bool → Bool) : Prop := q = xor ∨ ∃ a b, q = corner a b

theorem Model.gate (m : Model D s v U f L) (act : Active D s U (g :: G) v o) :
    ∃ q, Binary q ∧ ∃ p : Bool, ∀ x,
      v (m.row x) g.dst = xor p (pair q (m.label g.a) (m.label g.b) x) := by
  obtain ⟨a, ha⟩ := m.read _ act.chain.1
  obtain ⟨b, hb⟩ := m.read _ act.chain.2.1
  have op := act.sound.head
  unfold Box.ok Op at op
  split at op
  · obtain ⟨c, d, h⟩ := op
    obtain ⟨p, hp⟩ := h.phase
    refine ⟨corner (xor c a) (xor d b), .inr ⟨_,_,rfl⟩, p, fun x => ?_⟩
    simpa only [wire, ha, hb, pair, corner,Bool.xor_assoc] using hp _ (m.valid x)
  obtain ⟨p, hp⟩ := op.phase
  refine ⟨xor,.inl rfl,xor p (xor a b),fun x => ?_⟩
  simpa only [wire, ha, hb, pair,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    using hp _ (m.valid x)

variable {d : Nat}

def Missing (f : α → Bool) (L : List (α → Bool)) (d : Nat) : Prop :=
  ∀ a R, L.Perm (a :: R) → Determines f R → Lower f R d

theorem Essential.missing (h : Essential f L) : Missing f L d :=
  fun _ _ hp det => (h _ _ hp det).elim

theorem Model.start (m : Model D s v U f L) (hf : Changes f) (miss : Missing f L d)
    (hc : Chain U G o) (hs : Sound D v G) (hr : Same D s (wire v o)) (nd : U.Nodup)
    (lt : G.length < d) (size : 2 ≤ L.length) :
    ∃ g H r, Active D s U (g :: H) v r ∧ H.length + 1 ≤ G.length := by
  obtain ⟨H,r,ch,hs,hr,live,neq,le⟩ := hc.trim_live hs hr (m.varies hf)
  have used (i) (hi : i ∈ U) : i ∈ refs H r := by
    apply Classical.byContradiction
    intro hn
    have chain := ch.change (V := U.erase i)
      (fun j hj hu => nd.mem_erase_iff.mpr ⟨fun e => hn (e ▸ hj), hu⟩)
      (fun _ hm => ch.sep (List.erase_subset hm))
    have low := miss _ _ (m.perm.trans ((List.perm_cons_erase hi).map _))
      (m.inputs chain hs hr List.erase_subset)
    have := low.cost chain hs hr (nd.erase _)
      {m with perm := .rfl, read := fun _ h => m.read _ (List.erase_subset h)}
    omega
  have act : Active D s U H v r := ⟨ch,hs,hr,live,used,nd,neq⟩
  cases H with
  | nil =>
    have := act.length
    rw [m.perm.length_eq,List.length_map] at size
    rw [List.length_nil] at this
    omega
  | cons g H => exact ⟨_,_,_,act,le⟩

def Join (f a b : α → Bool) (R : List (α → Bool)) (d : Nat) : Prop :=
  ∀ q, Binary q → Determines f (pair q a b :: R) → Lower f (pair q a b :: R) d

theorem Rows.join (h : Rows f a b R) : Join f a b R d :=
  fun q _ det => (h q det).elim

theorem Model.contract (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (left : g.a ∉ refs G o) (right : g.b ∉ refs G o)
    (work : ∀ a b R, L.Perm (a :: b :: R) → Join f a b R d) : d ≤ G.length := by
  let T := (U.erase g.a).erase g.b
  have nd := h.nd
  have hb := List.perm_cons_erase
    ((List.mem_erase_of_ne (Ne.symm (h.different g List.mem_cons_self))).mpr h.chain.2.1)
  have perm : U.Perm (g.a :: g.b :: T) := (List.perm_cons_erase h.chain.1).trans (hb.cons _)
  have sub : T ⊆ U := fun _ e => List.erase_subset (List.erase_subset e)
  have tail := residual h sub (by
    intro i hi hu
    exact (nd.erase _).mem_erase_iff.mpr ⟨fun e => right (e ▸ hu),
      nd.mem_erase_iff.mpr ⟨fun e => left (e ▸ hu),hi⟩⟩)
  obtain ⟨q,hq,p,hv⟩ := m.gate h
  let n := m.next (g := g) sub h.chain.2.2.1 ⟨p,hv⟩
  have det := n.inputs tail h.sound.tail h.result (fun _ e => e)
  have low := work _ _ _ (m.perm.trans (perm.map _)) q hq (by
    intro x y he
    exact det x y (fun _ hm => he _ (n.perm.mem_iff.mpr hm)))
  exact low.cost tail h.sound.tail h.result (List.nodup_cons.mpr
    ⟨fun e => h.chain.2.2.1 (sub e),(nd.erase _).erase _⟩) n

theorem unique_refs (h : Active D s U G v o) (len : U.length = G.length + 1) :
    (refs G o).Nodup := by
  have pm : (U ++ ids G).Perm (refs G o) := by
    refine perm_of_nodup_subset145 _ _ (h.chain.names h.nd) ?_ ?_
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact h.used i hi
      obtain ⟨g, hg, rfl⟩ := mem_ids.mp hi
      exact h.live _ hg
    rw [length_refs, List.length_append, ids, List.length_map, len]
    omega
  exact pm.nodup_iff.mp (h.chain.names h.nd)

theorem by_tree (hf : Changes f) (len : 2 ≤ L.length) (miss : Missing f L L.length)
    (work : ∀ a b R, L.Perm (a :: b :: R) → Join f a b R (L.length - 1)) :
    Lower f L L.length := by
  refine ⟨hf, ?_⟩
  intro D s v U G o hc hs hr nd m
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨g,H,r,h,le⟩ := m.start hf miss hc hs hr nd lt len
  have size := m.perm.length_eq
  rw [List.length_map] at size
  have hL := h.length
  rw [List.length_cons] at hL
  have uniq := unique_refs h (by rw [List.length_cons]; omega)
  rw [refs, List.nodup_cons, List.nodup_cons] at uniq
  have := m.contract h (fun e => uniq.1 (List.mem_cons_of_mem _ e)) uniq.2.1 work
  omega

def Hard (β : Type) (f a : α → Bool) (R : List (α → Bool)) (d : Nat) : Prop :=
  ∃ t : β → α, (∃ c, ∀ x, a (t x) = c) ∧ Lower (f ∘ t) (pull t R) d

theorem Hard.private_at (hard : ∀ a R, L.Perm (a :: R) → Hard β f a R d)
    (m : Model D s v U f L) (h : Active D s U (g :: G) v o) (lt : G.length < d + 1)
    (hi : i ∈ U) (read : i = g.a ∨ i = g.b) : i ∉ refs G o := by
  obtain ⟨t,fix,low⟩ := hard _ _ (m.perm.trans ((List.perm_cons_erase hi).map _))
  have le := low.charge m h.chain h.live h.sound h.result h.nd hi .rfl fix
  intro mem
  have := List.count_pos_iff.mpr mem
  rw [List.length_cons,refs,List.count_cons,List.count_cons] at le
  rcases read with rfl | rfl <;> simp at le <;> omega

theorem by_cofactor (hf : Changes f) (len : 2 ≤ L.length) (miss : Missing f L (d+2))
    (hard : ∀ a R, L.Perm (a :: R) → Hard β f a R d)
    (work : ∀ a b R, L.Perm (a :: b :: R) → Join f a b R (d+1)) :
    Lower f L (d+2) := by
  refine ⟨hf,?_⟩
  intro D s v U G o hc hs hr nd m
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨g,H,r,h,le⟩ := m.start hf miss hc hs hr nd lt len
  have only {i} := Hard.private_at (i := i) hard m h (by omega)
  have := m.contract h (only h.chain.1 (.inl rfl)) (only h.chain.2.1 (.inr rfl)) work
  omega

/-- If every pair gives at least three rows, a formula reading
    each variable once is impossible. -/
theorem by_rows (hl : 2 ≤ L.length)
    (rows : ∀ a b R, L.Perm (a :: b :: R) → Rows f a b R) :
    Lower f L L.length := by
  have he := essential_of_pairs hl fun a b R hp => (rows a b R hp).essential
  exact by_tree (he.changes (by omega)) hl he.missing
    (fun _ _ _ hp => (rows _ _ _ hp).join)

/-- The gate consuming a private input cannot be an AND if the
    private input remains essential at either value of its partner. -/
private theorem force_sum (m : Model D s v U f L) (h : Active D s U (g :: G) v o)
    (hi : i ∈ U) (hj : j ∈ U) (one : i ∉ refs G o)
    (gate : Op D g.conj (wire v i) (wire v j) (wire v g.dst))
    (ex : Exposed f (m.label j) (((U.erase i).erase j).map m.label)) :
    ∃ p, ∀ x, v (m.row x) g.dst = xor p (xor (m.label i x) (m.label j x)) := by
  obtain ⟨a, ha⟩ := m.read i hi
  obtain ⟨b, hb⟩ := m.read j hj
  unfold Op at gate
  split at gate
  · obtain ⟨c, d, he⟩ := gate
    obtain ⟨x, y, hx, hy, eq, nf⟩ := ex (xor b d)
    have hc := residual (T := U.erase i) h List.erase_subset
      (fun l hl hu => h.nd.mem_erase_iff.mpr ⟨fun e => one (e ▸ hu), hl⟩)
    have hv := h.result.agree (m.valid x) (m.valid y) (hc.agree h.sound.tail
      (m.valid x) (m.valid y) (by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · apply he.agree (m.valid x) (m.valid y)
          simp [wire, hb, hx, hy]
        by_cases e : l = j
        · subst l; rw [hb, hb, hx, hy]
        obtain ⟨p, hp⟩ := m.read _ (List.erase_subset hl)
        rw [hp, hp, eq _ (List.mem_map_of_mem ((List.mem_erase_of_ne e).mpr hl))]))
    obtain ⟨p, hp⟩ := m.out
    rw [hp, hp] at hv
    exact (nf (by simpa using congrArg (xor p) hv)).elim
  obtain ⟨p, hp⟩ := gate.phase
  refine ⟨xor p (xor a b), fun x => ?_⟩
  have hh := hp _ (m.valid x)
  simp only [wire, ha, hb] at hh
  simp only [hh, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

/-- After changing the private variable to the first XOR, the
    remaining program must still pay for the transformed problem. -/
theorem by_change (hl : 2 ≤ L.length)
    (ex : ∀ a b R, L.Perm (a :: b :: R) → Exposed f b R)
    (step : ∀ a b R, L.Perm (a :: b :: R) → Lower f (pair xor a b :: b :: R) L.length) :
    Lower f L (L.length + 1) := by
  have he := essential_of_pairs hl fun a b R hp => (ex a b R hp).essential
  have ch := he.changes (by omega)
  refine ⟨ch, ?_⟩
  intro D s v U G o hc hs hr nd m
  obtain ⟨H, r, h, le⟩ := m.active ch he hc hs hr nd
  have len := m.perm.length_eq
  rw [List.length_map] at len
  apply Nat.le_of_not_gt
  intro lt
  cases H with
  | nil => have := h.length; simp at this; omega
  | cons g H =>
    rw [List.length_cons] at le
    have once : g.a ∉ refs H r ∨ g.b ∉ refs H r := by
      apply Classical.byContradiction
      simp only [not_or, Classical.not_not]
      rintro ⟨ha,hb⟩
      have hh := room h nd (fun _ hm => hm) (by
        intro i hi
        rcases List.mem_cons.mp (h.used _ hi) with rfl | hi
        · exact ha
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hb
        exact hi)
      omega
    have ne := h.different g List.mem_cons_self
    obtain ⟨i, j, hi, hj, neq, one, op⟩ : ∃ i j, i ∈ U ∧ j ∈ U ∧ i ≠ j ∧
        i ∉ refs H r ∧ Op D g.conj (wire v i) (wire v j) (wire v g.dst) := by
      rcases once with ha | hb
      · exact ⟨_, _, h.chain.1, h.chain.2.1, ne, ha, h.sound.head⟩
      exact ⟨_, _, h.chain.2.1, h.chain.1, ne.symm, hb, Op.swap h.sound.head⟩
    have hp := List.perm_cons_erase ((List.mem_erase_of_ne neq.symm).mpr hj)
    have hu := m.perm.trans (((List.perm_cons_erase hi).trans (hp.cons i)).map m.label)
    have hv := force_sum m h hi hj one op (ex _ _ _ hu)
    let m' := m.next (g := g) (a := pair xor (m.label i) (m.label j))
      (T := U.erase i) List.erase_subset h.chain.2.2.1 hv
    have tail := residual (T := U.erase i) h List.erase_subset
      (fun l hl hu => h.nd.mem_erase_iff.mpr ⟨fun e => one (e ▸ hu), hl⟩)
    have fresh : g.dst ∉ U.erase i := fun e => h.chain.2.2.1 (List.erase_subset e)
    have := (step _ _ _ hu).cost tail h.sound.tail h.result
      (List.nodup_cons.mpr ⟨fresh,nd.erase _⟩)
      { m' with perm := ((hp.map m.label).symm.cons _).trans m'.perm }
    omega

#print axioms by_rows
#print axioms by_change

/-- If the two operands are identified, the first XOR is constant.
    On a hard diagonal this rules out a circuit with just n gates. -/
structure Diagonal (f a b : α → Bool) (R : List (α → Bool)) (d : Nat) : Prop where
  left : Exposed f b R
  right : Exposed f a R
  hard : ∃ t : (Bool × Bool × Bool) → α, a ∘ t = b ∘ t ∧ Lower (f ∘ t) (pull t (b :: R)) d


theorem Lower.perm (l : Lower f L d) (hp : L.Perm R) : Lower f R d :=
  ⟨l.changes, fun hc hs hr nd m => l.cost hc hs hr nd { m with perm := hp.trans m.perm }⟩

theorem Diagonal.swap (h : Diagonal f a b R d) : Diagonal f b a R d := by
  obtain ⟨t, eq, low⟩ := h.hard
  refine ⟨h.right, h.left, t, eq.symm, ?_⟩
  simpa only [pull, List.map_cons, eq] using low

theorem Diagonal.perm (h : Diagonal f a b R d) (hp : R.Perm L) : Diagonal f a b L d := by
  have move {c : α → Bool} (k : Exposed f c R) : Exposed f c L := by
    intro w
    obtain ⟨x, y, hx, hy, eq, ne⟩ := k w
    exact ⟨x, y, hx, hy, fun _ hm => eq _ (hp.mem_iff.mpr hm), ne⟩
  obtain ⟨t, eq, low⟩ := h.hard
  exact ⟨move h.left, move h.right, t, eq, low.perm ((hp.cons _).map _)⟩

theorem Diagonal.sample {β : Type} (t : β → α)
    (h : Diagonal (f ∘ t) (a ∘ t) (b ∘ t) (pull t R) d) : Diagonal f a b R d := by
  have move {c : α → Bool} (k : Exposed (f ∘ t) (c ∘ t) (pull t R)) : Exposed f c R := by
    intro w
    obtain ⟨x, y, hx, hy, eq, ne⟩ := k w
    exact ⟨t x, t y, hx, hy, fun u hu => eq (u ∘ t) (List.mem_map_of_mem hu), ne⟩
  obtain ⟨u, eq, low⟩ := h.hard
  refine ⟨move h.left, move h.right, t ∘ u, eq, ?_⟩
  simpa only [pull, List.map_cons, List.map_map, Function.comp_def] using low

theorem by_diagonal (hl : L.length = d + 1) (hd : 1 ≤ d)
    (h : ∀ a b R, L.Perm (a :: b :: R) → Diagonal f a b R d) : Lower f L (L.length + 1) := by
  apply by_change (by omega) (fun _ _ _ hp => (h _ _ _ hp).left)
  intro a b R hp
  obtain ⟨left, _, t, eq, low⟩ := h a b R hp
  rw [hl]
  apply Lower.fix left.essential .rfl t _ low
  exact ⟨false, fun x => by simp [pair, show a (t x) = b (t x) from congrFun eq x]⟩

end KnuthNet.Restriction
