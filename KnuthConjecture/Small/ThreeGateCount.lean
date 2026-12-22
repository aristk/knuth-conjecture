import KnuthConjecture.Small.ThreeFaces

set_option autoImplicit false

/-! # Counting XORs in a three-gate circuit

Each of the first two gates can either combine two raw wires or pass a
previous result through one more binary operation. An AND on raw wires
is unary or can be blocked while keeping any chosen input free. Together
with the face conditions this forces at least two XORs. -/

namespace ThreeFaces

def cost (fn : GateFn) : Nat := match fn with
  | .xorLike _ => 1
  | .andLike _ _ _ => 0

theorem cost_cons (g : GateDef) (gs : Circuit) :
    Xcount (g :: gs) = Xcount gs + cost g.fn := by
  unfold Xcount
  rw [List.filter_cons]
  cases g.fn <;> simp [cost]

variable {f g p q u v : Signal} {m n k : Nat}

theorem One.const (b) : One (fun _ => b) := ⟨0,by decide,fun _ => b,fun _ => rfl⟩

theorem raw (w : Wire) (h : RawWire w) (prior : Point → List Bool) :
    One (fun x => getWire (clip x) (prior x) w) := by
  cases w with
  | inp i =>
    by_cases hi : i < 3
    · exact ⟨i,hi,id,fun x => by simp [getWire,clip,hi]⟩
    simpa [getWire,clip,hi] using One.const false
  | const b => exact One.const b
  | gate i => contradiction

theorem onto {A : Bool → Bool} (h : A true ≠ A false) (b : Bool) : ∃ t, A t = b := by
  by_cases e : b = A false
  · exact ⟨false,e.symm⟩
  exact ⟨true,(Bool.eq_not_of_ne h).trans (Bool.eq_not_of_ne e).symm⟩

/-- Only the behavior of an AND when one argument blocks it is needed. -/
structure Join (m : Nat) (p q g : Signal) : Prop where
  op : ∃ T : Binary, ∀ x, g x = T (p x) (q x)
  stop : m = 0 →
    (∃ a b, ∀ x, p x = a → g x = b) ∧ (∃ a b, ∀ x, q x = a → g x = b)

theorem join (fn : GateFn) (p q : Signal) :
    Join (cost fn) p q (fun x => evalGate fn (p x) (q x)) := by
  refine ⟨⟨evalGate fn,fun _ => rfl⟩,?_⟩
  cases fn with
  | xorLike _ => simp [cost]
  | andLike a b c =>
    exact fun _ => ⟨⟨a,c,by intros; simp [evalGate, *]⟩,⟨b,c,by intros; simp [evalGate, *]⟩⟩

theorem Join.swap (h : Join m p q g) : Join m q p g := by
  obtain ⟨T,eq⟩ := h.op
  exact ⟨⟨fun a b => T b a,eq⟩,fun e => (h.stop e).symm⟩

/-- Description of a gate whose two operands are raw. -/
structure First (m : Nat) (u : Signal) : Prop where
  pair : Two u
  cheap : m = 0 → One u ∨ Blocked u

theorem first (a : One p) (b : One q) (h : Join m p q u) : First m u := by
  obtain ⟨T,eq⟩ := h.op
  refine ⟨a.pair b T eq,?_⟩
  intro e
  obtain ⟨i,hi,A,ha⟩ := a
  obtain ⟨j,hj,B,hb⟩ := b
  by_cases ij : i = j
  · subst j
    exact .inl ⟨i,hi,fun t => T (A t) (B t),by simp [eq,ha,hb]⟩
  by_cases ca : A true = A false
  · have c (x) : p x = A false := by rw [ha]; cases x i <;> simp [ca]
    exact .inl ⟨j,hj,fun t => T (A false) (B t),by simp [eq,c,hb]⟩
  by_cases cb : B true = B false
  · have c (x) : q x = B false := by rw [hb]; cases x j <;> simp [cb]
    exact .inl ⟨i,hi,fun t => T (A t) (B false),by simp [eq,c,ha]⟩
  obtain ⟨⟨r,d,hr⟩,⟨s,e,hs⟩⟩ := h.stop e
  right
  intro l _
  by_cases il : i = l
  · subst l
    obtain ⟨w,hw⟩ := onto cb s
    exact ⟨j,hj,Ne.symm ij,w,e,fun x hx => hs x (by rw [hb,hx,hw])⟩
  obtain ⟨w,hw⟩ := onto ca r
  exact ⟨i,hi,il,w,d,fun x hx => hr x (by rw [ha,hx,hw])⟩

def Next (n : Nat) (u v : Signal) : Prop :=
  First n v ∨ ∃ a, One a ∧ ∃ T : Binary, ∀ x, v x = T (u x) (a x)

theorem next_gate (a : One p ∨ p = u) (b : One q ∨ q = u) (h : Join n p q v) :
    Next n u v := by
  obtain ⟨T,eq⟩ := h.op
  rcases a with a | rfl
  · rcases b with b | rfl
    · exact .inl (first a b h)
    exact .inr ⟨p,a,fun s t => T t s,eq⟩
  rcases b with b | rfl
  · exact .inr ⟨q,b,T,eq⟩
  exact .inr ⟨_,One.const false,fun s _ => T s s,eq⟩

theorem Next.short (a : First m u) (b : Next n u v) : Short v := by
  rcases b with b|⟨t,ht,T,eq⟩
  · exact b.pair.short
  exact ⟨_,_,a.pair,ht,T,eq⟩

namespace Separated

variable (h : Separated f)
include h

theorem parallel (a : First m u) (b : Two v) (c : Join k u v f) : 0 < m := by
  obtain ⟨T,eq⟩ := c.op
  by_cases e : m = 0
  · rcases a.cheap e with low|block
    · exact (h.not_short ⟨_,_,b,low,fun s t => T t s,eq⟩).elim
    exact (h.not_blocked block b T eq).elim
  omega

/-- If the output combines both earlier gates, they must operate
in parallel. In that case both are XORs. -/
theorem both (a : First m u) (b : Next n u v) (c : Join k u v f) : 2 ≤ m+n+k := by
  rcases b with b|⟨t,ht,T,eq⟩
  · have := h.parallel a b.pair c
    have := h.parallel b a.pair c.swap
    omega
  obtain ⟨P,hp⟩ := c.op
  exact (h.not_short ⟨_,_,a.pair,ht,fun s r => P s (T s r),by simp [hp,eq]⟩).elim

/-- An AND at the output cannot have a raw operand. If that operand
is constant, only a unary postcomposition of a short circuit remains. -/
theorem final_read (a : One p) (b : Short q) (c : Join k p q f) : 0 < k := by
  by_cases e : k = 0
  · obtain ⟨i,hi,U,hu⟩ := a
    by_cases same : U true = U false
    · have const (x) : p x = U false := by rw [hu]; cases x i <;> simp [same]
      obtain ⟨T,eq⟩ := c.op
      exact (h.not_short (b.post (T (U false)) (by simp [eq,const]))).elim
    obtain ⟨s,d,stop⟩ := (c.stop e).1
    obtain ⟨t,ht⟩ := onto same s
    exact (h.toSensitive.plane hi t d (fun x hx => stop x (by rw [hu,hx,ht]))).elim
  omega

def Source (u v p : Signal) := One p ∨ p = u ∨ p = v

theorem with_input (a : First m u) (b : Next n u v) (c : Join k p q f)
    (raw : One p) (other : Source u v q) : 2 ≤ m+n+k := by
  obtain ⟨P,hp⟩ := c.op
  rcases other with other|rfl|rfl
  · exact (h.toSensitive.not_two (raw.pair other P hp)).elim
  · exact (h.not_short ⟨_,_,a.pair,raw,fun s t => P t s,hp⟩).elim
  have pos := h.final_read raw (b.short a) c
  rcases b with b|⟨t,ht,T,eq⟩
  · exact (h.not_short ⟨_,_,b.pair,raw,fun s r => P r s,hp⟩).elim
  by_cases e : m = 0
  · rcases a.cheap e with one|block
    · exact (h.not_short ⟨_,_,one.pair ht T eq,raw,fun s r => P r s,hp⟩).elim
    exact (h.not_hidden block ht raw (fun s r l => P l (T s r)) (by simp [hp,eq])).elim
  omega

theorem count (a : First m u) (b : Next n u v) (c : Join k p q f)
    (left : Source u v p) (right : Source u v q) : 2 ≤ m+n+k := by
  have dup (t) (hs : Short t) (join : Join k t t f) : False := by
    obtain ⟨T,eq⟩ := join.op
    exact h.not_short (hs.post (fun z => T z z) eq)
  rcases left with raw|rfl|rfl
  · exact h.with_input a b c raw right
  · rcases right with raw|rfl|rfl
    · exact h.with_input a b c.swap raw (.inr (.inl rfl))
    · exact (dup _ a.pair.short c).elim
    exact h.both a b c
  rcases right with raw|rfl|rfl
  · exact h.with_input a b c.swap raw (.inr (.inr rfl))
  · exact h.both a b c.swap
  exact (dup _ (b.short a) c).elim

end Separated

private def read (ts : Point → List Bool) (w : Wire) : Signal :=
  fun x => getWire (clip x) (ts x) w

private def run (ts : Point → List Bool) (A : GateDef) : Signal :=
  fun x => evalGate A.fn (read ts A.lhs x) (read ts A.rhs x)

private theorem start (A : GateDef) (al : RawWire A.lhs) (ar : RawWire A.rhs) :
    First (cost A.fn) (run (fun _ => []) A) :=
  first (raw _ al (fun _ => [])) (raw _ ar (fun _ => [])) (join A.fn _ _)

private theorem second (u : Signal) (B : GateDef)
    (bl : RawWire B.lhs ∨ B.lhs = .gate 0) (br : RawWire B.rhs ∨ B.rhs = .gate 0) :
    Next (cost B.fn) u (run (fun x => [u x]) B) := by
  let src := read (fun x => [u x])
  have input (w : Wire) (hw : RawWire w ∨ w = .gate 0) : One (src w) ∨ src w = u := by
    rcases hw with r|rfl
    · exact .inl (raw _ r _)
    exact .inr rfl
  exact next_gate (input _ bl) (input _ br) (join B.fn _ _)

theorem xor_bound {d : Circuit} (wf : WFFrom 0 d) (len : d.length = 3)
    (h : Separated (circuitOutput d ∘ clip)) : 2 ≤ Xcount d := by
  obtain ⟨A,B,C,rfl,al,ar,bl,br,cl,cr⟩ := three_gate_wf_source_shape d wf len
  let u := run (fun _ => []) A
  let v := run (fun x => [u x]) B
  have a := start A al ar
  have b := second u B bl br
  let x2 := read (fun x => [u x,v x])
  have last (w : Wire) (hw : RawWire w ∨ w = .gate 0 ∨ w = .gate 1) :
      Separated.Source u v (x2 w) := by
    rcases hw with r|rfl|rfl
    · exact .inl (raw _ r _)
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  have c : Join (cost C.fn) (x2 C.lhs) (x2 C.rhs)
      (circuitOutput [A,B,C] ∘ clip) := join C.fn _ _
  have bound := h.count a b c (last _ cl) (last _ cr)
  rw [cost_cons,cost_cons,cost_cons]
  omega

/-- Fewer than three gates can only merge two inputs before using the third. -/
theorem short {d : Circuit} (wf : WFFrom 0 d) (len : d.length < 3) :
    Short (circuitOutput d ∘ clip) := by
  match d with
  | [] => exact (One.const false).two.short
  | [A] =>
    exact (start A (rawWire_of_wireRefOk_zero wf.1) (rawWire_of_wireRefOk_zero wf.2.1)).pair.short
  | [A,B] =>
    have a := start A (rawWire_of_wireRefOk_zero wf.1) (rawWire_of_wireRefOk_zero wf.2.1)
    exact (second _ B (raw_or_gate0_of_wireRefOk_one wf.2.2.1)
      (raw_or_gate0_of_wireRefOk_one wf.2.2.2.1)).short a
  | _ :: _ :: _ :: _ => simp at len; omega

end ThreeFaces
