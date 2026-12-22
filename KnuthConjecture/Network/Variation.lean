import KnuthConjecture.Network.SignTable

set_option autoImplicit false

/-! # Complementary rows in the gate search

We search for an AND operand that differs between rows 0 and 31.
An unmarked column is unrestricted. A marked column represents a
primary. After one use it cannot be an AND operand. In the cube case
all primary uses are linear, each primary occurs at most twice, and
we order the variables by first occurrence.
-/

namespace KnuthNet.TableSearch.Variation

open KnuthMatrix

def pack (p x : Nat) := 4 * x + p
def col (x : Nat) := x / 4
def mark (x : Nat) := x % 4
def again (x : Nat) := if Nat.beq (mark x) 0 then x else pack 2 (col x)
def changed (x : Nat) := !Nat.beq (x % 2) ((x / 2147483648) % 2)

def products (x y : Nat) (k : Nat → Bool) : Bool :=
  let z := Nat.land x y
  k z || k (Nat.xor x z) || k (Nat.xor y z) || k (Nat.lor x y)

def fresh (x y : Nat) (F : List Nat) : Bool :=
  match F with
  | [] => !Nat.beq (mark x) 1 && !Nat.beq (mark y) 1
  | i :: R =>
    if Nat.beq (mark x) 1 then
      if Nat.beq (mark y) 1 then
        match R with
        | [] => false
        | j :: _ => (Nat.beq (col x) i && Nat.beq (col y) j) ||
                     (Nat.beq (col x) j && Nat.beq (col y) i)
      else Nat.beq (col x) i
    else !Nat.beq (mark y) 1 || Nat.beq (col y) i

def after (x y : Nat) (F : List Nat) :=
  F.drop ((Nat.beq (mark x) 1).toNat + (Nat.beq (mark y) 1).toNat)

def two (x y : Nat) := !Nat.beq (mark x) 0 && !Nat.beq (mark y) 0

def check (t : Nat) (k : Bool → List Nat → Bool) (x y : Nat) (same : Bool)
    (u v : Bool) (R : List Nat) : Bool :=
  let L := if v then again y :: R else R
  let L := if u then again x :: L else L
  let s := separation (L.map col)
  let tryOne (b : Bool) (z : Nat) :=
    Nat.beq (Nat.land (Nat.lor (diff z) s) t) t && k b (pack 0 z :: L)
  tryOne false (Nat.xor (col x) (col y)) ||
  (same && (!u || Nat.beq (mark x) 0) && (!v || Nat.beq (mark y) 0) &&
    products (col x) (col y) (tryOne (changed (col x) || changed (col y))))

def advance (cube : Bool) (t b : Nat) (front : Bool) (F : List Nat)
    (k : Bool → List Nat → Bool → List Nat → Bool) (x y : Nat) (R : List Nat) : Bool :=
  (!cube || ((front || !two x y) && fresh x y F)) &&
  (let nxt := k (two x y) (after x y F)
   let allow := if cube then Nat.beq (mark x + mark y) 0 else Nat.ble (mark x + mark y) 1
   let test := check t nxt x y allow
   ((!cube || !two x y) && test false false R) ||
   match b with
   | 0 => false
   | d+1 =>
     let a := !cube || !Nat.beq (mark x) 2
     let c := !cube || !Nat.beq (mark y) 2
     (a && test true false R) || (c && test false true R) ||
       (!Nat.beq d 0 && a && c && test true true R))

def scan (cube : Bool) (t : Nat) : Nat → Bool → List Nat → Bool → List Nat → Bool
  | 0, _, _, b, _ => b
  | m+1, front, F, b, L =>
    if L.length < 2 then b else
    pairs (advance cube t (m+2-L.length) front F
      (fun p R c => scan cube t m p R (b || c))) [] L

variable {D : Domain} {s u w : Sig} {b : Bool} {x y t i j m o : Nat} {e : Samples D s t}
  {U R L F : List Nat} {G : Program} {v : Values} {f M : Nat → Nat} {g : Box}

private theorem products_ok (e : Samples D s t) {k : Nat → Bool} (a b : Bool)
    (h : ∀ z, Shows e u z → k z = true)
    (he : ∀ i, i < 2048 → u (e.row i) =
      (xor a (x.testBit i) && xor b (y.testBit i))) : products x y k = true := by
  simp only [products, Bool.or_eq_true]
  cases a <;> cases b
  · exact .inl (.inl (.inl (h _ ⟨false, fun i hi => by
      simp [he _ hi, Nat.testBit_and]⟩)))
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


theorem stay {q : Sig} (hu : Shows e q x) :
    changed x = false → q (e.row 0) = q (e.row 31) := by
  obtain ⟨a,ha⟩ := hu
  rw [ha _ (by decide),ha _ (by decide),Nat.testBit_zero,Nat.testBit_eq_decide_div_mod_eq]
  simp only [changed,Bool.not_eq_false',Nat.beq_eq]
  intro eq
  rw [eq]

theorem col_pack (x : Nat) (h : i < 4) : col (pack i x) = x := by unfold col pack; omega

theorem mark_pack (x : Nat) (h : i < 4) : mark (pack i x) = i := by unfold mark pack; omega

def painted (M f : Nat → Nat) (i : Nat) := pack (M i) (f i)

def next (M : Nat → Nat) (i j k : Nat) : Nat :=
  if (k == i || k == j) && !Nat.beq (M k) 0 then 2 else M k

def Failed (e : Samples D s t) (v : Values) (G : Program) :=
  ∃ g ∈ G, g.conj = true ∧
    (v (e.row 0) g.a ≠ v (e.row 31) g.a ∨ v (e.row 0) g.b ≠ v (e.row 31) g.b)

def permitted (cube : Bool) (x y : Nat) :=
  if cube then Nat.beq (mark x + mark y) 0 else Nat.ble (mark x + mark y) 1

structure Ready (cube front : Bool) (F : List Nat) (M f : Nat → Nat) (g : Box)
    (G : Program) (o : Nat) : Prop where
  allow : g.conj = true → (if cube then M g.a + M g.b = 0 else M g.a + M g.b ≤ 1)
  solo : g.conj = true → ∀ i, (i = g.a ∨ i = g.b) → i ∈ refs G o → M i = 0
  first : cube = true → front = true ∨ M g.a = 0 ∨ M g.b = 0
  order : cube = true → fresh (painted M f g.a) (painted M f g.b) F = true
  paired : cube = true → M g.a ≠ 0 → M g.b ≠ 0 → g.a ∈ refs G o ∨ g.b ∈ refs G o
  bound : cube = true → ∀ i, (i = g.a ∨ i = g.b) → i ∈ refs G o → M i ≠ 2

def Schedule (cube : Bool) : Bool → List Nat → (Nat → Nat) → (Nat → Nat) → Program → Nat → Prop
  | _,_,_,_,[],_ => True
  | front,F,M,f,g::G,o =>
    Ready cube front F M f g G o ∧ M g.dst = 0 ∧
    ∀ d : Nat → Nat, (∀ i, M i ≠ 0 → d i = f i) →
      Schedule cube (two (painted M f g.a) (painted M f g.b))
        (after (painted M f g.a) (painted M f g.b) F) (next M g.a g.b) d G o

theorem fresh_comm (x y : Nat) (F : List Nat) : fresh x y F = fresh y x F := by
  cases F with
  | nil => simp [fresh,Bool.and_comm]
  | cons i R =>
    cases R <;> cases a : Nat.beq (mark x) 1 <;> cases b : Nat.beq (mark y) 1 <;>
      simp [fresh,a,b,Bool.and_comm,Bool.or_comm]

theorem next_bound (hm : ∀ i, M i < 4) (i j k : Nat) : next M i j k < 4 := by
  unfold next
  split <;> first | decide | exact hm k

theorem next_order (M : Nat → Nat) (i j : Nat) : next M i j = next M j i := by
  funext k
  rw [next,next,Bool.or_comm]

theorem next_pair (hm : ∀ i, M i < 4) (f : Nat → Nat) (i j : Nat) :
    painted (next M i j) f i = again (painted M f i) := by
  simp only [painted,again,mark_pack _ (hm i),col_pack _ (hm i),next,beq_self_eq_true,
    Bool.true_or,Bool.true_and]
  cases Nat.beq (M i) 0 <;> rfl

theorem Ready.rev {cube front : Bool} (hr : Ready cube front F M f g G o)
    (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a)) :
    (cube = true → (front = true ∨ M i = 0 ∨ M j = 0) ∧
      fresh (painted M f i) (painted M f j) F = true ∧
      (M i ≠ 0 → M j ≠ 0 → i ∈ refs G o ∨ j ∈ refs G o)) ∧
    (g.conj = true → if cube then M i + M j = 0 else M i + M j ≤ 1) ∧
    (i = g.a ∨ i = g.b) ∧ (j = g.a ∨ j = g.b) := by
  rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨fun h => ⟨hr.first h,hr.order h,hr.paired h⟩,hr.allow,.inl rfl,.inr rfl⟩
  refine ⟨fun h => ⟨(hr.first h).imp id Or.symm,?_,fun a b => (hr.paired h b a).symm⟩,
    ?_,.inr rfl,.inl rfl⟩
  · rw [fresh_comm]; exact hr.order h
  · rw [Nat.add_comm]; exact hr.allow

theorem Schedule.suffix {cube front : Bool} (hs : Schedule cube front F M f (g::G) o)
    (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a)) {d : Nat → Nat}
    (hd : ∀ r, M r ≠ 0 → d r = f r) :
    Schedule cube (two (painted M f i) (painted M f j))
      (after (painted M f i) (painted M f j) F) (next M i j) d G o := by
  rw [Schedule] at hs
  rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hs.2.2 _ hd
  rw [two,Bool.and_comm,after,Nat.add_comm,next_order]
  exact hs.2.2 _ hd


variable {cube front : Bool}

private theorem check_ok {k : Bool → List Nat → Bool} {r q : Bool}
    (hu : Shows e (wire v i) (f i)) (hv : Shows e (wire v j) (f j))
    (hop : Op D g.conj (wire v i) (wire v j) (wire v g.dst))
    (hm : ∀ i, M i < 4)
    (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a))
    (allow : g.conj = true → if cube then M i + M j = 0 else M i + M j ≤ 1)
    (px : g.conj = true → r = true → M i = 0)
    (py : g.conj = true → q = true → M j = 0)
    (err : Failed e v (g :: G) ∨ b = true)
    (run : ∀ z, Shows e (wire v g.dst) z →
      let A := if q then again (painted M f j) :: L else L
      let B := if r then again (painted M f i) :: A else A
      Nat.beq (Nat.land (separation (z :: B.map col)) t) t = true ∧
        ∀ c : Bool, (Failed e v G ∨ (b || c) = true) → k c (pack 0 z :: B) = true) :
    check t k (painted M f i) (painted M f j)
      (permitted cube (painted M f i) (painted M f j)) r q L = true := by
  have inv (hc : g.conj = true → v (e.row 0) i = v (e.row 31) i ∧
      v (e.row 0) j = v (e.row 31) j) : Failed e v G ∨ b = true := by
    rcases err with ⟨w,hw,ha,he⟩ | he
    · rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨h1,h2⟩ := hc ha
        rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h1,h2] at he
      exact .inl ⟨_,hw,ha,he⟩
    exact .inr he
  rw [check,Bool.or_eq_true]
  cases hc : g.conj
  · left
    have hu' := hu
    have hv' := hv
    obtain ⟨a,ha⟩ := hu'
    obtain ⟨d,hd⟩ := hv'
    rw [hc] at hop
    have hz : Shows e (wire v g.dst) (Nat.xor (f i) (f j)) := by
      apply Shows.same _ (show Same D _ (fun p => xor (wire v i p) (wire v j p)) from hop)
      refine ⟨xor a d,fun t ht => ?_⟩
      change xor _ _ = xor _ ((f i ^^^ f j).testBit t)
      rw [ha _ ht,hd _ ht,xor_exchange,Nat.testBit_xor]
    have hg := run _ hz
    rw [show col (painted M f i) = f i from col_pack _ (hm i),
      show col (painted M f j) = f j from col_pack _ (hm j)]
    exact Bool.and_eq_true_iff.mpr ⟨hg.1,hg.2 false (by simpa using inv (by simp [hc]))⟩
  right
  have hi : mark (painted M f i) = M i := mark_pack _ (hm i)
  have hj : mark (painted M f j) = M j := mark_pack _ (hm j)
  have ok : permitted cube (painted M f i) (painted M f j) = true := by
    simpa [permitted,hi,hj,Nat.ble_eq,Nat.beq_eq] using allow hc
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨ok,?_⟩,?_⟩,?_⟩
  · cases hr : r <;> simp [hi,px hc,hr]
  · cases hq : q <;> simp [hj,py hc,hq]
  rw [show col (painted M f i) = f i from col_pack _ (hm i),
    show col (painted M f j) = f j from col_pack _ (hm j)]
  have he : Failed e v G ∨ (b || (changed (f i) || changed (f j))) = true := by
    by_cases h : changed (f i) = true ∨ changed (f j) = true
    · simp [Bool.or_eq_true,h]
    have h := not_or.mp h
    simpa [Bool.eq_false_iff.mpr h.1,Bool.eq_false_iff.mpr h.2] using
      inv (fun _ => ⟨stay hu (Bool.eq_false_iff.mpr h.1),stay hv (Bool.eq_false_iff.mpr h.2)⟩)
  rw [hc] at hop
  obtain ⟨a,ha⟩ := hu
  obtain ⟨c,hc'⟩ := hv
  obtain ⟨d,m,hs⟩ := (show ∃ d m, Same D (wire v g.dst)
    (fun p => xor d (wire v i p) && xor m (wire v j p)) from hop)
  apply products_ok e (xor d a) (xor m c)
    (u := fun p => xor d (wire v i p) && xor m (wire v j p))
  · intro z hz
    have hg := run z (hz.same hs)
    exact Bool.and_eq_true_iff.mpr ⟨hg.1,hg.2 _ he⟩
  intro t ht
  rw [ha _ ht,hc' _ ht,Bool.xor_assoc,Bool.xor_assoc]

def keep (x y : Nat) (r q : Bool) (R : List Nat) : List Nat :=
  let B := if q then y :: R else R
  if r then x :: B else B

theorem advance_ok {k : Bool → List Nat → Bool → List Nat → Bool}
    (h : Active D s U (g :: G) v o) (he : Displays e v U f) (hm : G.length ≤ m)
    (hx : ∀ i, M i < 4) (hs : Schedule cube front F M f (g :: G) o)
    (err : Failed e v (g :: G) ∨ b = true)
    (ik : ∀ {V d K N p A c}, Active D s V G v o → Displays e v V d →
      K.Perm (V.map (painted N d)) → (∀ i, N i < 4) → Schedule cube p A N d G o →
      (Failed e v G ∨ (b || c) = true) → k p A c K = true)
    (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a))
    (hu : U.Perm (i :: j :: R)) (hl : L.Perm (R.map (painted M f))) :
    advance cube t (m+2-U.length) front F k (painted M f i) (painted M f j) L = true := by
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

  let r := decide (i ∈ refs G o)
  let q := decide (j ∈ refs G o)
  let B := keep i j r q R
  let N := next M i j
  let x := painted M f i
  let y := painted M f j
  let C := keep (again x) (again y) r q L
  have bi (w) : w ∈ B ↔ w ∈ R ∨ (w = i ∧ i ∈ refs G o) ∨ w = j ∧ j ∈ refs G o := by
    by_cases hr : i ∈ refs G o <;> by_cases hq : j ∈ refs G o <;>
      simp [B,keep,r,q,hr,hq,or_comm,or_assoc]
  have hb (w) (hw : w ∈ B) : w ∈ U := by
    rcases (bi w).mp hw with h | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact sub _ h
    · exact hi
    exact hj
  have nd : B.Nodup := by
    have ni := fun (e : i ∈ R) => hin (List.mem_cons_of_mem _ e)
    unfold B keep
    cases r <;> cases q
    · exact hnr
    · exact hnd'
    · exact List.nodup_cons.mpr ⟨ni,hnr⟩
    exact hnd
  have hr (w) (hw : w ∈ U) : w ∈ B ↔ w ∈ refs G o := (bi w).trans (mem w hw).symm
  have nh : ∀ i, N i < 4 := next_bound hx i j
  have cp : C.Perm (B.map (painted N f)) := by
    have eq : R.map (painted N f) = R.map (painted M f) := by
      apply List.map_congr_left
      intro w hw
      have ni : w ≠ i := fun e => hin (List.mem_cons_of_mem _ (e ▸ hw))
      have nj : w ≠ j := fun e => hjn (e ▸ hw)
      simp [painted,N,next,ni,nj]
    have pi : painted N f i = again x := next_pair hx _ _ _
    have pj : painted N f j = again y := by unfold N; rw [next_order]; exact next_pair hx _ _ _
    unfold C B keep
    cases r <;> cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.map_cons,eq,pi,pj]
    · exact hl
    · exact hl.cons _
    · exact hl.cons _
    exact (hl.cons _).cons _
  obtain ⟨rs,hdst,_⟩ := Schedule.eq_2 .. ▸ hs
  obtain ⟨guard,allow,hi',hj'⟩ := rs.rev hand
  have ndst : N g.dst = 0 := by simp [N,next,hdst]
  have run (z : Nat) (hz : Shows e (wire v g.dst) z) :
      B.length ≤ m ∧ Nat.beq (Nat.land (separation (z :: C.map col)) t) t = true ∧
        ∀ c : Bool, (Failed e v G ∨ (b || c) = true) →
          k (two x y) (after x y F) c (pack 0 z :: C) = true := by
    obtain ⟨d,ht,hd,heq,hd'⟩ := h.tail he hz hb hr nd
    let d' w := if w = g.dst then z else f w
    have eq (w) (hw : w ∈ g.dst :: B) : d' w = d w := by
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [d',(List.cons.inj heq).1]
      rw [hd' w hw]
      exact ite_eq_right (fun e : w = g.dst => h.chain.2.2.1 (e ▸ hb w hw))
    have ht' : Displays e v (g.dst :: B) d' := fun w hw => eq w hw ▸ hd w hw
    have hp : (pack 0 z :: C).Perm ((g.dst :: B).map (painted N d')) := by
      have eq' (w) (hw : w ∈ B) : painted N d' w = painted N f w := by
        rw [painted,eq w (List.mem_cons_of_mem _ hw),hd' _ hw]; rfl
      rw [List.map_cons,List.map_congr_left eq',
        show painted N d' g.dst = pack 0 z by simp [painted,ndst,d']]
      exact cp.cons _
    have cv : (z :: C.map col).Perm ((g.dst :: B).map d') := by
      have eq' (w) : (col ∘ painted N d') w = d' w := col_pack _ (nh w)
      have hh := hp.map col
      rwa [List.map_cons,col_pack z (show 0 < 4 by decide),List.map_map,funext eq'] at hh
    have := ht.length
    rw [List.length_cons] at this
    refine ⟨by omega,ht.cover ht' cv,fun c hh => ik ht ht' hp nh ?_ hh⟩
    exact hs.suffix hand (fun w hw => ite_eq_right (fun e : w = g.dst => hw (e.symm ▸ hdst)))
  have len : B.length ≤ m := by
    apply Classical.byContradiction
    intro hn
    have hh : gates (f i) (f j) (fun _ => false) = true :=
      Shows.gates (he _ hi) (he _ hj) hop (fun z hz => (hn (run z hz).1).elim)
    contradiction
  have hr' : r = true ↔ i ∈ refs G o := decide_eq_true_iff
  have hq' : q = true ↔ j ∈ refs G o := decide_eq_true_iff
  have test : check t (k (two x y) (after x y F)) x y (permitted cube x y) r q L = true :=
    check_ok (he _ hi) (he _ hj) hop hx hand allow
      (fun hc hr => rs.solo hc _ hi' (hr'.mp hr))
      (fun hc hq => rs.solo hc _ hj' (hq'.mp hq)) err (fun z hz => (run z hz).2)
  have ex : mark x = M i := mark_pack _ (hx i)
  have ey : mark y = M j := mark_pack _ (hx j)
  have fg : (!cube || ((front || !two x y) && fresh x y F)) = true := by
    cases hc : cube
    · rfl
    have hg := guard hc
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨by
      rcases hg.1 with h | h | h <;> simp [two,h,ex,ey],hg.2.1⟩))
  have lr := hu.length_eq
  simp only [List.length_cons] at lr
  unfold advance
  change ((!cube || ((front || !two x y) && fresh x y F)) && _) = true
  rw [fg,Bool.true_and]
  have okx (hr : r = true) : (!cube || !Nat.beq (mark x) 2) = true := by
    cases hc : cube
    · rfl
    simp [ex,Bool.eq_false_iff,Nat.beq_eq,rs.bound hc _ hi' (hr'.mp hr)]
  have oky (hq : q = true) : (!cube || !Nat.beq (mark y) 2) = true := by
    cases hc : cube
    · rfl
    simp [ey,Bool.eq_false_iff,Nat.beq_eq,rs.bound hc _ hj' (hq'.mp hq)]
  unfold B keep at len
  change (((!cube || !two x y) && _) || _) = true
  rw [Bool.or_eq_true]
  cases hx' : r <;> cases hy' : q <;> rw [hx',hy'] at test len
  · left
    refine Bool.and_eq_true_iff.mpr ⟨?_,test⟩
    cases hc : cube
    · rfl
    by_cases a : M i = 0
    · simp [two,ex,a]
    by_cases d : M j = 0
    · simp [two,ey,d]
    exact ((guard hc).2.2 a d).elim (fun h => by simp [hr'.mpr h] at hx')
      (fun h => by simp [hq'.mpr h] at hy')
  · right
    simp only [Bool.false_eq_true,ite_false,ite_true,List.length_cons] at len
    match hk : m+2-U.length with
    | 0 => omega
    | _+1 => exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr
      (.inr (Bool.and_eq_true_iff.mpr ⟨oky hy',test⟩))))
  · right
    simp only [Bool.false_eq_true,ite_false,ite_true,List.length_cons] at len
    match hk : m+2-U.length with
    | 0 => omega
    | _+1 => exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr
      (.inl (Bool.and_eq_true_iff.mpr ⟨okx hx',test⟩))))
  right
  simp only [ite_true,List.length_cons] at len
  match hk : m+2-U.length with
  | 0 => omega
  | d+1 =>
    refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨?_,test⟩))
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨by cases d <;> first | rfl | omega,okx hx'⟩,oky hy'⟩

theorem scan_ok (h : Active D s U G v o) (he : Displays e v U f) (hm : G.length ≤ m)
    (hl : L.Perm (U.map (painted M f))) (hx : ∀ i, M i < 4)
    (hs : Schedule cube front F M f G o) (err : Failed e v G ∨ b = true) :
    scan cube t m front F b L = true := by
  induction m generalizing U G f L M front F b with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : G.length = 0)] at err
    exact err.resolve_left (by simp [Failed])
  | succ m ih =>
    rw [scan]
    split
    · rename_i hsize
      have len : L.length = U.length := by simpa using hl.length_eq
      cases G with
      | nil => exact err.resolve_left (by simp [Failed])
      | cons g G =>
        have hd := h.different g List.mem_cons_self
        have ha := h.chain.1
        have hb := (List.mem_erase_of_ne hd.symm).mpr h.chain.2.1
        have := List.length_pos_of_mem hb
        rw [List.length_erase_of_mem ha] at this
        omega
    rename_i hn
    have len : L.length = U.length := by simpa using hl.length_eq
    cases G with
    | nil => have := h.length; simp at this; omega
    | cons g G =>
      have hd := h.different g List.mem_cons_self
      have ha := h.chain.1
      have hc := (List.mem_erase_of_ne hd.symm).mpr h.chain.2.1
      have hp := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hc).cons g.a)
      have hu := hl.trans (hp.map (painted M f))
      rw [List.map_cons,List.map_cons] at hu
      rw [len]
      apply pairs_of_perm hu
      intro B hB
      rw [List.nil_append] at hB
      have eq := (hB.symm.trans hu).cons_inv.cons_inv
      have hg := Nat.le_of_succ_le_succ hm
      exact ⟨advance_ok h he hg hx hs err (fun hr hd hp => ih hr hd hg hp)
          (.inl ⟨rfl,rfl⟩) hp eq,
        advance_ok h he hg hx hs err (fun hr hd hp => ih hr hd hg hp)
          (.inr ⟨rfl,rfl⟩) (hp.trans (.swap _ _ _)) eq⟩

#print axioms scan_ok

end KnuthNet.TableSearch.Variation
