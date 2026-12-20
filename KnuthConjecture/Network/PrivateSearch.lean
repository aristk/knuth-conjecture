import KnuthConjecture.Network.SiblingSearch

set_option autoImplicit false

/-! # Searching with two private operands

The low bit marks an operand that cannot be kept or paired with
another marked operand. A newly computed column has no mark.
-/

namespace KnuthNet.TableSearch

open KnuthMatrix

def tag (b : Bool) (x : Nat) : Nat := 2*x + b.toNat

def untag (x : Nat) := x / 2

def clear (x : Nat) := Nat.beq (x % 2) 0

def testPrivate (t : Nat) (k : List Nat → Bool) (x y : Nat) (R : List Nat) : Bool :=
  let s := separation (R.map untag)
  gates (untag x) (untag y) fun z =>
    Nat.beq (Nat.land (Nat.lor (diff z) s) t) t && k (tag false z :: R)

def privateStep (t b : Nat) (k : List Nat → Bool) (x y : Nat) (R : List Nat) : Bool :=
  (clear x || clear y) &&
  (testPrivate t k x y R ||
    match b with
    | 0 => false
    | c+1 =>
      (clear x && testPrivate t k x y (x :: R)) ||
      (clear y && testPrivate t k x y (y :: R)) ||
      (!Nat.beq c 0 && clear x && clear y && testPrivate t k x y (x :: y :: R)))

def apartSearch (t : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | m+1, L =>
    if L.length < 2 then true else
    pairs (privateStep t (m+2-L.length) (apartSearch t m)) [] L

variable {D : Domain} {s : Sig} {U R L : List Nat} {G : Program} {o t i j m : Nat}
  {e : Samples D s t} {v : Values} {f : Nat → Nat} {g : Box} {M : Nat → Bool}

def encode (M : Nat → Bool) (f : Nat → Nat) (i : Nat) := tag (M i) (f i)

theorem untag_tag (b : Bool) (x : Nat) : untag (tag b x) = x := by
  cases b <;> simp [untag,tag] <;> omega

theorem clear_tag (b : Bool) (x : Nat) : clear (tag b x) = true ↔ b = false := by
  cases b <;> simp [clear,tag,Nat.beq_eq]

structure Separate (M : Nat → Bool) (G : Program) (o : Nat) : Prop where
  privateUse : ∀ i, M i = true → (refs G o).count i ≤ 1
  single : ∀ g ∈ G, M g.a = false ∨ M g.b = false
  outputs : ∀ g ∈ G, M g.dst = false

theorem Separate.tail (h : Separate M (g :: G) o) : Separate M G o := by
  refine ⟨?_,fun b hb => h.single _ (List.mem_cons_of_mem _ hb),
    fun b hb => h.outputs _ (List.mem_cons_of_mem _ hb)⟩
  intro i hi
  have := h.privateUse i hi
  simp only [refs,List.count_cons] at this
  omega

private theorem Active.private_step (h : Active D s U (g :: G) v o) (he : Displays e v U f)
    {k : List Nat → Bool} (ik : ∀ {V d K}, Active D s V G v o → Displays e v V d →
      K.Perm (V.map (encode M d)) → k K = true)
    (hs : Separate M (g :: G) o) (hm : G.length ≤ m)
    (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a))
    (hu : U.Perm (i :: j :: R)) (hl : L.Perm (R.map (encode M f))) :
    privateStep t (m+2-U.length) k (encode M f i) (encode M f j) L = true := by
  have hop : Op D g.conj (wire v i) (wire v j) (wire v g.dst) := by
    rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.sound.head
    exact (show Op D _ _ _ _ from h.sound.head).swap
  have hnd := hu.nodup_iff.mp h.nd
  obtain ⟨hin,hnd'⟩ := List.nodup_cons.mp hnd
  obtain ⟨hjn,hnr⟩ := List.nodup_cons.mp hnd'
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
      simp [hjn,hi']
    have hh : q ∈ R := (List.mem_cons.mp ((List.mem_cons.mp (hu.mem_iff.mp hq)).resolve_left
      hi')).resolve_left hj'
    have ht := h.used q hq
    have hh' : q ∈ refs G o := by
      rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [refs,hi',hj'] using ht
    simp [hh,hh']
  have ready (B C : List Nat) (hb : ∀ q ∈ B, q ∈ U) (hn : B.Nodup)
      (hr : ∀ q ∈ U, q ∈ B ↔ q ∈ refs G o) (hc : C.Perm (B.map (encode M f))) :
      B.length ≤ m ∧ testPrivate t k (encode M f i) (encode M f j) C = true := by
    have run (z) (hz : Shows e (wire v g.dst) z) :
        B.length ≤ m ∧ Nat.beq (Nat.land (separation (z :: C.map untag)) t) t = true ∧
        k (tag false z :: C) = true := by
      obtain ⟨d,ht,hd,heq,hd'⟩ := h.tail he hz hb hr hn
      have hp : (z :: C.map untag).Perm ((g.dst :: B).map d) := by
        rw [heq]
        exact List.Perm.cons _ (by simpa [List.map_map,Function.comp_def,encode,untag_tag] using (hc.map untag))
      have hh := ht.length
      rw [List.length_cons] at hh
      refine ⟨by omega, ht.cover hd hp, ik ht hd ?_⟩
      rw [List.map_cons, show encode M d g.dst = tag false z by
        rw [encode,hs.outputs _ List.mem_cons_self,(List.cons.inj heq).1]]
      apply List.Perm.cons
      rw [List.map_congr_left (f := encode M d) (g := encode M f)
        (fun i hi => by rw [encode,encode,hd' i hi])]
      exact hc
    constructor
    · apply Classical.byContradiction
      intro hn'
      have hl' : gates (f i) (f j) (fun _ => false) = true :=
        Shows.gates (he _ hi) (he _ hj) hop (fun z hz => (hn' (run z hz).1).elim)
      contradiction
    simp only [testPrivate,encode,untag_tag]
    exact Shows.gates (he _ hi) (he _ hj) hop fun z hz => Bool.and_eq_true_iff.mpr (run z hz).2
  have allow (q) (he : q = i ∨ q = j) (hmem : q ∈ refs G o) : clear (encode M f q) = true := by
    refine (clear_tag ..).mpr (Bool.eq_false_iff.mpr fun hq => ?_)
    have := hs.privateUse q hq
    have := List.count_pos_iff.mpr hmem
    rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases he with rfl | rfl <;>
      simp only [refs,List.count_cons,beq_self_eq_true,if_true] at * <;> omega
  have len := hu.length_eq
  simp only [List.length_cons] at len
  rw [privateStep.eq_def,Bool.and_eq_true]
  constructor
  · have hh := hs.single g List.mem_cons_self
    simp only [Bool.or_eq_true,encode,clear_tag]
    rcases hand with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hh
    exact hh.symm
  rw [Bool.or_eq_true]
  by_cases ia : i ∈ refs G o
  · have ci := allow i (.inl rfl) ia
    right
    by_cases jb : j ∈ refs G o
    · have cj := allow j (.inr rfl) jb
      have h := ready (i :: j :: R) (encode M f i :: encode M f j :: L)
        (fun _ => hu.mem_iff.mpr) hnd
        (fun q hq => by rw [mem q hq]; simp [ia,jb,or_comm,or_assoc]) ((hl.cons _).cons _)
      have := h.1
      simp only [List.length_cons] at this
      match hk : m+2-U.length with
      | 0 => omega
      | c+1 =>
        apply Bool.or_eq_true _ _ |>.mpr
        exact .inr (by simp [ci,cj,h.2]; cases c <;> first | rfl | omega)
    have h := ready (i :: R) (encode M f i :: L) (by simp [hi]; exact sub)
      (List.nodup_cons.mpr ⟨fun h => hin (List.mem_cons_of_mem _ h),hnr⟩)
      (fun q hq => by rw [mem q hq]; simp [ia,jb,or_comm]) (hl.cons _)
    have := h.1
    rw [List.length_cons] at this
    match hk : m+2-U.length with
    | 0 => omega
    | _+1 => simp [ci,h.2]
  by_cases jb : j ∈ refs G o
  · have cj := allow j (.inr rfl) jb
    have h := ready (j :: R) (encode M f j :: L) (by simp [hj]; exact sub) hnd'
      (fun q hq => by rw [mem q hq]; simp [ia,jb,or_comm]) (hl.cons _)
    have := h.1
    rw [List.length_cons] at this
    right
    match hk : m+2-U.length with
    | 0 => omega
    | _+1 => simp [cj,h.2]
  exact .inl (ready R L sub hnr (fun q hq => by rw [mem q hq]; simp [ia,jb]) hl).2

theorem Active.apart_ok (h : Active D s U G v o) (he : Displays e v U f) (hm : G.length ≤ m)
    (hl : L.Perm (U.map (encode M f))) (hs : Separate M G o) : apartSearch t m L = true := by
  induction m generalizing U G f L with
  | zero => rfl
  | succ m ih =>
    rw [apartSearch]
    split
    · rfl
    rename_i hn
    have len : L.length = U.length := by simpa using hl.length_eq
    cases G with
    | nil => have := h.length; simp at this; omega
    | cons g G =>
      have hd := h.different g List.mem_cons_self
      have ha := h.chain.1
      have hc := (List.mem_erase_of_ne hd.symm).mpr h.chain.2.1
      have hp := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hc).cons g.a)
      let R := (U.erase g.a).erase g.b
      have hu := hl.trans (hp.map (encode M f))
      rw [List.map_cons,List.map_cons] at hu
      rw [len]
      apply pairs_of_perm hu
      intro B hB
      rw [List.nil_append] at hB
      have eq : B.Perm (R.map (encode M f)) := (hB.symm.trans hu).cons_inv.cons_inv
      have hg := Nat.le_of_succ_le_succ hm
      exact ⟨h.private_step he (fun hr hd hp => ih hr hd hg hp hs.tail)
          hs hg (.inl ⟨rfl,rfl⟩) hp eq,
        h.private_step he (fun hr hd hp => ih hr hd hg hp hs.tail)
          hs hg (.inr ⟨rfl,rfl⟩) (hp.trans (.swap _ _ _)) eq⟩

#print axioms Active.apart_ok

end KnuthNet.TableSearch
