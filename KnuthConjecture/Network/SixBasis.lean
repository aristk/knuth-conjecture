import KnuthConjecture.Network.SignBasis
import KnuthConjecture.Network.SixTable

set_option autoImplicit false

/-! # Choosing the dependent sign away from the first gate -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {i j q k d : Nat} {L R : List Nat}

private theorem choose_name (hi : Inst37 σ) (hr : Relates σ L) (hne : L ≠ [])
    (hs : Spans σ n a) (hd : σ.Fp.length = 5)
    (hi' : i ∈ n.X) (hj : j ∈ n.X) :
    ∃ q ∈ L, q ≠ a i ∧ q ≠ a j ∧ (n.X.length = 5 → q ∉ n.X.map a) := by
  by_cases he : n.X.length = 5
  · obtain ⟨q, hq, hu⟩ : ∃ q ∈ L, q ∉ n.X.map a := by
      apply Classical.byContradiction
      intro hno
      have sub (j) (hj : j ∈ L) : j ∈ n.X.map a :=
        Classical.byContradiction fun ht => hno ⟨j, hj, ht⟩
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hne
      obtain ⟨x, hx, hx'⟩ := hs.realize (he.trans hd.symm) (fun _ => false)
      obtain ⟨y, hy, hy'⟩ := hs.realize (he.trans hd.symm) (fun u => unitDir t (a u))
      have eq := hr.fixed.eq hx hy
      have h0 : parityOver L x = false := by
        apply par_zero
        intro j hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (sub j hj)
        exact hx' u hu
      have h1 : parityOver L y = parityOver L (unitDir t) := by
        apply par_congr
        intro j hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (sub j hj)
        exact hy' u hu
      rw [h0, h1, count_unit, count_once hr.nd ht] at eq
      contradiction
    exact ⟨q, hq, fun e => hu (List.mem_map.mpr ⟨_, hi', e.symm⟩),
      fun e => hu (List.mem_map.mpr ⟨_, hj, e.symm⟩), fun _ => hu⟩
  have hh := hr.three_le hi hne
  apply Classical.byContradiction
  intro hno
  have sub : ∀ t ∈ L, t ∈ [a i, a j] := by
    intro t ht
    by_cases h : t = a i
    · simp [h]
    have eq : t = a j := Classical.byContradiction fun h' => hno ⟨t, ht, h, h', fun e => (he e).elim⟩
    simp [eq]
  have := nodup_length_le145 _ _ hr.nd sub
  simp at this
  omega

private theorem partition (L : List Nat) (p : Nat → Bool) :
    ∃ R d, L.Perm R ∧ d ≤ L.length ∧ R.filter p = R.take d := by
  refine ⟨_, _, (List.filter_append_perm p L).symm, List.length_filter_le p L, ?_⟩
  rw [List.take_left, List.filter_append, List.filter_eq_self.mpr
    (show ∀ x ∈ L.filter p, p x = true from fun _ hx => (List.mem_filter.mp hx).2)]
  have he : (L.filter (fun x => !p x)).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    simpa using (List.mem_filter.mp hj).2
  rw [he, List.append_nil]

private theorem pair (i j : Nat) (a : Nat → Nat) (p : Nat → Bool) :
    ∃ u v k, ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∧ k ≤ 2 ∧
      [a u, a v].filter p = [a u, a v].take k := by
  cases h : p (a i) <;> cases g : p (a j)
  · exact ⟨i, j, 0, .inl ⟨rfl, rfl⟩, by decide, by simp [h, g]⟩
  · exact ⟨j, i, 1, .inr ⟨rfl, rfl⟩, by decide, by simp [h, g]⟩
  · exact ⟨i, j, 1, .inl ⟨rfl, rfl⟩, by decide, by simp [h, g]⟩
  exact ⟨i, j, 2, .inl ⟨rfl, rfl⟩, by decide, by simp [h, g]⟩

/-- Order the other five signs with the two operands first and the
    factors of the sixth sign first within each part. -/
theorem arrange (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (hs : Spans σ n a) (hi' : i ∈ n.X) (hj : j ∈ n.X)
    (hr : a i ∈ σ.Re) (ht : a j ∈ σ.Re) (hne : a i ≠ a j) :
    ∃ u v q R k d, ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) ∧
      σ.Re.Perm (q :: a u :: a v :: R) ∧ k ≤ 2 ∧ d ≤ 3 ∧
      Relates σ (q :: ([a u, a v].take k ++ R.take d)) ∧
      (n.X.length = 5 → q ∉ n.X.map a) := by
  obtain ⟨L, hl, hne'⟩ := real_dependency hi (by omega)
  obtain ⟨q, hq, hqi, hqj, hu⟩ := choose_name hi hl hne' hs hd hi' hj
  let p := fun t => decide (t ∈ L)
  obtain ⟨u, v, k, hor, hk, hpair⟩ := pair i j a p
  have hqr := hl.real _ hq
  have h1 : a i ∈ σ.Re.erase q := (List.mem_erase_of_ne hqi.symm).mpr hr
  have h2 := (List.mem_erase_of_ne hne.symm).mpr ((List.mem_erase_of_ne hqj.symm).mpr ht)
  let B := ((σ.Re.erase q).erase (a i)).erase (a j)
  have he : σ.Re.Perm (q :: a i :: a j :: B) :=
    (List.perm_cons_erase hqr).trans (((List.perm_cons_erase h1).trans
      ((List.perm_cons_erase h2).cons _)).cons q)
  have ha : σ.Re.Perm (q :: a u :: a v :: B) := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    exact he.trans ((List.Perm.swap _ _ _).cons _)
  have len := he.length_eq
  simp only [List.length_cons] at len
  obtain ⟨R, d, hb, hd', hfilter⟩ := partition B p
  have hp := ha.trans (((hb.cons _).cons _).cons _)
  refine ⟨u, v, q, R, k, d, hor, hp, hk, by omega, hl.perm ?_, hu⟩
  have sub : L.Perm (σ.Re.filter p) := by
    apply perm_of_nodup_subset145 _ _ hl.nd
    · exact fun t ht => List.mem_filter.mpr ⟨hl.real t ht, decide_eq_true ht⟩
    exact nodup_length_le145 _ _ (hi.normal.Renodup.filter p) (fun _ h =>
      of_decide_eq_true (List.mem_filter.mp h).2)
  have hq' : p q = true := decide_eq_true hq
  have e := sub.trans (hp.filter p)
  rw [show q :: a u :: a v :: R = q :: ([a u, a v] ++ R) from rfl, List.filter_cons,
    if_pos hq', List.filter_append, hpair, hfilter] at e
  exact e

#print axioms arrange

theorem label_list {U V : List Nat} (hn : U.Nodup) (hl : U.length = V.length) :
    ∃ f : Nat → Nat, U.map f = V := by
  induction U generalizing V with
  | nil => exact ⟨id, by simpa using (List.eq_nil_of_length_eq_zero hl.symm).symm⟩
  | cons i U ih =>
    cases V with
    | nil => simp at hl
    | cons j V =>
      obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
      obtain ⟨f, hf⟩ := ih hn (by simpa using hl)
      let g u := if u = i then j else f u
      have eq : U.map g = U.map f := List.map_congr_left (fun u hu => if_neg
        (fun e : u = i => hi (e ▸ hu)))
      exact ⟨g, by rw [List.map_cons, eq, hf]; simp [g]⟩

theorem table (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (hp : σ.Re.Perm (q :: i :: j :: R)) (hr : Relates σ (q :: ([i, j].take k ++ R.take d)))
    {b c : Bool} (ho : Oriented σ b c) :
    ∃ (p : Bool) (f : Nat → Nat) (e : Samples σ.Dom (target σ)
        (goal c (last k d p :: [0,1,2,3,4].map column))),
      f q = last k d p ∧ f i = column 0 ∧ f j = column 1 ∧ R.map f = [2,3,4].map column ∧
      ∀ t ∈ σ.Re, Shows e (coord t) (f t) := by
  let A := [i, j].take k ++ R.take d
  let B := i :: j :: R
  let p := parityOver (q :: A) (oriented σ b σ.x0)
  have len := hp.length_eq
  change σ.Re.length = B.length + 1 at len
  obtain ⟨f, he⟩ := label_list (hp.nodup_iff.mp hi.normal.Renodup)
    (V := last k d p :: [0,1,2,3,4].map column) (by rw [← hp.length_eq, hm]; rfl)
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at he
  obtain ⟨hq, hi', hj, ht⟩ := he
  have ha : A.map f = (factors k d).map column := by
    unfold A factors
    rw [List.map_append, List.map_take, List.map_take, List.map_append,
      List.map_take, List.map_take]
    simp [hi', hj, ht]
  have hw : (last k d p :: [0,1,2,3,4].map column).Perm (σ.Re.map f) := by
    apply List.Perm.trans _ (hp.map f).symm
    simp [hi', hj, ht, hq]
  obtain ⟨e, hh⟩ := ho.table (inst11_of_inst37 hi) f hw (by
    intro u hu
    obtain ⟨x, hx, he⟩ := (hr.basis hi hp (by change B.length = _; omega)).oriented b
      (fun r => (f r).testBit u)
    refine ⟨x, hx, fun r hr' => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mp hr') with rfl | hr'
    · rw [hr.value b hx, hq, last, neg_bit _ _ _ hu, ← ha, codeXor_bit]
      exact congrArg (xor p) (par_congr (fun t ht => he t (hr.sub hp t ht)))
    exact he _ hr')
  exact ⟨p, f, e, hq, hi', hj, ht, hh⟩

#print axioms table

end KnuthNet.Six
