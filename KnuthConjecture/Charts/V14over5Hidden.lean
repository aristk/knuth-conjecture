import KnuthConjecture.Charts.V14over5Spectral

/-- A mask cut or padded with `false` to length `k`. -/
def padTo145 : Nat → List Bool → List Bool
  | 0, _ => []
  | k + 1, [] => false :: padTo145 k []
  | k + 1, x :: xs => x :: padTo145 k xs

theorem length_padTo145 : ∀ (k : Nat) (m : List Bool), (padTo145 k m).length = k
  | 0, _ => rfl
  | k + 1, [] => by
    show (false :: padTo145 k []).length = k + 1
    rw [List.length_cons, length_padTo145 k []]
  | k + 1, x :: xs => by
    show (x :: padTo145 k xs).length = k + 1
    rw [List.length_cons, length_padTo145 k xs]

theorem dotB_padTo145 : ∀ (k : Nat) (β m : List Bool), β.length = k →
    dotB β m = dotB β (padTo145 k m)
  | 0, β, m, h => by
    have : β = [] := List.eq_nil_of_length_eq_zero h
    subst this
    rfl
  | k + 1, [], m, h => by simp at h
  | k + 1, b :: bs, [], h => by
    have hbs : bs.length = k := by simpa using h
    have ih := dotB_padTo145 k bs [] hbs
    show dotB (b :: bs) [] = dotB bs (padTo145 k [])
    rw [dotB_nil_right, ← ih, dotB_nil_right]
  | k + 1, b :: bs, x :: xs, h => by
    have hbs : bs.length = k := by simpa using h
    have ih := dotB_padTo145 k bs xs hbs
    show dotB (b :: bs) (x :: xs) = dotB (b :: bs) (x :: padTo145 k xs)
    cases x
    · exact ih
    · show xor b (dotB bs xs) = xor b (dotB bs (padTo145 k xs))
      rw [ih]

theorem getD_mem145 {α : Type} (L : List α) (j : Nat) (hj : j < L.length) (d : α) :
    L.getD j d ∈ L := by
  have : L.getD j d = L[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [this]
  exact List.getElem_mem hj

theorem mem_getD145 {α : Type} (L : List α) (d : α) {a : α} (ha : a ∈ L) :
    ∃ j, j < L.length ∧ L.getD j d = a := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp ha
  refine ⟨j, hj, ?_⟩
  rw [← e]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem sum_range_getD145 {α : Type} (L : List α) (d : α) (g : α → Int) :
    ((List.range L.length).map (fun j => g (L.getD j d))).sum = (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      List.map_cons, List.sum_cons]
    have e : ((List.range L.length).map ((fun j => g ((a :: L).getD j d)) ∘ Nat.succ)).sum
        = ((List.range L.length).map (fun j => g (L.getD j d))).sum := by
      congr 1
    rw [e, ih]
    rfl

theorem natCast_sum145 {α : Type} (L : List α) (g : α → Nat) :
    (((L.map g).sum : Nat) : Int) = (L.map (fun x => ((g x : Nat) : Int))).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

/-- The hidden parts read off a list of masks. -/
theorem map_range_getD145 (β : List Bool) :
    (List.range β.length).map (fun p => β.getD p false) = β := by
  induction β with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    show b :: (List.range bs.length).map (fun p => bs.getD p false) = b :: bs
    rw [ih]

/-- The hidden classes: the masks with a nonzero hidden part on which `f` does not vanish mod `3`. -/
def clOf145 (h r : Nat) (f : List Bool → Int) : List (List Bool) :=
  (allMasks (h + r)).filter (fun w => decide (w.take h ≠ zerosM145 h ∧ f w % 3 ≠ 0))

/-- The sum of `f` over the masks with zero hidden part. -/
def kap145 (h r : Nat) (f : List Bool → Int) : Int :=
  ((allMasks (h + r)).map (fun w => if w.take h = zerosM145 h then f w else 0)).sum

theorem mem_clOf145 (h r : Nat) (f : List Bool → Int) (w : List Bool) :
    w ∈ clOf145 h r f ↔ w.length = h + r ∧ w.take h ≠ zerosM145 h ∧ f w % 3 ≠ 0 := by
  unfold clOf145
  rw [List.mem_filter, mem_allMasks_iff145, decide_eq_true_eq]

theorem sum_map_ite_filter145 {α : Type} (L : List α) (p : α → Prop) [DecidablePred p]
    (g : α → Int) :
    (L.map (fun x => if p x then g x else 0)).sum
      = ((L.filter (fun x => decide (p x))).map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : p a
    · simp [ha, ih]
    · simp [ha, ih]

theorem chiZ_take145 (h r : Nat) (w z : List Bool) (hw : w.length = h + r) (hz : z.length = h) :
    chiZ w (z ++ zerosM145 r) = chiZ (w.take h) z := by
  have hl : (w.take h).length = z.length := by
    rw [List.length_take, hz]
    omega
  have e : dotB w (z ++ zerosM145 r) = dotB (w.take h) z := by
    have h1 : dotB (w.take h ++ w.drop h) (z ++ zerosM145 r)
        = xor (dotB (w.take h) z) (dotB (w.drop h) (zerosM145 r)) :=
      dotB_append145 (w.take h) (w.drop h) z (zerosM145 r) hl
    rw [List.take_append_drop, dotB_zerosM_right145] at h1
    rw [h1]
    cases dotB (w.take h) z <;> rfl
  unfold chiZ
  rw [e]

/-- Mod `3`, the spectrum at `z ++ 0_r` is the constant `kap` plus a signed sum of characters of
    the hidden parts over the hidden classes. -/
theorem spec_hidden145 (h r : Nat) (f : List Bool → Int) (z : List Bool) (hz : z.length = h) :
    spec145 (h + r) f (z ++ zerosM145 r) % 3
      = (kap145 h r f + ((clOf145 h r f).map (fun w => f w * chiZ (w.take h) z)).sum) % 3 := by
  unfold spec145
  have e1 : ∀ w ∈ allMasks (h + r),
      (f w * chiZ w (z ++ zerosM145 r)) % 3
        = ((if w.take h = zerosM145 h then f w else 0)
          + (if (w.take h ≠ zerosM145 h ∧ f w % 3 ≠ 0) then f w * chiZ (w.take h) z else 0)) % 3 := by
    intro w hw
    rw [chiZ_take145 h r w z (mem_allMasks_iff145.mp hw) hz]
    by_cases h1 : w.take h = zerosM145 h
    · rw [ite_eq_left h1, ite_eq_right (fun hh => hh.1 h1), h1, chiZ_zeros145]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : f w % 3 = 0
      · rw [ite_eq_right (fun hh => hh.2 h2)]
        rcases chiZ_pm (w.take h) z with e | e <;> rw [e] <;> omega
      · rw [ite_eq_left ⟨h1, h2⟩]
        omega
  rw [sum_emod145 (allMasks (h + r)) _ _ e1, sum_map_add_int,
    sum_map_ite_filter145 (allMasks (h + r)) (fun w => w.take h ≠ zerosM145 h ∧ f w % 3 ≠ 0)
      (fun w => f w * chiZ (w.take h) z)]
  rfl

/-- The chart of the hidden classes: the pivots are `0, ..., h - 1` and the coordinate `h + j`
    has the hidden part of the `j`-th class as its direction. -/
def hdir145 (h : Nat) (cl : List (List Bool)) (p i : Nat) : Bool :=
  if i < h then decide (p = i) else ((cl.getD (i - h) []).take h).getD p false

/-- The coefficient of the coordinate `h + j`: the residue of the value of the `j`-th class. -/
def hcoef145 (h : Nat) (cl : List (List Bool)) (cf : List Bool → Int) (i : Nat) : Nat :=
  (cf (cl.getD (i - h) []) % 3).toNat

theorem lin_dotB145 (dir : Nat → Nat → Bool) (v : Nat → Bool) (i : Nat) :
    ∀ L : List Nat, lin145 L dir v i = dotB (L.map (fun p => dir p i)) (L.map v)
  | [] => rfl
  | a :: L => by
    have ih := lin_dotB145 dir v i L
    rw [lin145_cons, List.map_cons, List.map_cons]
    cases hva : v a
    · show xor (false && dir a i) (lin145 L dir v i)
        = dotB (dir a i :: L.map (fun p => dir p i)) (false :: L.map v)
      rw [Bool.false_and, Bool.false_xor]
      exact ih
    · show xor (true && dir a i) (lin145 L dir v i)
        = dotB (dir a i :: L.map (fun p => dir p i)) (true :: L.map v)
      rw [Bool.true_and, ih]
      rfl

theorem lin_zero145 (dir : Nat → Nat → Bool) (v : Nat → Bool) (i : Nat) :
    ∀ L : List Nat, (∀ p ∈ L, v p = false) → lin145 L dir v i = false
  | [], _ => rfl
  | a :: L, h => by
    rw [lin145_cons, h a List.mem_cons_self,
      lin_zero145 dir v i L (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    rfl

theorem map_eq_zeros145 (v : Nat → Bool) :
    ∀ L : List Nat, L.map v = zerosM145 L.length → ∀ p ∈ L, v p = false
  | [], _, p, hp => by cases hp
  | a :: L, h, p, hp => by
    have h' : v a :: L.map v = false :: zerosM145 L.length := h
    have h1 := List.cons.inj h'
    rcases List.mem_cons.mp hp with e | e
    · rw [e]
      exact h1.1
    · exact map_eq_zeros145 v L h1.2 p e

theorem hdir_map145 (h : Nat) (cl : List (List Bool)) (hlen : ∀ w ∈ cl, h ≤ w.length) (j : Nat)
    (hj : j < cl.length) :
    (List.range h).map (fun p => hdir145 h cl p (j + h)) = (cl.getD j []).take h := by
  have hw : cl.getD j [] ∈ cl := getD_mem145 cl j hj []
  have hl : ((cl.getD j []).take h).length = h := by
    rw [List.length_take]
    have := hlen _ hw
    omega
  have e : ∀ p, hdir145 h cl p (j + h) = ((cl.getD j []).take h).getD p false := by
    intro p
    unfold hdir145
    rw [ite_eq_right (by omega), show j + h - h = j by omega]
  have key := map_range_getD145 ((cl.getD j []).take h)
  rw [hl] at key
  calc (List.range h).map (fun p => hdir145 h cl p (j + h))
      = (List.range h).map (fun p => ((cl.getD j []).take h).getD p false) :=
        List.map_congr_left (fun p _ => e p)
    _ = (cl.getD j []).take h := key

theorem sep_hidden145 (h : Nat) (cl : List (List Bool)) (hlen : ∀ w ∈ cl, h ≤ w.length)
    (hA : Ann0_145 h (cl.map (fun w => w.take h))) :
    Sep145 (List.range h) (hdir145 h cl) ((List.range cl.length).map (fun j => j + h)) := by
  intro v hv i
  have hvl : (List.range h).map v ∈ allMasks h :=
    mem_allMasks_iff145.mpr (by rw [List.length_map, List.length_range])
  have hort : ∀ b ∈ cl.map (fun w => w.take h), dotB b ((List.range h).map v) = false := by
    intro b hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j, hj, hjw⟩ := mem_getD145 cl [] hw
    have h1 := hv (j + h) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    rw [lin_dotB145, hdir_map145 h cl hlen j hj, hjw] at h1
    exact h1
  have h0 := hA _ hvl hort
  have hz : ∀ p ∈ List.range h, v p = false := by
    apply map_eq_zeros145 v (List.range h)
    rw [List.length_range]
    exact h0
  exact lin_zero145 _ v i (List.range h) hz

/-- If the spectrum at the points `z ++ 0_r` never vanishes mod `3` and the hidden parts of the
    hidden classes span `F_2^h`, there are at least `2 h - 2` hidden classes. -/
theorem hidden_bound145 (h : Nat) (cl : List (List Bool)) (cf : List Bool → Int) (κ : Int)
    (hcf : ∀ w ∈ cl, cf w % 3 ≠ 0) (hlen : ∀ w ∈ cl, h ≤ w.length)
    (hA : Ann0_145 h (cl.map (fun w => w.take h)))
    (hN : ∀ z ∈ allMasks h, (κ + (cl.map (fun w => cf w * chiZ (w.take h) z)).sum) % 3 ≠ 0) :
    2 * h ≤ cl.length + 2 := by
  have hchart : DirectionChart (List.range h) (hdir145 h cl) := by
    refine ⟨List.nodup_range, fun i _ j hj => ?_⟩
    have hj' : j < h := List.mem_range.mp hj
    unfold hdir145 unitDir
    rw [ite_eq_left hj']
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hZ : ((List.range cl.length).map (fun j => j + h)).Nodup :=
    nodup_map_on_gen145 _ _ List.nodup_range (fun a _ b _ hab => by omega)
  have hcoef : ∀ z ∈ (List.range cl.length).map (fun j => j + h), hcoef145 h cl cf z % 3 ≠ 0 := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    have hj' : j < cl.length := List.mem_range.mp hj
    have := hcf _ (getD_mem145 cl j hj' [])
    unfold hcoef145
    rw [show j + h - h = j by omega]
    omega
  have hsep := sep_hidden145 h cl hlen hA
  obtain ⟨C, hC⟩ : ∃ C : Nat, C = ((-(κ + (cl.map cf).sum)) % 3).toNat := ⟨_, rfl⟩
  have hmiss : ∀ y, CosetPts (fun _ => false) (chartDirs (List.range h) (hdir145 h cl)) y →
      (((List.range cl.length).map (fun j => j + h)).map
        (fun z => if y z = true then hcoef145 h cl cf z else 0)).sum % 3 ≠ C % 3 := by
    intro y hy hEq
    obtain ⟨mask, hmask⟩ := hy
    obtain ⟨m', hm'⟩ : ∃ m', m' = padTo145 h mask := ⟨_, rfl⟩
    have hm'l : m'.length = h := by rw [hm', length_padTo145]
    have hy : ∀ j, j < cl.length → y (j + h) = dotB ((cl.getD j []).take h) m' := by
      intro j hj
      have h1 := congrFun hmask (j + h)
      rw [h1]
      show xor false (spanShift (chartDirs (List.range h) (hdir145 h cl)) mask (j + h)) = _
      rw [Bool.false_xor, spanShift_eq_dotB]
      have e : (chartDirs (List.range h) (hdir145 h cl)).map (fun g => g (j + h))
          = (List.range h).map (fun p => hdir145 h cl p (j + h)) := by
        unfold chartDirs
        rw [List.map_map]
        rfl
      rw [e, hdir_map145 h cl hlen j hj, hm']
      have hl : ((cl.getD j []).take h).length = h := by
        rw [List.length_take]
        have := hlen _ (getD_mem145 cl j hj [])
        omega
      exact dotB_padTo145 h _ mask hl
    have hS : ((((List.range cl.length).map (fun j => j + h)).map
        (fun z => if y z = true then hcoef145 h cl cf z else 0)).sum : Int)
        = (cl.map (fun w => if dotB (w.take h) m' = true then cf w % 3 else 0)).sum := by
      rw [natCast_sum145, List.map_map,
        ← sum_range_getD145 cl []
          (fun w => if dotB (w.take h) m' = true then cf w % 3 else 0)]
      congr 1
      apply List.map_congr_left
      intro j hj
      have hj' : j < cl.length := List.mem_range.mp hj
      simp only [Function.comp]
      rw [hy j hj']
      unfold hcoef145
      rw [show j + h - h = j by omega]
      by_cases hd : dotB ((cl.getD j []).take h) m' = true
      · rw [ite_eq_left hd, ite_eq_left hd]
        omega
      · rw [ite_eq_right hd, ite_eq_right hd]
        rfl
    have hm'mem : m' ∈ allMasks h := mem_allMasks_iff145.mpr hm'l
    have h2 := hN m' hm'mem
    have h3 : (cl.map (fun w => cf w * chiZ (w.take h) m')).sum % 3
        = (cl.map (fun w => cf w
          + (if dotB (w.take h) m' = true then cf w % 3 else 0))).sum % 3 := by
      apply sum_emod145
      intro w _
      unfold chiZ signZ
      by_cases hd : dotB (w.take h) m' = true
      · rw [ite_eq_left hd, ite_eq_left hd]
        omega
      · rw [ite_eq_right hd, ite_eq_right hd]
        omega
    rw [sum_map_add_int] at h3
    omega
  have := missed145 (hcoef145 h cl cf) (fun _ => false) hchart hZ hcoef hsep C hmiss
  simpa using this
