import KnuthConjecture.Network.Restrictions
import KnuthConjecture.Network.SignBasis

set_option autoImplicit false

/-! # Reading a signed list with one relation

Choose freely the values of all but one sign. The relation then
determines the remaining sign. The same parametrization works when
the circuit reads that sign and when it omits it.
-/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α : Type} {σ : State145} {a : Nat → Nat} {U B T : List Nat} {v : Values}
  {b c : Bool} {u : Nat} {L R : List (α → Bool)}

theorem index_list {β : Type} [Inhabited β] {V : List β} (hn : U.Nodup) (hl : U.length = V.length) :
    ∃ f : Nat → β, U.map f = V := by
  induction U generalizing V with
  | nil => exact ⟨fun _ => default, by simpa using (List.eq_nil_of_length_eq_zero hl.symm).symm⟩
  | cons i U ih =>
    cases V with
    | nil => simp at hl
    | cons j V =>
      obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
      obtain ⟨f, hf⟩ := ih hn (by simpa using hl)
      let g u := if u = i then j else f u
      have eq : U.map g = U.map f := List.map_congr_left (fun u hu => ite_eq_right
        (fun e : u = i => hi (e ▸ hu)))
      exact ⟨g, by rw [List.map_cons, eq, hf]; simp [g]⟩

def sumTest (c : Bool) (L : List (α → Bool)) (x : α) : Bool :=
  decide (((if c then 1 else 0 : Int) + (L.map (fun h => signZ (h x))).sum) % 3 = 0)

def product (p : Bool) (L : List (α → Bool)) (x : α) :=
  xor p (L.foldr (fun h r => xor (h x) r) false)

theorem product_map (p : Bool) (l : Nat → α → Bool) (x : α) :
    product p (T.map l) x = xor p (parityOver T (fun j => l j x)) := by
  simp [product, parityOver, List.foldr_map]

/-- An assignment of signed coordinates induces the corresponding
    primary signals. The output is read up to phase as usual. -/
theorem signed_model {D : Domain} (hi : Inst11 σ) (hc : Oriented σ b c) (l : Nat → α → Bool)
    (hp : L.Perm (σ.Re.map l)) (hq : R.Perm ((U.map a).map l))
    (hr : ∀ i ∈ U, a i ∈ σ.Re ∧ Same D (wire v i) (coord (a i)))
    (hs : ∀ t, ∃ x, D x ∧ ∀ j ∈ σ.Re, oriented σ b x j = l j t) :
    ∃ m : Model D (target σ) v U (sumTest c L) R, m.label = l ∘ a := by
  let row t := Classical.choose (hs t)
  have valid t : D (row t) := (Classical.choose_spec (hs t)).1
  have eq t j (hj : j ∈ σ.Re) : oriented σ b (row t) j = l j t :=
    (Classical.choose_spec (hs t)).2 j hj
  refine ⟨⟨row, valid, l ∘ a, by rwa [List.map_map] at hq, ?_, false, ?_⟩, rfl⟩
  · intro i hi'
    obtain ⟨real, same⟩ := hr _ hi'
    obtain ⟨p, hx⟩ := same.phase
    refine ⟨xor p (xor b (σ.sign (a i))), fun t => ?_⟩
    change wire v i (row t) = xor _ (l (a i) t)
    rw [hx _ (valid t), ← eq t _ real]
    simp [coord, oriented, signBit, xorDir, Bool.xor_left_comm]
  intro t
  apply Bool.eq_iff_iff.mpr
  rw [hc.target hi, Bool.false_xor, sumTest, decide_eq_true_eq,
    sum_map_perm_int145 _ hp, List.map_map]
  have e (j) (hj : j ∈ σ.Re) : signZ (oriented σ b (row t) j) = signZ (l j t) :=
    congrArg signZ (eq _ _ hj)
  rw [List.map_congr_left e]
  rfl

theorem signed {D : Domain} (hi : Inst11 σ) (hc : Oriented σ b c) (l : Nat → α → Bool)
    (hp : L.Perm (σ.Re.map l)) (hq : R.Perm ((U.map a).map l))
    (hr : ∀ i ∈ U, a i ∈ σ.Re ∧ Same D (wire v i) (coord (a i)))
    (hs : ∀ t, ∃ x, D x ∧ ∀ j ∈ σ.Re, oriented σ b x j = l j t) :
    Nonempty (Model D (target σ) v U (sumTest c L) R) := by
  obtain ⟨m,_⟩ := signed_model hi hc l hp hq hr hs
  exact ⟨m⟩

theorem dependent (hi : Inst37 σ) (hp : σ.Re.Perm (u :: B)) (hr : Relates σ (u :: T))
    (hd : B.length = σ.Fp.length) (ht : ∃ V, B = T ++ V)
    (hl : B.length = L.length) (b : Bool) :
    ∃ l : Nat → α → Bool, B.map l = L ∧
      l u = product (parityOver (u :: T) (oriented σ b σ.x0)) (L.take T.length) ∧
      ∀ t, ∃ x, σ.Dom x ∧ ∀ j ∈ σ.Re, oriented σ b x j = l j t := by
  let p := parityOver (u :: T) (oriented σ b σ.x0)
  obtain ⟨l, he⟩ := index_list (hp.nodup_iff.mp hi.normal.Renodup)
    (V := product p (L.take T.length) :: L) (by simp [hl])
  obtain ⟨hu, hb⟩ := List.cons.inj he
  refine ⟨l, hb, hu, fun t => ?_⟩
  obtain ⟨x, hx, eq⟩ := (hr.basis hi hp hd).oriented b (fun j => l j t)
  refine ⟨x, hx, fun j hj => ?_⟩
  rcases List.mem_cons.mp (hp.mem_iff.mp hj) with rfl | hj
  · have et : L.take T.length = T.map l := by
      obtain ⟨V, h⟩ := ht
      rw [← hb, ← List.map_take, h, List.take_left]
    rw [hu, et, product_map, hr.value b hx]
    exact congrArg (xor p) (par_congr (fun _ hm => eq _ (hr.sub hp _ hm)))
  exact eq _ hj

end KnuthNet.Restriction
