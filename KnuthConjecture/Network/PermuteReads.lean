import KnuthConjecture.Network.FiveReads

set_option autoImplicit false

/-! # Permutations of interchangeable inputs

Assign values in the order of the actual reads. A permutation of
the four free inputs, or of all five inputs with prescribed parity,
does not change the sum test.
-/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α β : Type} {L R : List (α → Bool)} {f a b : α → Bool}

theorem permute_read {ι κ : Type} {L R : List ι} {V : List κ}
    (hp : L.Perm R) (len : R.length = V.length) :
    ∃ T, V.Perm T ∧ ∀ g : ι → κ, L.map g = T → R.map g = V := by
  induction hp generalizing V with
  | nil => exact ⟨V,.rfl,fun _ e => e⟩
  | cons i p ih =>
    cases V with
    | nil => contradiction
    | cons v V =>
      obtain ⟨T,ht,h⟩ := ih (Nat.succ.inj len)
      refine ⟨_,ht.cons v,?_⟩
      intro g eq
      obtain ⟨e,he⟩ := List.cons.inj eq
      rw [List.map_cons,e,h g he]
  | swap x y L =>
    match V with
    | u :: v :: V =>
      refine ⟨_,List.Perm.swap v u V,?_⟩
      intro g eq
      obtain ⟨e,h⟩ := List.cons.inj eq
      obtain ⟨e',h'⟩ := List.cons.inj h
      rw [List.map_cons,List.map_cons,e,e',h']
    | [] | [_] => simp at len
  | trans p q ih jh =>
    obtain ⟨T,ht,h⟩ := jh len
    obtain ⟨W,hw,w⟩ := ih (q.length_eq.trans (len.trans ht.length_eq))
    exact ⟨_,ht.trans hw,fun g e => h g (w g e)⟩

def Exchangeable (f : α → Bool) (L : List (α → Bool)) : Prop :=
  ∀ R, L.Perm R → ∃ t : α → α, pull t R = L ∧ f ∘ t = f

theorem Exchangeable.of_perm
    (h : ∀ R, L.Perm R → ∃ t : α → α, pull t L = R ∧ f ∘ t = f) :
    Exchangeable f L := by
  intro R hp
  obtain ⟨T, ht, lab⟩ := permute_read hp hp.length_eq.symm
  obtain ⟨t,eq,ans⟩ := h _ ht
  exact ⟨t,lab (fun a => a ∘ t) eq,ans⟩

theorem sumTest.perm (hp : L.Perm R) (c : Bool) : sumTest c L = sumTest c R := by
  funext x
  simp only [sumTest,sum_map_perm_int145 _ hp]

theorem product.perm (hp : L.Perm R) (p : Bool) : product p L = product p R := by
  funext x
  unfold product
  induction hp with
  | nil => rfl
  | cons a hp ih =>
    simp only [List.foldr_cons]
    rw [Bool.xor_left_comm, ih, Bool.xor_left_comm]
  | swap a b R => simp only [List.foldr_cons,Bool.xor_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem product.pull (t : β → α) (L : List (α → Bool)) (p : Bool) :
    (product p L) ∘ t = product p (pull t L) := by
  funext x
  simp [product,Restriction.pull,List.foldr_map]

theorem sumTest.pull (t : β → α) (L : List (α → Bool)) (c : Bool) :
    (sumTest c L) ∘ t = sumTest c (pull t L) := by
  funext x
  simp [sumTest,Restriction.pull,Function.comp_def]

def signedFive (p : Bool) := product p quad :: quad

theorem as_five (p c : Bool) : sumTest c (signedFive p) = five 4 p c := by
  rw [← fifth_eq (.inr rfl)]
  have full : ordered.take 4 = ordered := rfl
  rw [full,← product.perm reorder]
  exact sumTest.perm (reorder.cons _) _

theorem quad_read {T : List (β → Bool)} (hl : T.length = 4) :
    ∃ t : β → Quad, pull t quad = T := by
  match T with
  | [w,x,y,z] => exact ⟨fun i => (w i,x i,y i,z i),rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

theorem quad_symm (p c : Bool) : Exchangeable (five 4 p c) quad := by
  rw [← as_five]
  apply Exchangeable.of_perm
  intro T hp
  obtain ⟨t, h⟩ := quad_read (hp.length_eq.symm.trans rfl)
  refine ⟨t,h,?_⟩
  rw [sumTest.pull]
  apply sumTest.perm
  have eq : pull t (signedFive p) = product p quad :: T := by
    change (product p quad ∘ t) :: pull t quad = _
    rw [product.pull,h,← product.perm hp]
  exact eq.symm ▸ hp.symm.cons _

theorem five_symm (p c : Bool) : Exchangeable (five 4 p c) (signedFive p) := by
  rw [← as_five]
  apply Exchangeable.of_perm
  intro T hp
  cases T with
  | nil => have := hp.length_eq; contradiction
  | cons a R =>
    have len : R.length = 4 := Nat.succ.inj hp.length_eq.symm
    obtain ⟨t,h⟩ := quad_read len
    have e : product p R = a := by
      have hh := product.perm hp p
      funext x
      have ho := congrFun hh x
      change xor p (xor (xor p _) _) = xor p (xor (a x) _) at ho
      simp only [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at ho
      unfold product
      exact bxor_false145 (by simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc] at *; exact ho.symm)
    have he : pull t (signedFive p) = a :: R := by
      change (product p quad ∘ t) :: pull t quad = _
      rw [product.pull,h,e]
    refine ⟨t, he, ?_⟩
    rw [sumTest.pull,he,← sumTest.perm hp]

end KnuthNet.Restriction
