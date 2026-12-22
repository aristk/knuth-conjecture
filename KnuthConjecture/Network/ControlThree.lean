import KnuthConjecture.Network.ThreeInputs

set_option autoImplicit false

/-! # Weight one on three independent bits -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

def single (x y z : Bool) := decide (x.toNat + y.toNat + z.toNat = 1)

theorem single.swap (x y z : Bool) : single x y z = single y x z := by
  simp [single,Nat.add_comm]

theorem single.last (x y z : Bool) : single x y z = single x z y := by
  unfold single
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm y.toNat]

theorem single_price : Lower (apply3 single) trio 4 := by
  apply by_change (L := trio) (by decide)
  · intro a b R hp
    obtain ⟨c, t, rfl, _, hb, hc, hf⟩ := symmetric_three single.swap single.last hp
    intro w
    refine ⟨t (false,w,false), t (true,w,false), congrFun hb _, congrFun hb _, ?_, ?_⟩
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact (congrFun hc (false,w,false)).trans (congrFun hc (true,w,false)).symm
    change (apply3 single ∘ t) _ ≠ (apply3 single ∘ t) _
    rw [hf]
    cases w
    · exact Bool.false_ne_true
    exact Ne.symm Bool.false_ne_true
  intro a b R hp
  obtain ⟨c, t, rfl, ha, hb, hc, hf⟩ := symmetric_three single.swap single.last hp
  let u := fun x : Trio => (xor (X x) (Y x), Y x, Z x)
  have cost : Lower (apply3 (fun t x z => single (xor t x) x z)) trio 3 := by
    apply three_rows
    · exact ⟨(false,false),(true,false),(false,true),
        ne_at false Bool.false_ne_true,ne_at true (Ne.symm Bool.false_ne_true),
        ne_at false (Ne.symm Bool.false_ne_true)⟩
    · exact ⟨(false,false),(false,true),(true,false),
        ne_at false Bool.false_ne_true,ne_at true Bool.false_ne_true,
        ne_at true Bool.false_ne_true⟩
    exact ⟨(false,false),(false,true),(true,true),
      ne_at false Bool.false_ne_true,ne_at true (Ne.symm Bool.false_ne_true),
      ne_at false (Ne.symm Bool.false_ne_true)⟩
  apply Lower.sample (t ∘ u) cost
  · have eq : pair xor a b ∘ t = pair xor X Y := by
      change pair xor (a ∘ t) (b ∘ t) = _
      rw [ha, hb]
    have cancel : pair xor X Y ∘ u = X := by
      funext x
      simp [Function.comp, pair, X, Y, u]
    change trio.Perm [(pair xor a b ∘ t) ∘ u, (b ∘ t) ∘ u, (c ∘ t) ∘ u]
    rw [eq, hb, hc, cancel]
    exact .rfl
  refine ⟨false, fun x => ?_⟩
  change (apply3 single ∘ t) (u x) = _
  rw [hf, Bool.false_xor]
  rfl

#print axioms single_price

end KnuthNet.Restriction
