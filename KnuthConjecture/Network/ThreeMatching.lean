import KnuthConjecture.Network.SiblingSearch
import KnuthConjecture.Network.ThreeGroups

set_option autoImplicit false

/-! # A matching on the read basis -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j u v r s : Nat} {B : List Nat}

def triple (σ : State145) (u i j : Nat) := parityOver [u,i,j] (signBit σ σ.x0)

theorem PairAt.relates (h : PairAt σ (input11 u) i j) (hi : Inst37 σ) (hu : u ∈ σ.Re) :
    Relates σ [u,i,j] := by
  obtain ⟨p,hp,ho⟩ := hi.normal.nonzero u (hi.normal.realSub _ hu)
  have he := h.ne hp ho
  refine ⟨by simp [(h.primary_ne hi).symm, (h.swap.primary_ne hi).symm, he], ?_, ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact hu
    · exact h.left
    · exact h.right
  intro t ht
  simp [parityOver, h.sum t ht, input11]

theorem FreeOn.pair_unique (h : FreeOn σ B) (hi : Inst37 σ) (hu : u ∈ σ.Re)
    (h1 : PairAt σ (input11 u) i j) (h2 : PairAt σ (input11 u) r s)
    (ha : i ∈ B) (hb : j ∈ B) (hc : r ∈ B) (hd : s ∈ B) :
    (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
  obtain ⟨p,hp,ho⟩ := hi.normal.nonzero u (hi.normal.realSub _ hu)
  by_cases e : i = r
  · subst r
    exact .inl ⟨rfl, h1.unique hi h2⟩
  by_cases e' : i = s
  · subst s
    exact .inr ⟨rfl, h1.unique hi h2.swap⟩
  obtain ⟨z,hz,hz'⟩ := h.unit i
  have hh := (h1.dir (coordinateEvaluation_boolLinear _) hz).trans
    (h2.dir (coordinateEvaluation_boolLinear _) hz).symm
  simp [hz' _ ha, hz' _ hb, hz' _ hc, hz' _ hd, unitDir, Ne.symm e, Ne.symm e', (h1.ne hp ho).symm] at hh

theorem triple_phase (σ : State145) (u i j : Nat) (b : Bool) :
    parityOver [u,i,j] (oriented σ b σ.x0) = xor b (triple σ u i j) :=
  Seven.product_phase σ u i j b

end KnuthChart

namespace KnuthNet.Three

open KnuthMatrix KnuthChart TableSearch

variable {σ : State145} {n : Net} {a f : Nat → Nat} {G : Program} {o t i j u x y : Nat}
  {b c : Bool} {v : Values} {T L B : List Nat}

/-- The two primary identifiers assigned to a pair of signs are
    used only at their common gate. -/
def Together (X : List Nat) (a : Nat → Nat) (G : Program) (o i j : Nat) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, a p = i → a q = j → Siblings G o p q

theorem Together.swap {X : List Nat} (h : Together X a G o i j) : Together X a G o j i :=
  fun p hp q hq e e' => (h q hq p hp e' e).swap

structure Reading (σ : State145) (n : Net) (a : Nat → Nat) (G : Program) (v : Values)
    (o : Nat) : Prop where
  inst : Inst37 σ
  free : FreeOn σ (n.X.map a)
  real : ∀ i ∈ n.X.map a, i ∈ σ.Re
  active : Active σ.Dom (target σ) n.X G v o
  length : G.length ≤ n.X.length
  value : ∀ i ∈ n.X, Same σ.Dom (wire v i) (coord (a i))

theorem Reading.check (h : Reading σ n a G v o) (hc : Oriented σ b c)
    (hp : L.Perm (σ.Re.map f)) (hb : T.Perm ((n.X.map a).map f))
    (hr : ∀ k, k < 2048 → ∀ w, σ.Dom w →
      (∀ j ∈ n.X.map a, oriented σ b w j = (f j).testBit k) →
      ∀ j ∈ σ.Re, oriented σ b w j = (f j).testBit k)
    (hne : i ≠ j) (hi : f i = x) (hj : f j = y) (hd : n.X.length = t) :
    possible (goal c L) t T = true ∧
      (avoid (goal c L) x y t T = false → Together n.X a G o i j) := by
  obtain ⟨e, he⟩ := hc.table (inst11_of_inst37 h.inst) f hp (by
    intro k hk
    obtain ⟨w, hw, hw'⟩ := h.free.oriented b (fun j => (f j).testBit k)
    exact ⟨w, hw, hr k hk w hw hw'⟩)
  have hs : Displays e v n.X (f ∘ a) := fun i hi' =>
    (he _ (h.real _ (List.mem_map.mpr ⟨_,hi',rfl⟩))).same (h.value _ hi')
  rw [List.map_map] at hb
  have hl := Nat.le_trans h.length (Nat.le_of_eq hd)
  refine ⟨adequate e t h.active hs hl hb, ?_⟩
  intro ho p hp q hq h1 h2
  apply Classical.byContradiction
  intro hn
  have hh := h.active.avoid_ok hs hl hb hp hq
    (show p ≠ q from fun e => hne (h1.symm.trans ((congrArg _ e).trans h2))) hn
  rw [Function.comp_apply, Function.comp_apply, h1,h2,hi,hj,ho] at hh
  contradiction

theorem code_pair {k : Nat} {w : Bits} (hr : Relates σ [u,i,j]) (hw : σ.Dom w)
    (hk : k < 2048) (hs : ∀ l ∈ B, oriented σ b w l = (f l).testBit k)
    (hi : i ∈ B) (hj : j ∈ B)
    (he : f u = neg (xor b (triple σ u i j)) (f i ^^^ f j)) :
    oriented σ b w u = (f u).testBit k := by
  rw [he, neg_bit _ _ _ hk, Nat.testBit_xor, hr.value b hw, triple_phase]
  simp [parityOver, hs _ hi, hs _ hj]

#print axioms Reading.check

end KnuthNet.Three
