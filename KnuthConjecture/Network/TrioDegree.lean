import KnuthConjecture.Network.PrefixCost

set_option autoImplicit false

/-! # Degree under changes of unary maps

Affine signals remain affine under changes at a port. Combining two
such signals gives degree at most two, regardless of the binary
operation. A single accepting or rejecting point has larger degree. -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

variable {a b f : Bit Trio} {q : Bool → Bool → Bool}

def shift (z x : Trio) : Trio := (xor (X z) (X x),xor (Y z) (Y x),xor (Z z) (Z x))

def diff (z : Trio) (f : Bit Trio) : Bit Trio := fun x => xor (f (shift z x)) (f x)

def Linear (f : Bit Trio) : Prop := ∀ z, ∃ d, ∀ x, f (shift z x) = xor d (f x)

def Quadratic (f : Bit Trio) : Prop := ∀ z, Linear (diff z f)

theorem Linear.const (b : Bool) : Linear (fun _ => b) :=
  fun _ => ⟨false,fun _ => (Bool.false_xor _).symm⟩

theorem Linear.input (ha : a ∈ trio) : Linear a := by
  intro z
  refine ⟨a z,fun x => ?_⟩
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> rfl

theorem Linear.add (ha : Linear a) (hb : Linear b) : Linear (pair xor a b) := by
  intro z
  obtain ⟨u,hu⟩ := ha z
  obtain ⟨v,hv⟩ := hb z
  refine ⟨xor u v,fun x => ?_⟩
  simp only [pair,hu,hv]
  exact xor_exchange _ _ _ _

theorem Linear.map (h : Linear a) (u : Bool → Bool) : Linear (u ∘ a) := by
  rcases unary_phase u with ⟨p,hp⟩ | ⟨p,hp⟩
  · rw [show u = fun _ => p from funext hp]
    exact .const _
  rw [show u = xor p from funext hp]
  exact (Linear.const p).add h

theorem Linear.quadratic (h : Linear a) : Quadratic a := by
  intro z
  obtain ⟨d,e⟩ := h z
  rw [show diff z a = fun _ => d by funext t; simp [diff,e]]
  exact .const _

theorem Quadratic.add (ha : Quadratic a) (hb : Quadratic b) :
    Quadratic (pair xor a b) := by
  intro z
  rw [show diff z (pair xor a b) = pair xor (diff z a) (diff z b) from
    funext fun _ => xor_exchange _ _ _ _]
  exact (ha z).add (hb z)

theorem Quadratic.map (h : Quadratic a) (u : Bool → Bool) : Quadratic (u ∘ a) := by
  rcases unary_phase u with ⟨p,hp⟩ | ⟨p,hp⟩
  · rw [show u = fun _ => p from funext hp]
    exact (Linear.const p).quadratic
  rw [show u = xor p from funext hp]
  exact (Linear.const p).quadratic.add h

theorem Linear.mul (ha : Linear a) (hb : Linear b) : Quadratic (pair (· && ·) a b) := by
  intro z
  obtain ⟨u,hu⟩ := ha z
  obtain ⟨v,hv⟩ := hb z
  have eq : diff z (pair (· && ·) a b) =
      pair xor ((fun i => u && i) ∘ b ∘ shift z) ((fun i => i && v) ∘ a) := by
    funext x
    simp only [diff,pair,Function.comp_apply,hu,hv,Bool.and_xor_distrib_right,
      Bool.and_xor_distrib_left,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    rw [Bool.xor_comm (a x && v)]
  rw [eq,show b ∘ shift z = xor v ∘ b from funext hv]
  exact ((hb.map _).map _).add (ha.map _)

theorem Linear.binary (ha : Linear a) (hb : Linear b) (q : Bool → Bool → Bool) :
    Quadratic (pair q a b) := by
  rcases binary_shape q with ⟨r,h⟩|⟨r,h⟩|⟨p,h⟩|⟨i,j,p,h⟩
  · rw [show pair q a b = r ∘ a from funext fun _ => h _ _]
    exact (ha.map r).quadratic
  · rw [show pair q a b = r ∘ b from funext fun _ => h _ _]
    exact (hb.map r).quadratic
  · rw [show pair q a b = xor p ∘ pair xor a b from funext fun _ => h _ _]
    exact ((ha.add hb).map _).quadratic
  rw [show pair q a b = xor p ∘ pair (· && ·) (xor i ∘ a) (xor j ∘ b)
    from funext fun _ => h _ _]
  exact ((ha.map _).mul (hb.map _)).map _

def disj (t : Trio) := X t || Y t || Z t

theorem not_disj : ¬ Quadratic disj := by
  intro h
  obtain ⟨p,hp⟩ := h (true,false,false) (false,true,false)
  have e : false = xor p true := hp (false,false,false)
  have d : false = xor p false := hp (false,false,true)
  rw [Bool.xor_false] at d
  rw [← d] at e
  contradiction

#print axioms not_disj

end KnuthNet.Restriction.Edit
