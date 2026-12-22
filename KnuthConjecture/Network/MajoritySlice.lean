import KnuthConjecture.Network.QuartetDouble

set_option autoImplicit false

/-! # Affine forms on the slice where the two controls agree -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

abbrev Fn := Quad → Bool

def goal (t : Quad) := xor (W t) (major (A t) (B t) (C t))
def add (f g : Fn) (t : Quad) := xor (f t) (g t)
def bit (a : Bool) : Fn := fun _ => a
def Const (f : Fn) := ∃ c, ∀ t, f t = c
def Lin (f : Fn) := ∃ a b c : Bool → Bool, ∀ u x y z,
  f (u,x,y,z) = xor (a u) (xor (b y) (c z))
def Literal (f : Fn) := ∃ p r, (r = W ∨ r = B ∨ r = C ∨ r = bit false) ∧ f = add (bit p) r
def cut (b : Bool) (f : Fn) (t : Quad) := f (W t,b,B t,C t)
def Pinned (f : Fn) (p : Bool) (g : Fn) := ∃ c, ∀ t, f t = p → g t = c

variable {f g h m n : Fn} {b p q : Bool}

theorem bit_lin (b) : Lin (bit b) :=
  ⟨fun _ => b,fun _ => false,fun _ => false,fun _ _ _ _ => by simp [bit]⟩

theorem Const.lin (h : Const f) : Lin f := by
  obtain ⟨p,hp⟩ := h
  rw [show f = bit p from funext hp]
  exact bit_lin _

theorem Lin.add (hf : Lin f) (hg : Lin g) : Lin (add f g) := by
  obtain ⟨a,b,c,he⟩ := hf
  obtain ⟨d,e,k,hg⟩ := hg
  refine ⟨fun u => xor (a u) (d u),fun y => xor (b y) (e y),fun z => xor (c z) (k z),?_⟩
  intro u x y z
  rw [Majority.add,he,hg]
  simp only [Bool.xor_left_comm,Bool.xor_comm]

theorem Literal.lin (hf : Literal f) : Lin f := by
  obtain ⟨p,r,hr,rfl⟩ := hf
  apply (bit_lin _).add
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨id,fun _ => false,fun _ => false,fun u _ _ _ => by simp [W]⟩
  · exact ⟨fun _ => false,id,fun _ => false,fun _ _ y _ => by simp [B,Y]⟩
  · exact ⟨fun _ => false,fun _ => false,id,fun _ _ _ z => by simp [C,Z]⟩
  exact bit_lin _

theorem Lin.still (hf : Lin f) (u x x' y z) : f (u,x,y,z) = f (u,x',y,z) := by
  obtain ⟨a,b,c,e⟩ := hf
  rw [e,e]

theorem Lin.cut_eq (hf : Lin f) (b) : cut b f = f := by
  funext t
  exact hf.still (W t) b (A t) (B t) (C t)

theorem cut_add (b f g) : cut b (add f g) = add (cut b f) (cut b g) := rfl

theorem add_cancel (f g h) : add (add f h) (add g h) = add f g := by
  funext x
  simp [add,Bool.xor_left_comm,Bool.xor_comm]

theorem add_comm (f g) : add f g = add g f := funext fun _ => Bool.xor_comm _ _

theorem Pinned.add (a : Pinned f p g) (b : Pinned f p h) : Pinned f p (add g h) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨xor u v,fun t ht => by rw [Majority.add,hu t ht,hv t ht]⟩

theorem level (u x y z) : goal (u,x,y,z) = xor u (major x y z) := rfl

theorem mixed (u x z) : goal (u,x,!z,z) = xor u x := by
  rw [level]
  cases z <;> simp [major]

theorem same (u x z) : goal (u,x,z,z) = xor u z := by
  rw [level]
  cases z <;> simp [major]

end KnuthNet.Restriction.Majority
