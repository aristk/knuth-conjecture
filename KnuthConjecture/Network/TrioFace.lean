import KnuthConjecture.Network.TrioDegree

set_option autoImplicit false

/-! # Odd parity on every coordinate face

Every two-dimensional face of majority has odd weight. Adding a
literal preserves this condition. Thus if a primary enters the last
gate, the other operand must still have odd weight on every face.
In particular it cannot be computed by two gates. -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

abbrev TB := Bit Trio

def square (u : Bool → Bool → Bool) :=
  xor (xor (u false false) (u false true)) (xor (u true false) (u true true))

def Full (f : TB) : Prop :=
  ∀ a ∈ trio, ∀ b, ∃ t : Bool → Bool → Trio, (∀ i j, a (t i j) = b) ∧
    (∀ x ∈ trio, ∀ u : Bool → Bool, square (fun i j => u (x (t i j))) = false) ∧
    square (fun i j => f (t i j)) = true

variable {a b d f : TB}

def maj := apply3 major

theorem full_maj : Full maj := by
  intro a ha b
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · refine ⟨fun i j => (b,i,j),fun _ _ => rfl,?_,by cases b <;> rfl⟩
    intro x hx u
    simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [square,X,Y,Z]
  · refine ⟨fun i j => (i,b,j),fun _ _ => rfl,?_,by cases b <;> rfl⟩
    intro x hx u
    simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [square,X,Y,Z]
  refine ⟨fun i j => (i,j,b),fun _ _ => rfl,?_,by cases b <;> rfl⟩
  intro x hx u
  simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> simp [square,X,Y,Z]

theorem square.add (u v : Bool → Bool → Bool) :
    square (fun x y => xor (u x y) (v x y)) = xor (square u) (square v) := by
  unfold square
  rw [xor_exchange (u false false), xor_exchange (u true false)]
  exact xor_exchange _ _ _ _

theorem Full.add (h : Full f) (ha : a ∈ trio) (u : Bool → Bool) :
    Full (pair xor (u ∘ a) f) := by
  intro i hi b
  obtain ⟨t,fix,flat,e⟩ := h i hi b
  refine ⟨t,fix,flat,?_⟩
  exact (square.add (fun i j => u (a (t i j))) (fun i j => f (t i j))).trans
    (by rw [flat _ ha u,e];rfl)

theorem Full.phase (h : Full f) (p : Bool) : Full (xor p ∘ f) :=
  h.add (a := X) List.mem_cons_self (fun _ => p)

theorem Full.block (h : Full f) (ha : a ∈ trio) (hb : b ∈ trio)
    (w : Bool) (u : Bool → Bool) (eq : ∀ t, a t = w → f t = u (b t)) : False := by
  obtain ⟨t,hc,flat,e⟩ := h a ha w
  have k := flat b hb u
  rw [show (fun i j => f (t i j)) = (fun i j => u (b (t i j))) from
    funext fun _ => funext fun _ => eq _ (hc _ _)] at e
  exact Bool.false_ne_true (k.symm.trans e)

theorem Full.transmit (h : Full f) (ha : a ∈ trio)
    {q : Bool → Bool → Bool} (eq : ∀ t, f t = q (a t) (b t)) (w : Bool) :
    q w false ≠ q w true := by
  intro he
  apply h.block ha ha w (fun _ => q w false)
  intro t ht
  rw [eq,ht]
  cases b t
  · rfl
  exact he.symm

theorem Full.remove (h : Full f) (ha : a ∈ trio)
    (q : Bool → Bool → Bool) (eq : ∀ t, f t = q (a t) (b t)) : Full b := by
  let u := fun x => q x false
  have val : b = pair xor (u ∘ a) f := by
    funext t
    rw [pair,Function.comp_apply,eq,Edit.phase (h.transmit ha eq (a t)) (b t)]
    unfold u
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  rw [val]
  exact h.add ha u

theorem Full.no_pair (h : Full f) (ha : a ∈ trio) (hb : b ∈ trio)
    (q : Bool → Bool → Bool) (eq : ∀ t, f t = q (a t) (b t)) : False :=
  h.block ha hb false (q false) fun t ht => by rw [eq,ht]

theorem Full.no_one (h : Full f) (ha : a ∈ trio) (u : Bool → Bool)
    (eq : ∀ t, f t = u (a t)) : False :=
  h.no_pair ha ha (fun i _ => u i) eq

#print axioms full_maj

end KnuthNet.Restriction.Edit
