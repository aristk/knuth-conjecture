import KnuthConjecture.Network.EditSpare

set_option autoImplicit false

/-! # The derivative of the independent bit along an XOR -/

namespace KnuthNet.Restriction.Edit

variable {β : Type} {L : List (Twin (Bool × β))} {E : Marks (Bool × β)}
    {a b c d f : Twin (Bool × β)} {n : Nat} {s : Bit (Bool × β)}

def Flat (a : Twin (Bool × β)) :=
  ∀ x, a.1 (true,x) = a.1 (false,x) ∧ a.2 (true,x) = a.2 (false,x)

def Flips (s : Bit (Bool × β)) := ∀ x, s (true,x) ≠ s (false,x)

def Slope (s : Bit (Bool × β)) := ∃ p, ∀ x, s (true,x) = xor p (s (false,x))

def reset (s : Bit (Bool × β)) (x : β) := (s (false,x),x)

theorem Flips.eval (h : Flips s) (x : Bool × β) : s x = xor x.1 (s (false,x.2)) := by
  rcases x with ⟨_|_,t⟩
  · exact (Bool.false_xor _).symm
  exact (Bool.eq_not_of_ne (h t)).trans (Bool.true_xor _).symm

theorem Flips.reset (h : Flips s) (x : β) : s (Edit.reset s x) = false :=
  (h.eval _).trans (Bool.xor_self _)

theorem Flat.reset (h : Flat a) (s : Bit (Bool × β)) (t : β) :
    a.1 (Edit.reset s t) = a.1 (false,t) := by
  unfold Edit.reset
  cases s (false,t)
  · rfl
  exact (h t).1

theorem firstOn_reset (h : ∀ a ∈ L, Flat a) (s t : Bit (Bool × β)) :
    firstOn (reset s) L = firstOn (reset t) L := by
  apply List.map_congr_left
  intro a m
  funext x
  exact ((h a m).reset s x).trans ((h a m).reset t x).symm

theorem From.flat (h : From E L d) (all : ∀ a ∈ L, Flat a) : Flat d := by
  obtain ⟨a,m,b,l,g⟩ := h
  obtain ⟨q,e⟩ := g.base
  obtain ⟨r,k⟩ := g.alt
  intro x
  constructor
  · rw [e,e,(all _ m x).1,(all _ l x).1]
  rw [k,k,(all _ m x).2,(all _ l x).2]

theorem Slope.map (h : Slope s) (u : Bool → Bool) : Slope (u ∘ s) := by
  obtain ⟨p,hp⟩ := h
  rcases unary_phase u with ⟨r,hr⟩|⟨r,hr⟩
  · exact ⟨false,fun x => by simp [hr]⟩
  exact ⟨p,fun x => by simp only [Function.comp_apply,hr,hp,Bool.xor_left_comm r p]⟩

theorem Gate.slope (g : Gate E c b d) (fb : Flat b) (hd : Flips d.1) (sc : Slope c.2)
    (diff : ∀ u : Bool → Bool, ¬∀ x, d.1 x = u (c.1 x)) :
    Slope d.2 ∧ ∃ u : Bool → Bool, ∀ x, d.1 x = xor (u (b.1 x)) (c.1 x) := by
  obtain ⟨q,e,alt⟩ := g.normal
  have vary (j : Bool) : ∃ t, b.1 (false,t) = j := by
    apply Classical.byContradiction
    intro no
    apply diff (fun x => q x (!j))
    rintro ⟨i,t⟩
    have eq := Bool.eq_not_of_ne (show b.1 (false,t) ≠ j from fun he => no ⟨t,he⟩)
    cases i <;> rw [e] <;> simp only [(fb t).1,eq]
  have first (j : Bool) : q false j ≠ q true j := by
    obtain ⟨t,ht⟩ := vary j
    have ne := hd t
    rw [e,e,(fb t).1,ht] at ne
    exact transmits (u := fun x => q x j) ne
  have second : q false false ≠ q false true := by
    intro eq
    apply diff (xor (q false false))
    intro x
    rw [e,phase (u := fun i => q i (b.1 x)) (first _) (c.1 x)]
    cases b.1 x <;> simp [eq]
  obtain ⟨u,v,_,_,op⟩ := alt ⟨⟨_,first false⟩,⟨_,second⟩⟩
  constructor
  · obtain ⟨p,hp⟩ := sc.map u
    refine ⟨p,fun x => ?_⟩
    simp only [Function.comp_apply] at hp
    rw [op,op,(fb x).2,hp]
    generalize v (b.2 (false,x)) = j
    have ch := phase (u := fun i => q i j) (first j)
    rw [ch (xor p _),ch (u _),Bool.xor_left_comm (q false j) p]
  exact ⟨q false,fun x => (e x).trans (phase (u := fun i => q i (b.1 x))
    (first _) (c.1 x))⟩

end KnuthNet.Restriction.Edit
