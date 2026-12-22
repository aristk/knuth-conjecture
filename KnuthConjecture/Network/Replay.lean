import KnuthConjecture.Network.TwoOpen

set_option autoImplicit false

/-! # Re-evaluating the program with designated outputs supplied -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {G H : Program} {U V : List Nat} {o c : Nat} {v u : Values} {x y : Bits} {T : Box}

def Unchanged (g : Box) (x y : Bits) : Prop :=
  x g.a = y g.a → x g.b = y g.b → x g.dst = y g.dst

theorem Chain.agree_refs (h : Chain U G o)
    (hi : ∀ i ∈ U, i ∈ refs G o → x i = y i)
    (hg : ∀ g ∈ G, Unchanged g x y) : x o = y o := by
  induction G generalizing U with
  | nil => exact hi _ h List.mem_cons_self
  | cons g G ih =>
    refine ih h.2.2.2 ?_ (fun _ hm => hg _ (List.mem_cons_of_mem _ hm))
    intro i he hr
    rcases List.mem_cons.mp he with rfl | he
    · exact hg _ List.mem_cons_self (hi _ h.1 List.mem_cons_self)
        (hi _ h.2.1 (List.mem_cons_of_mem _ List.mem_cons_self))
    exact hi _ he (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

theorem Chain.agree_before (h : Chain U G o) (hi : ∀ i ∈ U, x i = y i)
    (ht : ∀ t ∈ G, t ≠ g → Unchanged t x y) (hg : g ∈ G) :
    ∀ i, g.reads i → x i = y i := by
  induction G generalizing U with
  | nil => contradiction
  | cons t G ih =>
    by_cases e : g = t
    · subst t
      exact fun _ hx => hi _ (hx.mem h.1 h.2.1)
    refine ih h.2.2.2 ?_ (fun _ hu => ht _ (List.mem_cons_of_mem _ hu))
      ((List.mem_cons.mp hg).resolve_left e)
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ht _ List.mem_cons_self (Ne.symm e) (hi _ h.1) (hi _ h.2.1)
    exact hi _ hl

def Replay (g : Box) (D : Domain) (v u : Values) : Prop :=
  g.ok D u ∧ ∀ x, D x → Unchanged g (u x) (v x)

theorem Box.replay (hs : g.ok D v) (u : Values) :
    ∃ t, ∀ w : Values, wire w g.a = wire u g.a → wire w g.b = wire u g.b →
      wire w g.dst = t → Replay g D v w := by
  unfold Box.ok Op at hs
  split at hs
  · rename_i h
    obtain ⟨a,b,he⟩ := hs
    obtain ⟨c,hc⟩ := he.phase
    let t x := xor c (xor a (u x g.a) && xor b (u x g.b))
    refine ⟨t,fun w ea eb ed => ⟨?_,?_⟩⟩
    · rw [Box.ok,h,ea,eb,ed]
      exact ⟨a,b,Same.of_phase (b := c) (fun _ _ => rfl)⟩
    intro x hx a' b'
    change wire w g.dst x = wire v g.dst x
    rw [ed,hc _ hx]
    unfold t wire
    rw [← a',← b']
    rw [show u x g.a = w x g.a from congrFun ea.symm _,show u x g.b = w x g.b from congrFun eb.symm _]
  rename_i h
  obtain ⟨c,hc⟩ := hs.phase
  let t x := xor c (xor (u x g.a) (u x g.b))
  refine ⟨t,fun w ea eb ed => ⟨?_,?_⟩⟩
  · rw [Box.ok,Op,ite_eq_right h,ea,eb,ed]
    exact Same.of_phase (b := c) (fun _ _ => rfl)
  intro x hx a' b'
  change wire w g.dst x = wire v g.dst x
  rw [ed,hc _ hx]
  unfold t wire
  rw [← a',← b']
  rw [show u x g.a = w x g.a from congrFun ea.symm _,show u x g.b = w x g.b from congrFun eb.symm _]

theorem Chain.replay (h : Chain U G o) (hs : Sound D v G) (P : Box → Prop)
    (s : Box → Sig) (u : Values) :
    ∃ w, (∀ i ∈ U, wire w i = wire u i) ∧ (∀ g ∈ G, P g → wire w g.dst = s g) ∧
      ∀ g ∈ G, ¬P g → Replay g D v w := by
  induction G generalizing U u with
  | nil => exact ⟨u,fun _ _ => rfl,by simp,by simp⟩
  | cons g G ih =>
    classical
    obtain ⟨t,ht⟩ := Box.replay hs.head u
    let r : Sig := if P g then s g else t
    obtain ⟨w,keep,fix,act⟩ := ih h.2.2.2 hs.tail (extend u g.dst r)
    have old i (hi : i ∈ U) : wire w i = wire u i := by
      rw [keep _ (List.mem_cons_of_mem _ hi)]
      funext x
      simp [wire,extend,show i ≠ g.dst from fun e => h.2.2.1 (e ▸ hi)]
    have head : wire w g.dst = r := by
      rw [keep _ List.mem_cons_self];funext x;simp [wire,extend]
    refine ⟨w,old,?_,?_⟩
    · intro l hl p
      rcases List.mem_cons.mp hl with rfl | hl
      · exact head.trans (ite_eq_left p)
      exact fix _ hl p
    intro l hl p
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ht w (old _ h.1) (old _ h.2.1) (head.trans (ite_eq_right p))
    exact act _ hl p

#print axioms Chain.replay
end KnuthNet
