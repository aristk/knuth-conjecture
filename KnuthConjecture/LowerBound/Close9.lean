import KnuthConjecture.LowerBound.Class9
import KnuthConjecture.LowerBound.Meet9
import KnuthConjecture.LowerBound.Price9
import KnuthConjecture.LowerBound.Reverse9
import KnuthConjecture.LowerBound.Strong9

set_option autoImplicit false
namespace C9
variable {σ : State145} {m d e i j k l p q : Nat} {a b c : Bool}

theorem Fork.oneShared9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j)) :
    2 ≤ ports145 σ.c (.inp i) ∨ 2 ≤ ports145 σ.c (.inp j) := by
  have pi := one_le_ports145 (List.getElem_mem f.dl) pd.read
  have pj := one_le_ports145 (List.getElem_mem f.dl) pd.swap.read
  apply Classical.byContradiction
  intro no
  apply f.noReversal9 h
  right
  rcases pd with ⟨l,r⟩ | ⟨r,l⟩ <;> rw [l,r] <;> omega

theorem Fork.shape9 (f : Fork σ m d e a b c) (h : Min11 σ) :
    (∃ i j, Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j) ∧
      (2 ≤ ports145 σ.c (.inp i) ∨ 2 ≤ ports145 σ.c (.inp j))) ∨
    (∃ p q, Pair9 (σ.c[d]'f.dl) (.gate p) (.gate q) ∧ q < p ∧
      2 ≤ ports145 σ.c (.gate p) ∧ 2 ≤ ports145 σ.c (.gate q)) ∨
    (∃ u w, Pair9 (σ.c[d]'f.dl) (.gate u) w ∧ ports145 σ.c (.gate u) = 1) := by
  rcases f.splitPred h with ⟨i,j,pd⟩ | ⟨p,z,pd,ok⟩
  · exact .inl ⟨i,j,pd,f.oneShared9 h pd⟩
  by_cases hp : ports145 σ.c (.gate p) = 1
  · exact .inr (.inr ⟨_,_,pd,hp⟩)
  have hp' : 2 ≤ ports145 σ.c (.gate p) := by
    have := one_le_ports145 (List.getElem_mem f.dl) pd.read
    omega
  cases z with
  | gate q =>
    by_cases hq : ports145 σ.c (.gate q) = 1
    · exact .inr (.inr ⟨_,_,pd.swap,hq⟩)
    have := one_le_ports145 (List.getElem_mem f.dl) pd.swap.read
    exact .inr (.inl ⟨_,_,pd,ok,hp',by omega⟩)
  | inp i => exact (f.noReversal9 h (.inl (h.mixed9 f.dl (f.lin h) pd hp'))).elim
  | const v =>
    obtain ⟨l,r⟩ := (h.operands f.dl).1 v
    exact (pd.swap.read.elim l r).elim

abbrev Vars9 := ∀ {σ : State145} {m d e i j : Nat} {a b c : Bool},
  ∀ f : Fork σ m d e a b c, Min11 σ → Base9 σ d a →
    Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j) →
    ¬ Reads (σ.c[e]'f.swap.dl) (.inp i) → ¬ Reads (σ.c[e]'f.swap.dl) (.inp j) →
    ((2 ≤ ports145 σ.c (.inp i) ∧ 2 ≤ ports145 σ.c (.inp j)) ∨
      ((2 ≤ ports145 σ.c (.inp i) ∨ 2 ≤ ports145 σ.c (.inp j)) ∧
        ∃ k, Reads (σ.c[e]'f.swap.dl) (.inp k) ∧ ports145 σ.c (.inp k) = 1)) → False

theorem Fork.separate9 (f : Fork σ m d e a b c) (h : Min11 σ) (iso : Iso9)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j))
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.inp k) (.inp l)) :
    ¬ Reads (σ.c[e]'f.swap.dl) (.inp i) := by
  intro read
  obtain ⟨u,pu⟩ : ∃ u, Pair9 (σ.c[e]'f.swap.dl) (.inp i) (.inp u) := by
    have eq : i = k ∨ i = l := by
      rcases pe with ⟨s,t⟩ | ⟨t,s⟩ <;> unfold Reads at read <;> rw [s,t] at read <;>
        simp only [Wire.inp.injEq] at read <;> omega
    rcases eq with rfl | rfl
    · exact ⟨_,pe⟩
    · exact ⟨_,pe.swap⟩
  exact f.meet9 h iso pd pu (.inl ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩) (.inl ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)

theorem Fork.input9 (f : Fork σ m d e a b c)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j)) :
    (2 ≤ ports145 σ.c (.inp i) ∧ 2 ≤ ports145 σ.c (.inp j)) ∨
      ∃ k, Reads (σ.c[d]'f.dl) (.inp k) ∧ ports145 σ.c (.inp k) = 1 := by
  by_cases pi : ports145 σ.c (.inp i) = 1
  · exact .inr ⟨_,pd.read,pi⟩
  by_cases pj : ports145 σ.c (.inp j) = 1
  · exact .inr ⟨_,pd.swap.read,pj⟩
  have := one_le_ports145 (List.getElem_mem f.dl) pd.read
  have := one_le_ports145 (List.getElem_mem f.dl) pd.swap.read
  exact .inl (by omega)

theorem Fork.inGate9 (f : Fork σ m d e a b c) (h : Min11 σ) (base : Base9 σ d a)
    (vars : Vars9)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j))
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate p) (.gate q))
    (hp : 2 ≤ ports145 σ.c (.gate p)) (hq : 2 ≤ ports145 σ.c (.gate q)) : False := by
  rcases f.input9 pd with many | one
  · have no (u : Nat) : ¬ Reads (σ.c[e]'f.swap.dl) (.inp u) := by
      rcases pe with ⟨l,r⟩ | ⟨r,l⟩ <;> simp [Reads,l,r]
    exact vars f h base pd (no _) (no _) (.inl many)
  · exact f.swap.strong9 h pe hp hq (fun rev => f.swap.noReversal9 h (.inl rev)) (.inr one)

theorem Fork.close9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (base : ∀ {σ : State145} {m d e : Nat} {a b c : Bool}, Fork σ m d e a b c → Min11 σ → Base9 σ d a)
    (triple : ∀ {σ : State145} {m d e u : Nat} {a b c : Bool} {w : Wire},
      ∀ f : Fork σ m d e a b c, Min11 σ → Pair9 (σ.c[e]'f.swap.dl) (.gate u) w →
        ports145 σ.c (.gate u) = 1 → False)
    (vars : Vars9) : False := by
  have iso : Iso9 := by
    intro σ m d e a b c h f
    exact f.iso9 h (base f h)
  rcases f.shape9 h with ⟨i,j,pd,shared⟩ | ⟨p,q,pd,qp,hp,hq⟩ | ⟨u,w,pd,one⟩
  · rcases f.swap.shape9 h with ⟨k,l,pe,shared'⟩ | ⟨p,q,pe,_,hp,hq⟩ | ⟨u,w,pe,one⟩
    · have vd := vars f h (base f h) pd (f.separate9 h iso pd pe) (f.separate9 h iso pd.swap pe)
      rcases f.swap.input9 pe with many | one
      · exact vars f.swap h (base f.swap h) pe (f.swap.separate9 h iso pe pd)
          (f.swap.separate9 h iso pe.swap pd) (.inl many)
      · exact vd (.inr ⟨shared,one⟩)
    · exact f.inGate9 h (base f h) vars pd pe hp hq
    · exact triple f h pe one
  · rcases f.swap.shape9 h with ⟨i,j,pe,_⟩ | ⟨u,v,pe,vu,hu,hv⟩ | ⟨u,w,pe,one⟩
    · exact f.swap.inGate9 h (base f.swap h) vars pe pd hp hq
    · by_cases eq : p = u
      · subst u
        exact f.meet9 h iso pd pe (.inr ⟨⟨_,rfl⟩,hq⟩) (.inr ⟨⟨_,rfl⟩,hv⟩)
      by_cases lt : p < u
      · exact f.strong9 h pd hp hq (fun r => f.noReversal9 h (.inl r))
          (.inl ⟨_,pe.read,lt,by omega,hu⟩)
      · exact f.swap.strong9 h pe hu hv (fun r => f.swap.noReversal9 h (.inl r))
          (.inl ⟨_,pd.read,by omega,by omega,hp⟩)
    · exact triple f h pe one
  · exact triple f.swap h pd one

end C9
