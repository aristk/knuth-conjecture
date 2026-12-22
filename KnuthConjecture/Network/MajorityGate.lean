import KnuthConjecture.Network.MajorityTarget

set_option autoImplicit false

/-! # An AND pins both inputs on one level -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

variable {f g h m n : Fn} {b p q : Bool}

def Gate (f g h : Fn) := ∃ a b c, ∀ t, h t = c ↔ f t = a ∧ g t = b
def Full (f : Fn) := ∀ p, ∃ t, f t = p

theorem goal_full : Full goal := by
  intro p
  exact ⟨(false,p,true,false),by simp [level,major]⟩

theorem Near.full (hm : Near m) : Full m := by
  intro p
  obtain ⟨x,hx⟩ := hm.mixed false false p
  exact ⟨_,hx⟩

theorem Gate.swap (h : Gate f g m) : Gate g f m := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨b,a,c,fun t => (h t).trans and_comm⟩

theorem Gate.pins (h : Gate f g m) : ∃ p, Pinned m p f ∧ Pinned m p g := by
  obtain ⟨a,b,c,h⟩ := h
  exact ⟨c,⟨a,fun t e => ((h t).mp e).1⟩,⟨b,fun t e => ((h t).mp e).2⟩⟩

theorem Gate.collapse (h : Gate f g m) (full : Full m)
    (dep : Const g ∨ Const (add f g)) : Const (add m f) := by
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨u,hu⟩ := full c
  obtain ⟨ha,hb⟩ := (h u).mp hu
  have yes (t) (e : f t = a) : g t = b := by
    rcases dep with ⟨p,hp⟩|⟨p,hp⟩
    · exact (hp t).trans ((hp u).symm.trans hb)
    have eq := (hp t).trans (hp u).symm
    rw [add,add,e,ha,hb] at eq
    exact Bool.xor_right_inj.mp eq
  refine ⟨xor c a,?_⟩
  intro t
  by_cases e : f t = a
  · rw [add,(h t).mpr ⟨e,yes t e⟩,e]
  have no : m t ≠ c := fun eq => e ((h t).mp eq).1
  rw [add,Bool.eq_not_of_ne no,Bool.eq_not_of_ne e]
  simp

def Below (n f : Fn) := Lin f ∨ Lin (add f n)
def Above (n m f : Fn) := Below n f ∨ Lin (add f m)

theorem Below.linear (dn : Direct n b) (h : Below n f) : Lin (cut b f) := by
  rcases h with l|l
  · rw [l.cut_eq];exact l
  have := l.add dn.fixed.lin
  rw [← l.cut_eq b,cut_add] at this
  rwa [show add (add (cut b f) (cut b n)) (cut b n) = cut b f
    from funext fun _ => by simp [add]] at this

theorem Above.pinned (dn : Direct n b) (h : Above n m f) (e : Pinned goal p f) :
    Const f ∨ Lin (add f m) := by
  rcases h with (l|l)|l
  · exact .inl (l.pinned e)
  · exact (dn.not_pinned l e).elim
  exact .inr l

theorem Gate.final (dn : Direct n b) (h : Gate f g goal) (hg : Above n m g)
    (short : ∃ r, Literal r ∧ f = add m r) : Near m := by
  obtain ⟨r,l,rfl⟩ := short
  obtain ⟨p,hf,pin⟩ := h.pins
  refine ⟨r,l,h.collapse goal_full ?_⟩
  rcases hg.pinned dn pin with c|line
  · exact .inl c
  have eq : add (add m r) m = r := by
    funext t
    simp [add,Bool.xor_comm]
  have lf : Lin (add (add m r) m) := eq.symm ▸ l.lin
  have both := lf.add line
  rw [add_cancel] at both
  exact .inr (both.pinned (hf.add pin))

theorem Gate.middle (dn : Direct n b) (h : Gate f g m) (hf : Below n f)
    (hg : Below n g) (hm : Near m) : False := by
  obtain ⟨p,pf,pg⟩ := h.pins
  have dep : Const f ∨ Const g ∨ Const (add f g) := by
    rcases hf with l|l
    · exact .inl (hm.span l pf)
    rcases hg with k|k
    · exact .inr (.inl (hm.span k pg))
    have both := l.add k
    rw [add_cancel] at both
    exact .inr (.inr (hm.span both (pf.add pg)))
  have off (z : Fn) (c : Const (add m z)) (l : Lin (cut b z)) : False := by
    obtain ⟨a,ha⟩ := c
    have hc : Const (add (cut b m) (cut b z)) := ⟨a,fun t => ha (W t,b,B t,C t)⟩
    have eq := hc.lin.add l
    rw [show add (add (cut b m) (cut b z)) (cut b z) = cut b m
      from funext fun _ => by simp [add]] at eq
    exact hm.not_linear _ eq
  rcases dep with c|c
  · exact off _ (h.swap.collapse hm.full (.inl c)) (hg.linear dn)
  exact off _ (h.collapse hm.full c) (hf.linear dn)

#print axioms Gate.final
#print axioms Gate.middle

theorem Gate.moves (dn : Direct n b) (h : Gate f g goal)
    (hf : Above n m f) (hg : Above n m g) :
    m (false,false,true,false) ≠ m (false,true,true,false) := by
  intro e
  have eq {a p} (prop : Above n m a) (pin : Pinned goal p a) :
      a (false,false,true,false) = a (false,true,true,false) := by
    rcases prop.pinned dn pin with ⟨_,h⟩|l
    · exact (h _).trans (h _).symm
    have := l.still false false true true false
    rw [add,add,e] at this
    exact Bool.xor_left_inj.mp this
  obtain ⟨r,s,t,h⟩ := h
  have ef := eq (p := t) hf ⟨r,fun x e => ((h x).mp e).1⟩
  have eg := eq (p := t) hg ⟨s,fun x e => ((h x).mp e).2⟩
  have he := h (false,false,true,false)
  rw [ef,eg,← h] at he
  cases t <;> simp [level,major] at he

end KnuthNet.Restriction.Majority
