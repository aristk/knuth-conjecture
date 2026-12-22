import KnuthConjecture.Network.HardFace

set_option autoImplicit false

/-! # A circuit with one extra read must have a blocking assignment -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {α : Type} {L R T : List (α → Bool)} {a b c d f : α → Bool}

/-- Given any nonempty set of up to three named inputs, flipping just that
set changes the answer somewhere. -/
def Moves (f : α → Bool) (L : List (α → Bool)) :=
  ∀ T R, L.Perm (T ++ R) → 1 ≤ T.length → T.length ≤ 3 →
    ∃ x y, (∀ a ∈ T, a x ≠ a y) ∧ (∀ b ∈ R, b x = b y) ∧ f x ≠ f y

def Exposes (f : α → Bool) (L : List (α → Bool)) :=
  ∀ a b R, L.Perm (a :: b :: R) → Exposed f b R

theorem Moves.essential (h : Moves f L) : Essential f L := by
  intro a R hp det
  obtain ⟨x,y,_,rest,ne⟩ := h [a] R hp (by simp) (by simp)
  exact ne (det x y rest)

theorem xor_kept {x y u v : Bool} (ne : x ≠ y) (nn : u ≠ v) : xor x u = xor y v := by
  rw [Bool.eq_not_of_ne ne,Bool.eq_not_of_ne nn];simp

theorem xor_ne_left {x y u v : Bool} (ne : x ≠ y) (eq : u = v) : xor x u ≠ xor y v :=
  fun e => ne (Bool.xor_left_inj.mp (eq ▸ e))

theorem reject {k} (ex : Exposed f b R)
    (test : ¬Restriction.Determines f (pair xor a b :: R)) : Join f a b R k := by
  intro q hq det
  rcases hq with rfl|⟨u,v,rfl⟩
  · exact (test det).elim
  obtain ⟨x,y,e,h,r,ne⟩ := ex v
  apply False.elim
  apply ne
  apply det
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · simp [pair,corner,e,h]
  exact r t m

theorem first_split {w : α → Bool} (h : (w :: L).Perm (a :: R)) :
    w = a ∧ L.Perm R ∨ ∃ V, L.Perm (a :: V) ∧ R.Perm (w :: V) := by
  classical
  rcases List.mem_cons.mp (h.mem_iff.mp List.mem_cons_self) with rfl|m
  · exact .inl ⟨rfl,h.cons_inv⟩
  have p := List.perm_cons_erase m
  exact .inr ⟨_,((h.trans (p.cons _)).trans (.swap _ _ _)).cons_inv,p⟩

theorem changed_essential (h : Moves f L) (hp : L.Perm (a :: b :: R)) :
    Essential f (pair xor a b :: b :: R) := by
  intro t S pm det
  rcases first_split pm with ⟨_,per⟩|⟨U,hu,p⟩
  · exact h.essential a S (hp.trans (per.cons a)) det
  rcases first_split hu with ⟨rfl,per⟩|⟨V,hv,pv⟩
  · obtain ⟨x,y,chg,fix,ne⟩ := h [a,b] U (hp.trans ((per.cons _).cons _)) (by simp) (by simp)
    apply ne
    apply det
    intro l hl
    rcases List.mem_cons.mp (p.mem_iff.mp hl) with rfl|m
    · exact xor_kept (chg _ (by simp : a ∈ [a,b])) (chg _ (by simp : b ∈ [a,b]))
    exact fix l m
  have move : L.Perm (t :: a :: b :: V) := (hp.trans ((hv.cons _).cons _)).trans
    (List.perm_middle (a := t) (l₁ := [a,b]))
  obtain ⟨x,y,_,fix,ne⟩ := h [t] (a :: b :: V) move (by simp) (by simp)
  apply ne
  apply det
  intro l hl
  rcases List.mem_cons.mp (p.mem_iff.mp hl) with rfl|m
  · rw [pair,pair,fix a (by simp),fix b (by simp)]
  exact fix _ (List.mem_cons_of_mem _ (pv.mem_iff.mp m))

end KnuthNet.Seven
