import KnuthConjecture.Network.TwoFeeds

set_option autoImplicit false

/-! # Only one mounted triangle at a repeated primary -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}
structure Splice (σ τ : State145) (n m k : Net) (a : Nat → Nat) (q : Nat)
    (g : Box) (p : Nat) (b : Bool) (f : Wiring) (u i j : Nat) (t A : Box)
    (x y : Nat) : Prop extends RepeatFace σ τ n m k a q g p b f where
  triangle : Mounted τ k a u i j
  after : A ∈ k.G
  nonlinear : A.conj = true
  left : A.reads i
  right : A.reads j
  before : t ∈ n.G
  image : t.image f = some A
  xi : f x = some i
  yj : f y = some j
  tx : t.reads x
  ty : t.reads y

theorem RepeatFace.splice (h : RepeatFace σ τ n m k a q g p b f)
    (hm : Mounted τ k a u i j) :
    ∃ t A x y, Splice σ τ n m k a q g p b f u i j t A x y := by
  obtain ⟨A,ha,hc,hi,hj⟩ := hm.shared
  obtain ⟨t,ht,img⟩ := List.mem_filterMap.mp (h.trace.prog ▸ (h.gates ▸ ha) : A ∈ rewrite f n.G)
  obtain ⟨ea,eb,_⟩ := Box.of_image img
  have inv (l) (hl : A.reads l) : ∃ v, f v = some l ∧ t.reads v := by
    rcases hl with rfl | rfl
    · exact ⟨_,ea,.inl rfl⟩
    exact ⟨_,eb,.inr rfl⟩
  obtain ⟨x,ex,tx⟩ := inv _ hi
  obtain ⟨y,ey,ty⟩ := inv _ hj
  exact ⟨_,_,_,_,h,hm,ha,hc,hi,hj,ht,img,ex,ey,tx,ty⟩

theorem RepeatFace.some_splice (h : RepeatFace σ τ n m k a q g p b f) :
    ∃ u i j t A x y, Splice σ τ n m k a q g p b f u i j t A x y := by
  obtain ⟨_,_,u,i,j,hm⟩ := h.mounted h.eq
  exact ⟨u,i,j,h.splice hm⟩

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h
theorem swap : Splice σ τ n m k a q g p b f u j i t A y x :=
  ⟨h.toRepeatFace,h.triangle.swap,h.after,h.nonlinear,h.right,h.left,h.before,h.image,
    h.yj,h.xi,h.ty,h.tx⟩

theorem ij : i ≠ j := fun e => h.triangle.direct.mobile.distinct.2.2 (congrArg a e)

theorem xy : x ≠ y := by
  intro e
  exact h.ij (Option.some.inj (h.xi.symm.trans (e.symm ▸ h.yj)))

theorem old_left : i ∈ n.X := (h.old h.triangle.left).1

theorem qi : q ≠ i := (h.old h.triangle.left).2

theorem original : t.conj = true := (Box.of_image h.image).2.2.2.trans h.nonlinear

theorem direct (ex : x = i) : g.receives f j :=
  h.escape h.triangle h.after h.nonlinear h.left h.right h.before h.image (ex ▸ h.tx)

theorem one : x ≠ i ∨ y ≠ j := by
  apply Classical.or_iff_not_imp_left.mpr
  intro he ey
  exact h.ij (Box.receives.eq h.arg h.mark (h.swap.direct ey) (h.direct (Classical.byContradiction he)))

theorem source_left (ne : x ≠ i) : StartFeed n f q i x ∨ GateFeed n f g.dst i x :=
  h.source (h.fit.run.chain.cover _ (h.tx.refs h.before n.o)) h.xi ne

theorem both (nx : x ≠ i) (ny : y ≠ j) :
    (StartFeed n f q i x ∧ GateFeed n f g.dst j y) ∨
    (StartFeed n f q j y ∧ GateFeed n f g.dst i x) := by
  rcases h.source_left nx with a | a <;> rcases h.swap.source_left ny with b | b
  · exact (h.ij (h.unique_start h.triangle.left h.triangle.right a b).1).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨b,a⟩
  exact (h.ij (h.unique_end a b).1).elim

theorem direct_of_disjoint (other : Splice σ τ n m k a q g p b f l r s C E c e)
    (ir : i ≠ r) (is' : i ≠ s) (jr : j ≠ r) (js : j ≠ s) : x = i ∨ y = j := by
  have exclus (z v) (hv : v ∈ k.X) (ni : i ≠ v) (nj : j ≠ v)
      (hx : x ≠ i) (hy : y ≠ j)
      (st : StartFeed n f q v z ∨ GateFeed n f g.dst v z) : False := by
    rcases h.both hx hy with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases st with he | he
    · exact ni (h.unique_start h.triangle.left hv ha he).1
    · exact nj (h.unique_end hb he).1
    · exact nj (h.unique_start h.triangle.right hv ha he).1
    exact ni (h.unique_end hb he).1
  apply Classical.byContradiction
  intro hn
  obtain ⟨hx,hy⟩ := not_or.mp hn
  rcases other.one with ne | ne
  · exact exclus _ _ other.triangle.left ir jr hx hy (other.source_left ne)
  exact exclus _ _ other.triangle.right is' js hx hy (other.swap.source_left ne)

theorem overlap (other : Splice σ τ n m k a q g p b f l r s C E c e) :
    i = r ∨ i = s ∨ j = r ∨ j = s := by
  apply Classical.byContradiction
  intro no
  simp only [not_or] at no
  obtain ⟨ir,is',jr,js⟩ := no
  have direct := h.direct_of_disjoint other ir is' jr js
  have direct' := other.direct_of_disjoint h (Ne.symm ir) (Ne.symm jr) (Ne.symm is') (Ne.symm js)
  have hc : c ≠ r := by
    intro eq
    rcases direct with eq' | eq'
    · exact js (Box.receives.eq h.arg h.mark (h.direct eq') (other.direct eq))
    exact is' (Box.receives.eq h.arg h.mark (h.swap.direct eq') (other.direct eq))
  have he : e ≠ s := by
    intro eq
    rcases direct with eq' | eq'
    · exact jr (Box.receives.eq h.arg h.mark (h.direct eq') (other.swap.direct eq))
    exact ir (Box.receives.eq h.arg h.mark (h.swap.direct eq') (other.swap.direct eq))
  exact (not_or.mpr ⟨hc,he⟩) direct'

end Splice
end KnuthNet
