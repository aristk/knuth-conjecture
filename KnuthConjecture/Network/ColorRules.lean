import KnuthConjecture.Network.Request

set_option autoImplicit false

/-! # Tracing two input changes through a column elimination -/

namespace KnuthNet

open KnuthMatrix

variable {X T : List Nat} {R S I J : Rows} {r s : Row} {q p i : Nat} {D E : Domain} {v : Values}
    {x y z : Bits}

/-- A row has only one color if one of two changes leaves it alone. -/
def QuietOn (v : Values) (x y : Bits) (r : Row) : Prop :=
  ∀ i ∈ r, v x i = v y i

def Plain (v : Values) (x y z : Bits) (r : Row) : Prop :=
  QuietOn v x y r ∨ QuietOn v x z r

def PlainRows (v : Values) (x y z : Bits) (R : Rows) : Prop :=
  ∀ r ∈ R, Plain v x y z r

def QuietRows (v : Values) (x y z : Bits) (R : Rows) : Prop :=
  QuietOn v x y R.flatten ∧ QuietOn v x z R.flatten

def DisjointChange (v : Values) (X : List Nat) (x y z : Bits) : Prop :=
  ∀ i ∈ X, v x i = v y i ∨ v x i = v z i

def SingleChange (v : Values) (X : List Nat) (x y : Bits) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, v x i ≠ v y i → v x j ≠ v y j → i = j

def WideRows (R : Rows) : Prop := ∀ r ∈ R, 3 ≤ r.length

theorem QuietOn.sub (h : QuietOn v x y r) (hs : s ⊆ r) :
    QuietOn v x y s := fun _ e => h _ (hs e)

theorem Plain.sub (h : Plain v x y z r) (hs : s ⊆ r) :
    Plain v x y z s := h.imp (fun e => e.sub hs) (fun e => e.sub hs)

theorem QuietRows.plain (h : QuietRows v x y z R) : PlainRows v x y z R :=
  fun _ e => .inl (h.1.sub (fun _ hi => List.mem_flatten.mpr ⟨_,e,hi⟩))

theorem PlainRows.split (h : PlainRows v x y z R) (hi : i ∈ R.flatten) :
    v x i = v y i ∨ v x i = v z i := by
  obtain ⟨_,hr,he⟩ := List.mem_flatten.mp hi
  exact (h _ hr).imp (fun e => e _ he) (fun e => e _ he)

theorem QuietOn.head (h : QuietOn v x y r) (hf : Fixed D (par v (q :: r)))
    (hx : D x) (hy : D y) : v x q = v y q := by
  obtain ⟨_,he⟩ := hf
  have hh := (he x hx).trans (he y hy).symm
  change xor (v x q) (parityOver r (v x)) = xor (v y q) (parityOver r (v y)) at hh
  rw [par_congr h] at hh
  exact Bool.xor_left_inj.mp hh

theorem QuietOn.extend (h : QuietOn v x y (r ++ s)) (hf : Fixed D (par v (q :: r)))
    (hx : D x) (hy : D y) : QuietOn v x y (q::r) := by
  have h' := h.sub (List.subset_append_left r s)
  intro j hj
  rcases List.mem_cons.mp hj with rfl | e
  · exact h'.head hf hx hy
  exact h' _ e

theorem QuietOn.both (h : QuietOn v x y (r ++ s)) (hf : Fixed D (par v (q :: r)))
    (hx : D x) (hy : D y) : QuietOn v x y (q::s) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | e
  · exact h.extend hf hx hy _ List.mem_cons_self
  exact h _ (List.mem_append_right _ e)

/-- Pulling a restriction back to its original rows. -/
def Carried (D : Domain) (v : Values) (X : List Nat) (R S : Rows) : Prop :=
  ∀ ⦃x y z⦄, D x → D y → D z → DisjointChange v X x y z →
    PlainRows v x y z S → PlainRows v x y z R

structure RowTest (D : Domain) (v : Values) (X : List Nat) (R S : Rows) : Prop where
  colors : Carried D v X R S
  wide : WideRows R → WideRows S
  back : WideRows R → ∀ ⦃x y z⦄, D x → D y → D z →
    QuietRows v x y z S → QuietRows v x y z R

theorem RowTest.refl : RowTest D v X R R :=
  ⟨fun _ _ _ _ _ _ _ h => h,fun h => h,fun _ _ _ _ _ _ _ h => h⟩

theorem RowTest.trans (h : RowTest D v X R S) (k : RowTest D v X S J) :
    RowTest D v X R J := by
  refine ⟨?_,fun hw => k.wide (h.wide hw),?_⟩
  · intro x y z hx hy hz ha ht
    exact h.colors hx hy hz ha (k.colors hx hy hz ha ht)
  intro hw x y z hx hy hz ht
  exact h.back hw hx hy hz (k.back (h.wide hw) hx hy hz ht)

theorem RowTest.reorder (h : ∀ r ∈ R, ∃ s ∈ S, r.Perm s)
    (k : ∀ s ∈ S, ∃ r ∈ R, r.Perm s) : RowTest D v X R S := by
  refine ⟨?_,?_,?_⟩
  · intro x y z hx hy hz ha ht r hr
    obtain ⟨s,hs,eq⟩ := h r hr
    exact (ht s hs).sub (fun _ e => eq.mem_iff.mp e)
  · intro hw s hs
    obtain ⟨r,hr,eq⟩ := k s hs
    rw [← eq.length_eq]
    exact hw r hr
  intro hw x y z hx hy hz ht
  have sub : R.flatten ⊆ S.flatten := by
    intro i hi
    obtain ⟨r,hr,he⟩ := List.mem_flatten.mp hi
    obtain ⟨s,hs,eq⟩ := h r hr
    exact List.mem_flatten.mpr ⟨s,hs,eq.mem_iff.mp he⟩
  exact ⟨ht.1.sub sub,ht.2.sub sub⟩

theorem RowTest.perm (h : R.Perm S) : RowTest D v X R S :=
  .reorder (fun _ e => ⟨_,h.mem_iff.mp e,.refl _⟩) (fun _ e => ⟨_,h.mem_iff.mpr e,.refl _⟩)

theorem RowTest.row (h : r.Perm s) : RowTest D v X (r::R) (s::R) := by
  apply RowTest.reorder
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | e
    · exact ⟨_,List.mem_cons_self,h⟩
    exact ⟨_,List.mem_cons_of_mem _ e,.refl _⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | e
  · exact ⟨_,List.mem_cons_self,h⟩
  exact ⟨_,List.mem_cons_of_mem _ e,.refl _⟩

/-! ## Substitution and elimination of a two-occurrence column -/

theorem Carried.trans (h : Carried D v X R S) (k : Carried E v T S I)
    (hd : ∀ t, E t → D t) (ht : T ⊆ X) : Carried E v X R I := by
  intro x y z hx hy hz ha he
  exact h (hd _ hx) (hd _ hy) (hd _ hz) ha
    (k hx hy hz (fun _ e => ha _ (ht e)) he)

theorem Carried.fix (hf : Fixed D (wire v q)) :
    Carried D v X R (R.map (fun r => r.filter (fun i => i != q))) := by
  obtain ⟨_,he⟩ := hf
  intro x y z hx hy hz ha ht r hr
  have keep {u} (hu : D u) (hs : QuietOn v x u (r.filter (fun i => i != q))) :
      QuietOn v x u r := by
    intro i hi
    by_cases ne : i = q
    · subst i;exact (he x hx).trans (he u hu).symm
    exact hs _ (List.mem_filter.mpr ⟨hi,by simp [ne]⟩)
  exact (ht _ (List.mem_map_of_mem hr)).imp (keep hy) (keep hz)

theorem Carried.rename {f : Nat → Nat} (he : ∀ i, Same D (wire v i) (wire v (f i))) :
    Carried D v X R (R.map (fun r => r.map f)) := by
  intro x y z hx hy hz ha ht r hr
  have keep {u} (hu : D u) (hs : QuietOn v x u (r.map f)) : QuietOn v x u r :=
    fun i hi => (he i).agree hx hu (hs _ (List.mem_map_of_mem hi))
  exact (ht _ (List.mem_map_of_mem hr)).imp (keep hy) (keep hz)

theorem rename_same (he : Same D (wire v q) (wire v p)) (i : Nat) :
    Same D (wire v i) (wire v (if i = q then p else i)) := by
  split
  · subst i;exact he
  exact .refl _ _

theorem RowTest.one (hf : Fixed D (wire v q)) :
    RowTest D v X ([q] :: R) (R.map (fun r => r.filter (fun i => i != q))) := by
  have no (h : WideRows ([q] :: R)) : False := by
    have := h _ List.mem_cons_self
    contradiction
  refine ⟨?_,fun hw => (no hw).elim,fun hw => (no hw).elim⟩
  intro x y z hx hy hz ha ht r hr
  rcases List.mem_cons.mp hr with rfl | e
  · left
    intro i hi
    rw [List.mem_singleton.mp hi]
    obtain ⟨_,he⟩ := hf
    exact (he _ hx).trans (he _ hy).symm
  exact Carried.fix hf hx hy hz ha ht _ e

theorem RowTest.two (he : Same D (wire v q) (wire v p))
    (hm : p ∈ X ∨ p ∈ (R.map (fun r => r.map (fun i => if i = q then p else i))).flatten) :
    RowTest D v X ([q,p] :: R) (R.map (fun r => r.map (fun i => if i = q then p else i))) := by
  have no (h : WideRows ([q,p] :: R)) : False := by
    have := h _ List.mem_cons_self
    contradiction
  refine ⟨?_,fun hw => (no hw).elim,fun hw => (no hw).elim⟩
  intro x y z hx hy hz ha ht r hr
  rcases List.mem_cons.mp hr with rfl | e
  · have hh := hm.elim (fun h => ha p h) (fun h => ht.split h)
    have keep {u} (hu : D u) (eq : v x p = v u p) : QuietOn v x u [q,p] := by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl
      · exact he.agree hx hu eq
      exact eq
    exact hh.imp (keep hy) (keep hz)
  exact Carried.rename (f := fun i => if i = q then p else i) (rename_same he) hx hy hz ha ht _ e

theorem RowTest.glue (hf : Fixed D (par v (q :: r))) :
    RowTest D v X ((q::r)::(q::s)::R) ((r ++ s)::R) := by
  refine ⟨?_,?_,?_⟩
  · intro x y z hx hy hz ha ht a he
    have hh := ht _ List.mem_cons_self
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | e
    · exact hh.imp (fun k => k.extend hf hx hy) (fun k => k.extend hf hx hz)
    · exact hh.imp (fun k => k.both hf hx hy) (fun k => k.both hf hx hz)
    exact ht _ (List.mem_cons_of_mem _ e)
  · intro hw a ha
    rcases List.mem_cons.mp ha with rfl | e
    · have := hw _ List.mem_cons_self
      have := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.length_append]
      simp only [List.length_cons] at *
      omega
    exact hw _ (by simp [e])
  intro _ x y z hx hy hz ht
  have keep {u} (hu : D u) (hs : QuietOn v x u ((r ++ s)::R).flatten) :
      QuietOn v x u ((q::r)::(q::s)::R).flatten := by
    have he := hs.sub (show r ++ s ⊆ ((r ++ s)::R).flatten from fun _ e =>
      List.mem_flatten.mpr ⟨_,List.mem_cons_self,e⟩)
    intro i hi
    simp only [List.flatten_cons,List.mem_append,List.mem_cons] at hi
    rcases hi with (e | e) | (e | e) | e
    · exact he.extend hf hx hu i (List.mem_cons.mpr (.inl e))
    · exact he _ (List.mem_append_left _ e)
    · exact he.extend hf hx hu i (List.mem_cons.mpr (.inl e))
    · exact he _ (List.mem_append_right _ e)
    exact hs _ (List.mem_append_right _ e)
  exact ⟨keep hy ht.1,keep hz ht.2⟩

end KnuthNet
