import KnuthConjecture.Network.FirstFrame

set_option autoImplicit false

/-! # One branch contains the last input -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

variable {E : Cost} {a b d t f : Signal} {p q r : Bool → Bool → Bool}

def plane (t : Signal) := [t,same X,same Y]
def Planar (u : TB) := ∀ i j k, u (i,j,k) = u (i,j,false)

theorem Planar.op {u v w : TB} (hu : Planar u) (hv : Planar v)
    (q : Bool → Bool → Bool) (eq : ∀ x, w x = q (u x) (v x)) : Planar w :=
  fun i j k => by rw [eq,eq,hu i j k,hv i j k]

theorem Gate.planar (h : Gate E (same X) (same Y) t) : Planar t.1 ∧ Planar t.2 := by
  obtain ⟨q,hq⟩ := h.base
  obtain ⟨p,hp⟩ := h.alt
  exact ⟨Planar.op (fun _ _ _ => rfl) (fun _ _ _ => rfl) q hq,
    Planar.op (fun _ _ _ => rfl) (fun _ _ _ => rfl) p hp⟩

theorem From.planar (h : Gate E (same X) (same Y) t) (k : From E (plane t) b) :
    Planar b.1 ∧ Planar b.2 := by
  have v (a : Signal) (m : a ∈ plane t) : Planar a.1 ∧ Planar a.2 := by
    simp only [plane,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact h.planar
    all_goals exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨a,u,c,w,op⟩ := k
  obtain ⟨q,hq⟩ := op.base
  obtain ⟨p,hp⟩ := op.alt
  exact ⟨(v _ u).1.op (v _ w).1 q hq,(v _ u).2.op (v _ w).2 p hp⟩

theorem rigid {u : Bool → Bool} {i j : Bool} (h : i ≠ j) (e : u i = u j) :
    ∀ x, u x = u i := by
  intro x
  rcases three_values id i j x with he|he|he
  · exact (h he).elim
  · exact congrArg u (show i = x from he).symm
  exact (congrArg u (show j = x from he).symm).trans e.symm

theorem no_rows (rows : ∀ i, ∃ a, ∀ b, r a b = i)
    (w : Bool) (varies : r w false ≠ r w true) : False := by
  obtain ⟨a,ha⟩ := rows false
  obtain ⟨b,hb⟩ := rows true
  rcases three_values id a b w with e|e|e
  · have m := ha false
    rw [show a = b from e,hb] at m
    contradiction
  · exact varies (by rw [← show a = w from e,ha,ha])
  exact varies (by rw [← show b = w from e,hb,hb])

/-- If both branches see z, one of them must still read a primary i.
    For i = z the output is fixed at z while the other branch varies.
    This would give two opposite constant rows and a varying row. -/
private theorem two_reads {T : Bool → Bool → Bool}
    (ans : ∀ i j k, r (p k i) (q k (T i j)) = major i j k) : False := by
  have ne (i) : q (!i) (T i false) ≠ q (!i) (T i true) := by
    intro e
    have s := ans i false (!i)
    rw [e,ans] at s
    cases i <;> contradiction
  have rows (i) : ∃ a, ∀ b, r a b = i := by
    refine ⟨p i i,?_⟩
    have h : q i false ≠ q i true := transmits (u := q i) (by
      simpa using ne (!i) : q i (T (!i) false) ≠ q i (T (!i) true))
    have step : q i (T i false) ≠ q i (T i true) := by
      intro e
      have u := rigid (u := q i) (show T i false ≠ T i true from
        fun g => ne i (congrArg _ g)) e
      exact h ((u _).trans (u _).symm)
    have val (j) : r (p i i) (q i (T i j)) = i := by rw [ans];cases i <;> simp [major]
    exact fun x => (rigid step ((val _).trans (val _).symm) x).trans (val _)
  apply no_rows rows (p false true)
  apply transmits (u := r (p false true)) (a := q false (T true false)) (b := q false (T true true))
  rw [ans,ans]
  decide

private theorem from_first (h : Gate E (same X) (same Y) t) : From E basic t :=
  ⟨_,by simp [basic],_,by simp [basic],h⟩

private theorem pair_reads (h : Gate E (same X) (same Y) t)
    (m : a ∈ t :: basic) (g : Gate E (same Z) a b)
    (k : Gate E (same Z) t d) (w : Root E b d threshold) : False := by
  obtain ⟨p,ep⟩ := g.base
  obtain ⟨q,eq⟩ := k.base
  obtain ⟨r,er⟩ := w.base
  have ans (i j k) : r (p k (a.1 (i,j,k))) (q k (t.1 (i,j,false))) = major i j k := by
    have e := er (i,j,k)
    rw [ep,eq,h.planar.1 i j k] at e
    exact e.symm
  have ex (p' : Bool → Bool → Bool) (e : ∀ i, b.1 i = p' (Z i) (t.1 i)) : False :=
    (from_first h).not_full (full_maj.remove (a := Z) (by simp [trio])
      (fun i j => r (p' i j) (q i j)) (fun i => by
        change threshold.1 i = _
        rw [er,e,eq];rfl))
  simp only [basic,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ex p ep
  · exact two_reads (T := fun i j => t.1 (i,j,false)) (p := p) (q := q) (r := r) ans
  · apply two_reads (T := fun i j => t.1 (j,i,false)) (p := p) (q := q) (r := r)
    intro i j k
    exact (ans j i k).trans (major.swap _ _ _)
  exact ex (fun i _ => p i i) ep

theorem at_most_one (h : Gate E (same X) (same Y) t)
    (g : From E (t :: basic) b) (k : From E (t :: basic) d)
    (w : Root E b d threshold) : From E (plane t) b ∨ From E (plane t) d := by
  have split (a : Signal) (f : From E (t :: basic) a) :
      From E (plane t) a ∨ ∃ u ∈ t :: basic, Gate E (same Z) u a := by
    have perm : (t :: basic).Perm (same Z :: plane t) := by
      exact List.perm_append_comm (l₁ := [t,same X,same Y]) (l₂ := [same Z])
    exact (f.mono (fun _ i => i) perm.subset).or_read.imp_right
      (fun ⟨_,m,e⟩ => ⟨_,perm.mem_iff.mpr m,e⟩)
  rcases split _ g with e|⟨a,m,u⟩
  · exact .inl e
  rcases split _ k with e|⟨c,n,v⟩
  · exact .inr e
  exfalso
  rcases List.mem_cons.mp m with rfl|ma
  · exact pair_reads h n v u w.swap
  rcases List.mem_cons.mp n with rfl|nc
  · exact pair_reads h (List.mem_cons_of_mem _ ma) u v w
  have l : From E basic b := ⟨_,by simp [basic],_,ma,u⟩
  have r : From E (b :: basic) d := ⟨_,by simp [basic],_,List.mem_cons_of_mem _ nc,v⟩
  exact w.no_short (L := d :: b :: basic) (r.use (l.use basic_cost)) (by simp) (by simp)

end KnuthNet.Restriction.Edit
