import KnuthConjecture.Network.ParallelSides

set_option autoImplicit false

/-! # When one branch reads the last input -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

variable {E : Cost} {a b d t : Signal} {p q r : Bool → Bool → Bool}
    {B T : Bool → Bool → Bool}

/-- The output must follow the last input on both mixed rows. -/
def Faces (B T q r : Bool → Bool → Bool) : Prop :=
  ∀ i j k, r (B i j) (q k (T i j)) = major i j k

theorem Faces.off (h : Faces B T q r) (i k) : r (B i (!i)) (q k (T i (!i))) = k := by
  rw [h i (!i) k]
  cases i <;> simp [major]

theorem Faces.diag (h : Faces B T q r) (i k) : r (B i i) (q k (T i i)) = i := by
  rw [h i i k]
  cases i <;> simp [major]

theorem Faces.slope (h : Faces B T q r) (i) :
    q false (T i (!i)) ≠ q true (T i (!i)) := by
  intro e
  have v := h.off i false
  rw [e,h.off] at v
  contradiction

theorem Faces.output (h : Faces B T q r) (i) : r (B i (!i)) false ≠ r (B i (!i)) true := by
  apply transmits (a := q false (T i (!i))) (b := q true (T i (!i)))
  rw [h.off,h.off]
  decide

theorem Faces.stop (h : Faces B T q r) :
    ∃ i, q false (T i i) = q true (T i i) := by
  apply Classical.byContradiction
  intro he
  apply no_rows (r := r) _ _ (h.output false)
  intro i
  exact ⟨B i i,fun x => (rigid (fun e => he ⟨i,e⟩)
    ((h.diag i false).trans (h.diag i true).symm) x).trans (h.diag i false)⟩

theorem Faces.shared (h : Faces B T q r) :
    T false true = T true false ∧ ∃ i, T i i ≠ T false true := by
  obtain ⟨i,e⟩ := h.stop
  have ne (j) : T i i ≠ T j (!j) := by
    intro k
    rw [k] at e
    exact h.slope j e
  exact ⟨(Bool.eq_not_of_ne (ne false).symm).trans
    (Bool.eq_not_of_ne (ne true).symm).symm,i,ne false⟩

theorem faces_of_gates (flat : Planar b.1) (xy : Planar t.1)
    (eq : ∀ i, d.1 i = q (Z i) (t.1 i))
    (er : ∀ i, maj i = r (b.1 i) (d.1 i)) :
    Faces (fun i j => b.1 (i,j,false)) (fun i j => t.1 (i,j,false)) q r := by
  intro i j k
  have val := er (i,j,k)
  rw [eq,xy i j k,flat i j k] at val
  exact val.symm

theorem single_z (h : Gate E (same X) (same Y) t) (l : From E (plane t) b)
    (k : From E (t :: basic) d) (w : Root E b d threshold) :
    Gate E (same Z) t d := by
  have u := (From.planar h l).1
  obtain ⟨r,er⟩ := w.base
  have perm : (t :: basic).Perm (same Z :: plane t) := by
    exact List.perm_append_comm (l₁ := [t,same X,same Y]) (l₂ := [same Z])
  rcases (k.mono (fun _ i => i) perm.subset).or_read with e|⟨a,m,v⟩
  · have c := u.op (From.planar h e).1 r er false true true
    contradiction
  obtain ⟨q,eq⟩ := v.base
  have ex (pl : Planar a.1) := (faces_of_gates (t := a) u pl (q := q) eq er).shared.1
  simp only [plane,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · have ft : From E basic t := ⟨_,by simp [basic],_,by simp [basic],h⟩
    have sb : plane t ⊆ t :: basic := by simp [plane,basic]
    apply (ft.not_full_two (l.mono (fun _ h => h) sb) _).elim
    exact full_maj.remove (a := Z) (by simp [trio]) (fun x y => r y (q x x))
      (by intro i; change threshold.1 i = _; rw [er,eq];rfl)
  · exact v
  · exact (Bool.false_ne_true (ex (fun _ _ _ => rfl))).elim
  exact ((Ne.symm Bool.false_ne_true) (ex (fun _ _ _ => rfl))).elim

end KnuthNet.Restriction.Edit
