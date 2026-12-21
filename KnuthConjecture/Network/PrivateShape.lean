import KnuthConjecture.Network.InnerPivot

set_option autoImplicit false

/-! # First ANDs compare three literals or have an auxiliary pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

def Comparison (n : Net) (i : Nat) (r : Row) : Prop :=
  ∃ x ∈ n.X, ∃ y ∈ n.X, r.Perm [i,x,y]

namespace PaidDuo
variable (h : PaidDuo σ n a q l g i j r s K)
include h

theorem apart : r ≠ s :=
  fun e => h.ends.left.separate h.opt.run h.ends.right.aux h.ends.right.single
    h.ends.ne (e ▸ h.ends.right.mem)

theorem no_two (xu : x ∈ r) (yu : y ∈ r) (xv : x ∈ s) (yv : y ∈ s) : x = y :=
  h.opt.no_pair h.varies h.basic.normal r h.ends.left.row s h.ends.right.row h.apart
    x xu xv y yu yv

theorem compared {x y : Nat} (hx : x ∈ n.X) (hy : y ∈ n.X) (hr : r.Perm [i,x,y]) :
    s.length = 3 ∧
      (x ∈ s ∨ y ∈ s ∨ ∃ u, u ∈ privateInputs n.X n.R n.P r) ∧
      ((∃ u, u ∈ privateInputs n.X n.R n.P s) → x ∈ s ∨ y ∈ s) := by
  obtain ⟨_,_,_,_,_,f⟩ := h.private_face
  have bu := f.comparison_budget hx hy hr
  have ex := h.ends.count h.opt.run hx
  have ey := h.ends.count h.opt.run hy
  have xr : x ∈ r := hr.mem_iff.mpr (by simp)
  have yr : y ∈ r := hr.mem_iff.mpr (by simp)
  have nd := h.basic.normal.distinct _ h.ends.left.row
  have gx := h.ordinary h.external h.ends.left.row xr hx
  have gy := h.ordinary h.external h.ends.left.row yr hy
  have nd' := hr.nodup_iff.mp nd
  simp at nd'
  have dx := h.degree gx
  have dy := h.degree gy
  rw [count_once nd xr] at ex
  rw [count_once nd yr] at ey
  have alt : ∀ u ∈ n.X, u ∈ r → u ∉ s → n.d u = 1 → u ∈ privateInputs n.X n.R n.P r :=
    fun u hu e _ d => privateInputs.mem.mpr ⟨e,hu,d⟩
  have one : ∀ u ∈ n.X, u ∈ r → u ∉ s → (Duo.rest n i j K).count u = 0 →
      u ∈ privateInputs n.X n.R n.P r := by
    intro u hu ur us uz
    have := h.ends.count h.opt.run hu
    rw [count_once nd ur,List.count_eq_zero.mpr us,uz] at this
    exact alt u hu ur us this.symm
  have nz : 1 ≤ s.count x + s.count y + (Duo.rest n i j K).count x +
      (Duo.rest n i j K).count y := by
    apply Nat.le_of_not_gt
    intro hn
    have xp := alt x hx xr (List.count_eq_zero.mp (by omega)) (by omega)
    have yp := alt y hy yr (List.count_eq_zero.mp (by omega)) (by omega)
    exact nd'.2 (h.no_private h.ends.left.row xp yp)
  have width := f.widths
  have len : s.length = 3 := by
    by_cases e : s.length = 3
    · exact e
    have hl : s.length = 4 := by omega
    obtain ⟨_,_,c,_,_,f'⟩ := h.swap.private_face
    have hc := (f'.wide hl).1
    have big := h.big
    have hd := f'.cut.rank c
    unfold cost11 at hc
    have nz' (z) (hz : z ∈ privateInputs n.X n.R n.P r) : False := by
      obtain ⟨zr,zx,dz⟩ := privateInputs.mem.mp hz
      have cnt := h.ends.swap.count h.opt.run zx
      change n.d z = 1 at dz
      have := List.count_pos_iff.mpr zr
      have rest : z ∉ Duo.rest n j i K := List.count_eq_zero.mp (by omega)
      have := h.swap.due (M := [z]) (f'.cut.sub c) (by omega) (by omega)
        (f'.cut.fixed c) f'.cut.blocked (by simp [zx]) (by simp)
        (by simp only [List.mem_singleton, forall_eq, rest, false_implies]) (by
          intro w hw he
          rw [List.mem_singleton.mp hw] at he
          exact (rest (List.mem_append_left _ he)).elim)
      unfold bill at this
      simp only [List.length_cons,List.length_nil] at this
      omega
    have xi : x ∈ s := by
      apply Classical.byContradiction
      intro xn
      exact nz' _ (one x hx xr xn (by omega))
    have yi : y ∈ s := by
      apply Classical.byContradiction
      intro yn
      exact nz' _ (one y hy yr yn (by omega))
    exact (nd'.2 (h.no_two xr yr xi yi)).elim
  refine ⟨len,?_,?_⟩
  · by_cases e : x ∈ s ∨ y ∈ s
    · exact e.elim Or.inl (fun h => .inr (.inl h))
    have nx : x ∉ s := fun t => e (.inl t)
    have ny : y ∉ s := fun t => e (.inr t)
    by_cases zero : (Duo.rest n i j K).count x = 0
    · exact .inr (.inr ⟨_,one _ hx xr nx zero⟩)
    exact .inr (.inr ⟨_,one _ hy yr ny (by omega)⟩)
  rintro ⟨z,hz⟩
  have := List.length_pos_of_mem hz
  apply Classical.byContradiction
  intro hn
  have := List.count_eq_zero.mpr (show x ∉ s from fun e => hn (.inl e))
  have := List.count_eq_zero.mpr (show y ∉ s from fun e => hn (.inr e))
  omega

theorem short : r.length = 3 := by
  obtain ⟨_,_,_,_,_,f⟩ := h.private_face
  by_cases e : r.length = 3
  · exact e
  have := f.widths
  obtain ⟨_,_,_,_,_,f'⟩ := h.swap.private_face
  rcases f'.shape (f.wide (by omega)).2 with ⟨x,hx,y,hy,hr⟩ | he
  · exact (h.swap.compared hx hy hr).1
  exact he.partner_short

#print axioms short

end PaidDuo
end KnuthNet
