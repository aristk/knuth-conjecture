import KnuthConjecture.Network.PairTrace

set_option autoImplicit false

/-! # Positions of primary inputs after identifying a pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

theorem replaceName.eq {t : Nat} (ne : t ≠ i) (x) : replaceName i j x = t ↔ x = t ∧ x ≠ j := by
  by_cases e : x = j <;> simp [replaceName,e,ne.symm]

theorem replaceName.count {t : Nat} (hi : t ≠ i) (hj : t ≠ j) (L : List Nat) :
    (L.map (replaceName i j)).count t = L.count t := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    simp [replaceName.eq hi]
    grind

theorem Identified.refs_eq (h : Identified m z i j) :
    refs z.G z.o = (refs m.G m.o).map (replaceName i j) := by
  rw [h.gates,h.output]
  induction m.G with
  | nil => rfl
  | cons g G ih => simp [refs,replaceBox,ih]

theorem Identified.degree (h : Identified m z i j) (hx : x ∈ z.X)
    (hi : x ≠ i) (hj : x ≠ j) : z.d x = m.d x := by
  rw [z.degree (List.mem_append_left _ hx),m.degree (List.mem_append_left _
    (show x ∈ m.X from List.mem_of_mem_erase (h.inputs ▸ hx))),h.rows,flat_map_names,h.refs_eq,
    replaceName.count hi hj,replaceName.count hi hj]

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem run : Runs σ.Dom (target σ) (n.turn q r) := h.turn.run h.fit.run

theorem total : k.v = n.v := h.value.trans (h.rename.values.trans h.trace.val)

theorem names : k.X = n.X.erase j := h.inputs.trans (h.rename.inputs.trans (by rw [h.old]))

theorem before (hx : x ∈ k.X) : x ∈ n.X ∧ x ≠ j := by
  rw [h.names] at hx
  exact (h.fit.run.lin.inputs.mem_erase_iff.mp hx).symm

theorem diff : ∀ g ∈ (n.turn q r).G, g.a ≠ g.b :=
  h.opt.different (nonconstant h.inst (by have := h.big;omega))

theorem later : τ.Re.length + 4 ≤ 2 * τ.Fp.length := by
  have := h.index
  have := h.cmp.length
  have := h.cmp.rank
  omega

theorem outside {t : Nat} (hd : Direct τ u (a x) t) (hx : x ∈ n.X) : x ≠ i ∧ x ≠ j ∧ x ≠ q := by
  refine ⟨?_,?_,h.fit.run.lin.sep hx h.turn.aux⟩
  · rintro rfl; exact h.cmp.inside hd.rel (by simp)
  rintro rfl;exact h.cmp.lost hd.rel.pair.left

theorem unread (hm : Mounted τ k a u x y) : u ∉ n.X.map a := by
  intro hn
  obtain ⟨t,ht,et⟩ := List.mem_map.mp hn
  have tj : t ≠ j := by
    rintro rfl
    exact h.cmp.lost (et.symm ▸ hm.direct.rel.real _ List.mem_cons_self)
  exact hm.unread (List.mem_map.mpr ⟨_,by rw [h.names];exact (List.mem_erase_of_ne tj).mpr ht,et⟩)

theorem old_gate (hm : Mounted τ k a u x y) (hg : g ∈ k.G) (hx : g.reads x) (hy : g.reads y) :
    g ∈ m.G ∧ m.d x = 1 ∧ m.d y = 1 := by
  have dx := h.outside hm.direct (h.before hm.left).1
  have dy := h.outside hm.direct.swap (h.before hm.right).1
  rw [h.gates,h.rename.gates] at hg
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
  have nx : x ≠ y := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  refine ⟨?_,by rw [← h.rename.degree (h.inputs ▸ hm.left) dx.1 dx.2.1,← h.degree _ hm.left,hm.first],
    by rw [← h.rename.degree (h.inputs ▸ hm.right) dy.1 dy.2.1,← h.degree _ hm.right,hm.second]⟩
  have same : replaceBox i j t = t := by
    rcases Box.inputs hx hy nx with ⟨u,v⟩ | ⟨u,v⟩
    · have h1 := (replaceName.eq (j := j) dx.1 t.a).mp u
      have h2 := (replaceName.eq (j := j) dy.1 t.b).mp v
      simp [replaceBox,replaceName,h1.2,h2.2]
    have h1 := (replaceName.eq (j := j) dy.1 t.a).mp u
    have h2 := (replaceName.eq (j := j) dx.1 t.b).mp v
    simp [replaceBox,replaceName,h1.2,h2.2]
  rwa [same]

end PairTrace

#print axioms PairTrace.old_gate
end KnuthNet
