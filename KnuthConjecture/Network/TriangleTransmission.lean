import KnuthConjecture.Network.TwinPivot

set_option autoImplicit false

/-! # The transmitting literals at a shared AND on a direct triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {g : Box} {u : Nat}

theorem Mounted.transmits (h : Mounted σ n a u i j) (he : Equality σ n a)
    (hg : g ∈ n.G) (hj : g.reads j) :
    ¬Fixed (fun x => σ.Dom x ∧ signBit σ x (a i) = triple σ u (a i) (a j)) (n.port g.dst) := by
  intro hf
  obtain ⟨z,hz,hj',_,rest⟩ := h.direct.right
  have ne : z ≠ fun _ => false := fun e => by rw [e] at hj'; contradiction
  have hr := h.direct.rel
  have un := h.direct.mobile.distinct
  have fix : z (a i) = false := rest _ hr.pair.left un.2.2 un.1
  apply hr.not_free
  apply balanced_free he.fit.inst
  refine (period_all he.inst he.index hz ne ?_).1
  intro x hx
  have hy := dom_translate hx hz
  have ei : signBit σ (xorDir x z) (a i) = signBit σ x (a i) := by simp [signBit,xorDir,fix]
  by_cases e : signBit σ x (a i) = triple σ u (a i) (a j)
  · obtain ⟨nr,sole⟩ := Net.private_reader h.right h.second hg hj
    refine he.opt.run.observe (fun s => s = j) ?_ hx hy ?_ ?_ (Ne.symm sole.out)
    · rintro L hl s hs rfl
      exact (nr (List.mem_flatten.mpr ⟨_,hl,hs⟩)).elim
    · intro s hs ns
      have neq := fun eq => ns (he.reads.injective he.opt
        (nonconstant he.inst (by have := he.large; omega)) hs h.right eq)
      have val := rest _ (he.read_real (List.mem_map_of_mem hs)) neq
        (fun eq => h.unread (List.mem_map.mpr ⟨_,hs,eq⟩))
      exact (he.reads _ hs).2.agree hx hy (by simp [coord,xorDir,val])
    rintro A ha _ s ar rfl
    rw [sole.only _ ha ar]
    exact hf.eq ⟨hx,e⟩ ⟨hy,ei.trans e⟩
  obtain ⟨W,hw⟩ := hr.remainder
  have nd := List.nodup_append.mp
    (show ([u,a i,a j] ++ W).Nodup from hw.nodup_iff.mp he.inst.normal.Renodup)
  have same (s) (hs : s ∈ W) : term σ (xorDir x z) s = term σ x s := by
    have eq := rest s (hw.mem_iff.mpr (by simp [hs])) (nd.2.2 _ (by simp) _ hs).symm
      (nd.2.2 _ (by simp) _ hs).symm
    simp [term,signBit,xorDir,eq]
  apply Bool.eq_iff_iff.mpr
  rw [hr.formula he.inst hw hx,hr.formula he.inst hw hy,List.map_congr_left same,ei,ite_eq_right e,ite_eq_right e]

#print axioms Mounted.transmits
end KnuthNet
