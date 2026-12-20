import KnuthConjecture.Network.TableSearch

set_option autoImplicit false

/-! # Testing whether two original operands have a common gate

Until one of the marked columns is touched, keep both marks.
Allow the deletion of both operands only if a mark remains elsewhere.
If one of the columns occurs more than once, the test can only admit
additional branches, which is harmless for exclusion.
-/

namespace KnuthNet

open KnuthMatrix

def Siblings (G : Program) (o i j : Nat) : Prop :=
  (refs G o).count i = 1 ∧ (refs G o).count j = 1 ∧
    ∃ g ∈ G, (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a)

theorem Siblings.swap {G : Program} {o i j : Nat} (h : Siblings G o i j) :
    Siblings G o j i := by
  obtain ⟨hi,hj,g,hg,h⟩ := h
  exact ⟨hj,hi,g,hg,h.symm.imp And.symm And.symm⟩

namespace TableSearch

def avoid (t x y : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | m+1, L =>
    pairs (fun u v R =>
      let marked := u == x || u == y || v == x || v == y
      let k := if marked then possible t m else avoid t x y m
      trial (R.contains x || R.contains y) t (m+2-L.length) k u v R) [] L

variable {D : Domain} {s : Sig} {U L R : List Nat} {G : Program} {o t i j m x y : Nat}
  {e : Samples D s t} {v : Values} {f : Nat → Nat} {g : Box}

private theorem forbid (h : Active D s U (g :: G) v o) (hi : i ∈ U) (hj : j ∈ U) (hn : i ≠ j)
    (hu : U.Perm (g.a :: g.b :: R)) (hb : ¬Siblings (g :: G) o i j)
    (ha : g.a ∉ refs G o) (hc : g.b ∉ refs G o) : i ∈ R ∨ j ∈ R := by
  have hd := h.different g List.mem_cons_self
  apply Classical.or_iff_not_imp_left.mpr
  intro hi'
  apply Classical.byContradiction
  intro hj'
  apply hb
  have ht := hu.mem_iff.mp hi
  have ht' := hu.mem_iff.mp hj
  simp only [List.mem_cons, hi', hj', or_false] at ht ht'
  have he : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a) := by
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp_all
  refine ⟨?_, ?_, g, List.mem_cons_self, he⟩ <;>
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [refs, List.count_eq_zero_of_not_mem ha,
      List.count_eq_zero_of_not_mem hc, hd, Ne.symm hd]

theorem Active.avoid_ok (h : Active D s U G v o) (he : Displays e v U f) (hm : G.length ≤ m)
    (hl : L.Perm (U.map f)) (hi : i ∈ U) (hj : j ∈ U) (hn : i ≠ j)
    (hb : ¬Siblings G o i j) : avoid t (f i) (f j) m L = true := by
  induction m generalizing U G f L with
  | zero => rfl
  | succ m ih =>
    cases G with
    | nil =>
      have := h.used i hi
      have := h.used j hj
      simp [refs] at *
      omega
    | cons g G =>
      have hd := h.different g List.mem_cons_self
      have ha := h.chain.1
      have hc := (List.mem_erase_of_ne hd.symm).mpr h.chain.2.1
      have hp := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hc).cons g.a)
      let R := (U.erase g.a).erase g.b
      have hu := hl.trans (hp.map f)
      rw [List.map_cons, List.map_cons] at hu
      have len : L.length = U.length := by simpa using hl.length_eq
      rw [avoid, len]
      apply pairs_of_perm hu
      intro B hB
      rw [List.nil_append] at hB
      have eq : B.Perm (R.map f) := (hB.symm.trans hu).cons_inv.cons_inv
      have hg := Nat.le_of_succ_le_succ hm
      have once (ha' : g.a ∉ refs G o) (hb' : g.b ∉ refs G o) :
          (B.contains (f i) || B.contains (f j)) = true := by
        simp only [Bool.or_eq_true, List.contains_iff_mem, eq.mem_iff]
        exact (forbid h hi hj hn hp hb ha' hb').imp List.mem_map_of_mem List.mem_map_of_mem
      have next (u w : Nat) (hw : (u = g.a ∧ w = g.b) ∨ (u = g.b ∧ w = g.a))
          (V : List Nat) (d : Nat → Nat) (K : List Nat)
          (ht : Active D s V G v o) (hd' : Displays e v V d) (hk : K.Perm (V.map d))
          (hr : ∀ r ∈ R, r ∈ V ∧ d r = f r) :
          (if (f u == f i || f u == f j || f w == f i || f w == f j) then possible t m
            else avoid t (f i) (f j) m) K = true := by
        split
        · exact adequate e _ ht hd' hg hk
        rename_i hnot
        have hne : i ≠ g.a ∧ i ≠ g.b ∧ j ≠ g.a ∧ j ≠ g.b := by
          rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot <;>
            exact ⟨by rintro rfl; simp at hnot, by rintro rfl; simp at hnot,
              by rintro rfl; simp at hnot, by rintro rfl; simp at hnot⟩
        obtain ⟨ia,ib,ja,jb⟩ := hne
        have hi' := hr i (by simp [R, List.mem_erase_of_ne ia, List.mem_erase_of_ne ib, hi])
        have hj' := hr j (by simp [R, List.mem_erase_of_ne ja, List.mem_erase_of_ne jb, hj])
        rw [← hi'.2, ← hj'.2]
        refine ih ht hd' hg hk hi'.1 hj'.1 ?_
        rintro ⟨ci,cj,r,hr',hr''⟩
        exact hb ⟨by simp [refs, ci, ia.symm, ib.symm],
          by simp [refs, cj, ja.symm, jb.symm],
          r,List.mem_cons_of_mem _ hr',hr''⟩
      exact ⟨h.trial_ok he (next _ _ (.inl ⟨rfl,rfl⟩) _ _ _) hg once (.inl ⟨rfl,rfl⟩) hp eq,
        h.trial_ok he (next _ _ (.inr ⟨rfl,rfl⟩) _ _ _) hg (fun hb ha => once ha hb)
          (.inr ⟨rfl,rfl⟩) (hp.trans (.swap _ _ _)) eq⟩

#print axioms Active.avoid_ok

end TableSearch
end KnuthNet
