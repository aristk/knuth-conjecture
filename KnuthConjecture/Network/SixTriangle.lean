import KnuthConjecture.Network.OneTriangle
import KnuthConjecture.Network.SixPair

set_option autoImplicit false

/-! # The location of the triangular pair at potential eighteen -/

namespace KnuthNet.TableSearch

open KnuthMatrix

variable {D : Domain} {s : Sig} {U R : List Nat} {G : Program} {o t i j m : Nat}
  {e : Samples D s t} {v : Values} {f : Nat → Nat}

theorem Active.joined (h : Active D s U G v o) (he : Displays e v U f) (hm : G.length ≤ m)
    (hu : U.Perm (i :: j :: R)) (hi : (refs G o).count i = 1) (hj : (refs G o).count j = 1)
    (ht : apartSearch t m (tag true (f i) :: tag true (f j) ::
      (R.map f).map (tag false)) = false) : Siblings G o i j := by
  apply Classical.byContradiction
  intro hn
  let M (k) := decide (k = i ∨ k = j)
  have sep : Separate M G o := by
    refine ⟨?_,?_,?_⟩
    · intro k hk
      rcases of_decide_eq_true hk with rfl | rfl <;> omega
    · intro g hg
      have := h.different g hg
      simp only [M, decide_eq_false_iff_not]
      apply Classical.or_iff_not_imp_left.mpr
      intro hh
      have hh := Classical.byContradiction hh
      intro he
      apply hn
      refine ⟨hi,hj,g,hg,?_⟩
      rcases hh with hh | hh <;> rcases he with he | he <;> grind
    intro g hg
    apply decide_eq_false_iff_not.mpr
    intro e
    apply h.chain.sep (i := g.dst) _ (mem_ids.mpr ⟨_,hg,rfl⟩)
    exact hu.mem_iff.mpr (by simp; grind)
  have nd := hu.nodup_iff.mp h.nd
  obtain ⟨na,nb⟩ := List.nodup_cons.mp nd
  have hh (k) (hk : k ∈ R) : encode M f k = tag false (f k) := by
    have ne : k ≠ i := fun e => na (List.mem_cons_of_mem _ (e ▸ hk))
    have ne' : k ≠ j := fun e => (List.nodup_cons.mp nb).1 (e ▸ hk)
    simp [encode,M,ne,ne']
  have eq := h.apart_ok he hm (hu.map (encode M f)).symm sep
  rw [List.map_cons,List.map_cons,List.map_congr_left hh] at eq
  simp only [List.map_map,Function.comp_def] at ht
  simp [encode,M,ht] at eq

end KnuthNet.TableSearch

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {σ : State145}

theorem Equality.mounted_eighteen {n : Net} {a : Nat → Nat} (h : Equality σ n a)
    (hp : phi11 σ = 18) (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (ht : ¬TriangleFree σ) :
    ∃ u i j, Mounted σ n a u i j := by
  have hi := h.inst
  have hq : 18 ≤ phi11 σ := by omega
  have he := hp
  rw [phi11,hi.noAux] at he
  have := phi_le h.fit.inst
  have hd : σ.Fp.length = 5 := by omega
  have hm : σ.Re.length = 6 := by omega
  obtain ⟨i,hi',j,hj,u,hg,hr,di,dj⟩ := h.unique_triangle hq (by omega) ht
  have hu := (List.nodup_cons.mp (hr.nodup_iff.mp hi.normal.Renodup)).1
  have hl := hr.length_eq
  rw [List.length_cons,List.length_map] at hl
  have hv := h.price
  have hv' : n.gates = 7 := by unfold Net.price at hv; omega
  obtain ⟨G,v,o,H⟩ := h.unfolded (by unfold Net.surplus; omega)
  have ne : i ≠ j := by intro e; have := hg.rel.nd; simp [e] at this
  let R := (n.X.erase i).erase j
  have hU : n.X.Perm (i :: j :: R) := (List.perm_cons_erase hi').trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hj)).cons _)
  have hL : σ.Re.Perm (u :: a i :: a j :: R.map a) := hr.trans ((hU.map a).cons _)
  obtain ⟨b,c,hc⟩ := orientation σ
  let p := xor b (triple σ u (a i) (a j))
  let T := neg p (column 0 ^^^ column 1)
  obtain ⟨f,hf⟩ := Six.label_list (hL.nodup_iff.mp hi.normal.Renodup)
    (V := T :: Seven.five) (by rw [← hL.length_eq,hm]; rfl)
  have perm : (T :: Seven.five).Perm (σ.Re.map f) := hf ▸ (hL.map f).symm
  have h1 : f u = T ∧ f (a i) = column 0 ∧ f (a j) = column 1 ∧
      (R.map a).map f = [2,3,4].map column := by
    simpa only [Seven.five,List.map_cons,List.cons.injEq] using hf
  obtain ⟨fu,fi,fj,hf'⟩ := h1
  have free := h.free (by omega)
  obtain ⟨e,he'⟩ := hc.table h.fit.inst f perm (by
    intro k hk
    obtain ⟨w,hw,hs⟩ := free.oriented b (fun t => (f t).testBit k)
    refine ⟨w,hw,?_⟩
    intro t ht
    rcases List.mem_cons.mp (hr.mem_iff.mp ht) with rfl | ht
    · exact Three.code_pair hg.rel hw hk hs (List.mem_map_of_mem hi')
        (List.mem_map_of_mem hj) (by rw [fi,fj]; exact fu)
    exact hs _ ht)
  have displays : Displays e v n.X (f ∘ a) := fun t ht =>
    (he' _ (h.read_real (List.mem_map_of_mem ht))).same (H.value _ ht)
  have sib := H.active.joined displays (m := 7) (by rw [H.length,hv']; omega) hU
    ((H.degree i hi').trans di) ((H.degree j hj).trans dj) (by
      rw [Function.comp_apply,Function.comp_apply,fi,fj,← List.map_map,hf']
      exact Six.joined p c)
  exact ⟨u,i,j,hi',hj,hg,hu,di,dj,H.and_pair h (by omega) (by omega) (by omega) hi' hj sib⟩

#print axioms Equality.mounted_eighteen

end KnuthNet
