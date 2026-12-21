import KnuthConjecture.Network.FaceNet

set_option autoImplicit false

/-! # The four-dimensional triangle has a private AND pair -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

open TableSearch

namespace Five

theorem joined (p c : Bool) :
    apartSearch (goal c (neg p (column 0 ^^^ column 1) :: four)) 4
      (tag true (column 0) :: tag true (column 1) :: ([2,3].map column).map (tag false)) = false := by
  cases p <;> cases c <;> decide +kernel

end Five

namespace FaceNet
variable (h : FaceNet σ n a)
include h

theorem tiny (hd : σ.Fp.length = 4) (hm : σ.Re.length = 5) (hn : ¬Relates σ σ.Re) :
    Aligned σ ∧ ∃ u i j, Mounted σ n a u i j := by
  have hi := h.inst
  have hp : phi11 σ = 14 := by rw [phi11,hi.noAux,hd,hm]; decide
  obtain ⟨hl,span,u,x,y,he,hr⟩ := five_witness hi hd hm hn h.opt h.basic h.reads
    (by have := h.price; omega)
  refine ⟨hl,?_⟩
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp (he.sub hr x (by simp))
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (he.sub hr y (by simp))
  have hg := he.direct_one hi (by omega)
  have hu := (List.nodup_cons.mp (hr.nodup_iff.mp hi.normal.Renodup)).1
  have di := (h.once hi' hg hu).1
  have dj := (h.once hj hg.swap hu).1
  have hl := hr.length_eq
  rw [List.length_cons,List.length_map] at hl
  have hv := h.price
  have hv' : n.gates = 4 := by unfold Net.price at hv; omega
  obtain ⟨G,v,o,H⟩ := h.reads.unfolded h.opt h.basic h.varies (by unfold Net.surplus; omega)
  have ne : i ≠ j := by intro e; have := hg.rel.nd; simp [e] at this
  let R := (n.X.erase i).erase j
  have hU : n.X.Perm (i :: j :: R) := (List.perm_cons_erase hi').trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hj)).cons _)
  have hL : σ.Re.Perm (u :: a i :: a j :: R.map a) := hr.trans ((hU.map a).cons _)
  obtain ⟨b,c,hc⟩ := orientation σ
  let p := xor b (triple σ u (a i) (a j))
  let T := neg p (column 0 ^^^ column 1)
  obtain ⟨f,hf⟩ := Six.label_list (hL.nodup_iff.mp hi.normal.Renodup)
    (V := T :: Five.four) (by rw [← hL.length_eq,hm]; rfl)
  have perm : (T :: Five.four).Perm (σ.Re.map f) := hf ▸ (hL.map f).symm
  have h1 : f u = T ∧ f (a i) = column 0 ∧ f (a j) = column 1 ∧
      (R.map a).map f = [2,3].map column := by
    simpa only [Five.four,List.map_cons,List.cons.injEq] using hf
  obtain ⟨fu,fi,fj,hf'⟩ := h1
  have free := freeOn_of_ann (σ := σ) (B := n.X.map a)
    (by simpa only [List.map_map,Function.comp_def,Spans] using span) (by rw [List.length_map]; omega)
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
    (he' _ (real_of_mem hi (h.reads _ ht).1)).same (H.value _ ht)
  have sib := H.active.joined displays (m := 4) (by rw [H.length,hv']; omega) hU
    ((H.degree i hi').trans di) ((H.degree j hj).trans dj) (by
      rw [Function.comp_apply,Function.comp_apply,fi,fj,← List.map_map,hf']
      exact Five.joined p c)
  exact ⟨u,i,j,hi',hj,hg,hu,di,dj,H.and_pair_of_span hi h.reads span (by omega) (by omega) (by omega) hi' hj sib⟩

end FaceNet
end KnuthNet
