import KnuthConjecture.Network.TripleRow

set_option autoImplicit false

/-! # Exact price for comparing two terms and fixing the third -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

namespace TripleRow
variable (h : TripleRow σ n a q i j u r)
include h

theorem compare (ht : Toll σ τ 4) (he : Same τ.Dom (n.port i) (n.port j))
    (hk : Toll τ ρ 4) (hf : Fixed ρ.Dom (n.port u)) :
    ∃ S P, Step σ ρ n.v n.X n.Y n.R n.P ((n.X.erase u).erase j) (n.Y.erase q) S P 0 ∧
      cost ((n.X.erase u).erase j) (n.Y.erase q) S P + 8 = n.linearCost := by
  obtain ⟨_,_,hm,fee,counts⟩ := h.clear (ht.trans hk).sub (he.restrict hk.sub.dom) hf
  obtain ⟨_,_,ha,fa⟩ := hm.lin.fix hm.holds h.third hf
  obtain ⟨ij,iu,ju⟩ := h.distinct
  obtain ⟨_,_,hb,fb⟩ := ha.lin.join ha.holds ((List.mem_erase_of_ne ju).mpr h.right)
    ((List.mem_erase_of_ne iu).mpr h.left) ij.symm (he.symm.restrict hk.sub.dom)
  have := counts u (by simp)
  exact ⟨_,_,⟨hm.trans (ha.trans hb),(ht.trans hk).mono (by unfold Net.linearCost at *;omega)⟩,
    by omega⟩

theorem no_both (ht : Toll σ τ 7) (fi : Fixed τ.Dom (n.port i)) (fj : Fixed τ.Dom (n.port j))
    (hk : Toll τ ρ 4) (hf : Fixed ρ.Dom (n.port u)) : False := by
  have toll := ht.trans hk
  have ai := fi.restrict hk.sub.dom
  have aj := fj.restrict hk.sub.dom
  obtain ⟨R,P,hm,fee,counts⟩ := h.clear toll.sub (ai.same aj) hf
  obtain ⟨ij,iu,ju⟩ := h.distinct
  have tr := Toll.refl toll.sub.inst
  obtain ⟨_,_,ha,ka⟩ := hm.lin.fix_at hm.holds h.third tr hf
  obtain ⟨_,_,hb,kb⟩ := ha.move.lin.fix_at ha.move.holds ((List.mem_erase_of_ne iu).mpr h.left) tr ai
  obtain ⟨S,Q,hc,fc⟩ := hb.move.lin.fix hb.move.holds
    ((List.mem_erase_of_ne ij.symm).mpr ((List.mem_erase_of_ne ju).mpr h.right)) aj
  have cu := counts u (by simp)
  have ci := counts i (by simp)
  have cj := counts j (by simp)
  have fa := ha.toll.price
  have fb := hb.toll.price
  rw [← ka i iu] at fb
  rw [← kb j ij.symm,← ka j ju] at fc
  unfold bill at fa fb
  have step : Step σ ρ n.v n.X n.Y n.R n.P _ _ _ _ 0 :=
    ⟨hm.trans (ha.move.trans (hb.move.trans hc)),toll.mono (by unfold Net.linearCost at *;omega)⟩
  obtain ⟨W,hh⟩ := h.multi step (show [i,j,u] ⊆ n.X by simp [h.left,h.right,h.third])
    (by simp [ij,iu,ju]) (by simp) (by simp [ai,aj,hf])
  have := hh.tight
  have := toll.price
  have := phi_even11 σ
  have := phi_even11 ρ
  unfold margin at *
  unfold bill at *
  omega

theorem rate : ∃ τ ρ, Toll σ τ 4 ∧ Same τ.Dom (n.port i) (n.port j) ∧
    Toll τ ρ 4 ∧ Fixed ρ.Dom (n.port u) := by
  obtain ⟨τ,rate⟩ := pairToll h.fit.inst (h.fit.atoms _ h.left) (h.fit.atoms _ h.right)
  have hs : Sub σ τ := rate.elim (fun h => h.1.sub) (fun h => h.1.sub)
  obtain ⟨ρ,hk,hf⟩ := atomToll hs.inst (hs.atoms _ (h.fit.atoms _ h.third))
  rcases rate with ⟨ht,he⟩ | ⟨ht,fi,fj⟩
  · exact ⟨_,_,ht,he,hk,hf⟩
  exact (h.no_both ht fi fj hk hf).elim

end TripleRow
end KnuthNet
