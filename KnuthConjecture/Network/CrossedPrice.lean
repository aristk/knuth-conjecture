import KnuthConjecture.Network.Crossed

set_option autoImplicit false

/-! # Equalising readings on opposite collisions preserves the potential -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

namespace Crossed
variable {c : Nat} {W : List Nat} (h : Crossed σ n a i j u c W)
include h

theorem impossible : False := by
  obtain ⟨τ,ht,dim,co,dom⟩ := h.plane
  let s := fun l => if l = a i then !σ.sign l else σ.sign l
  obtain ⟨ρ,pr⟩ := co.present ht s (bias σ)
  have sub (x) (hx : ρ.Dom x) := dom x ((pr.points _).mp hx)
  have eq : phi11 ρ = phi11 σ := by
    have := h.perm.length_eq
    simp only [List.length_cons] at this
    rw [pr.phi,phi11,h.inst.noAux,List.length_cons]
    omega
  have ans (x) (hx : ρ.Dom x) : target ρ x = target σ x := by
    obtain ⟨hx',same⟩ := sub _ hx
    have cancel := h.opposite x hx' same
    have zero : term σ x u + term σ x c = 0 := by
      unfold term
      cases hu : signBit σ x u <;> cases hc : signBit σ x c <;>
        simp [hu,hc,signZ] at cancel ⊢
    have flip : term ρ x (a i) = -term σ x (a i) := by
      simp only [term,signBit,xorDir,pr.signs,s,ite_eq_left rfl]
      cases σ.sign (a i) <;> cases x (a i) <;> decide
    have rest : W.map (term ρ x) = W.map (term σ x) := by
      apply List.map_congr_left
      intro l hl
      have ne : l ≠ a i := fun e => (List.nodup_cons.mp
        (List.nodup_append.mp h.nd).2.1).1 (e ▸ hl)
      simp [term,signBit,xorDir,pr.signs,s,ne]
    rw [Bool.eq_iff_iff,target_iff pr.inst,target_iff h.fit.inst,pr.real,
      sum_map_perm_int145 (term σ x) h.perm]
    have := pr.constant
    have et := congrArg signZ same
    change term σ x (a i) = term σ x (a j) at et
    simp only [List.map_cons,List.sum_cons,rest,flip]
    omega
  have incl (x) (hx : ρ.Dom x) := (sub x hx).1
  have run : Runs ρ.Dom (target ρ) n := h.fit.run.sample id incl ans
  have ne : i ≠ j := fun e => (h.disjoint List.mem_cons_self).1 (congrArg _ e)
  have he : Same ρ.Dom (coord (a j)) (coord (a i)) := by
    apply Same.of_phase (b := xor (σ.sign (a i)) (σ.sign (a j)))
    intro x hx
    have lift (s t a b : Bool) : xor s a = xor t b → b = xor (xor s t) a := by
      intro h
      rw [Bool.xor_comm s t,Bool.xor_assoc,h]
      simp
    exact lift _ _ _ _ (sub _ hx).2
  have hp := h.big
  obtain ⟨k,hr,hx,hv,fee,_⟩ := run.identify h.left h.right ne
    (((h.reads _ h.right).2.restrict incl).trans (he.trans ((h.reads _ h.left).2.restrict incl).symm))
    (varies_large pr.inst (by omega))
  have read : Reads ρ k a := by
    intro w hw
    rw [hx] at hw
    refine ⟨pr.names.symm ▸ h.original hw,?_⟩
    rw [Net.port,hv]
    exact (h.reads _ (List.mem_of_mem_erase hw)).2.restrict incl
  have := pr.rank
  have := h.lowerIH.large (read.fit pr.inst hr) (by omega) (by omega)
  have := h.price
  omega

end Crossed

theorem AuxFace.no_collision (h : AuxFace σ n a q t p) (pack : Packed n)
    (hd : 3 ≤ n.d q) (hp : q ∈ n.P) (pair : PairAt σ t i j) : False := by
  obtain ⟨_,_,hs⟩ := h.fit.run.support h.aux
  obtain ⟨r,hr,hw⟩ := h.selected pack hs hd
  have high := Nat.le_trans (by omega : 4 ≤ n.d q + 1) (hs.full h.basic hr hw)
  obtain ⟨_,_,_,_,_,bad⟩ := h.crossed hs hr (.inl high) hp pair (h.six_collision pack hd hp pair)
  exact bad.impossible

end KnuthNet
