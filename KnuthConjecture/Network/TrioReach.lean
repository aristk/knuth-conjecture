import KnuthConjecture.Network.TrioClean

set_option autoImplicit false

/-! # Changes of the common bit still reach a conjunction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem MainCase.sees (h : MainCase σ n a) (hx : σ.Dom x) (hy : σ.Dom y)
    (diff : x ≠ y) : KnuthNet.sees n.G n.v x y := by
  apply Classical.byContradiction
  intro no
  have lab := h.fit.run.labels hx hy (fun g hg hc =>
    ⟨Classical.byContradiction fun e => no ⟨g,hg,hc,g.a,.inl rfl,e⟩,
      Classical.byContradiction fun e => no ⟨g,hg,hc,g.b,.inr rfl,e⟩⟩)
  apply h.asymmetric
  refine ⟨_,difference_direction hx hy,?_,_,lab,?_⟩
  · intro he
    exact diff (funext fun k => bxor_false145 (congrFun he k))
  intro i hi
  exact (h.reads _ hi).2.diff hx hy

theorem Drops.fit {d : Nat} (h : Drops σ.Dom (target σ) n i d) (ht : Fit σ n)
    (hi : i ∈ n.X) : ∃ m, Fit σ m ∧ m.price + d + 1 ≤ n.price := by
  obtain ⟨m,run,mx,read,fee⟩ := h
  refine ⟨m,⟨ht.inst,run,?_⟩,?_⟩
  · intro j hj
    have old := ht.atoms _ (List.mem_of_mem_erase (mx ▸ hj))
    have same := Same.of_eq (f := wire m.v j) (g := wire n.v j) (read j hj)
    rcases atom_iff.mp old with hf | ⟨k,hk,eq⟩
    · exact atom_iff.mpr (.inl (same.fixed hf))
    exact atom_iff.mpr (.inr ⟨_,hk,same.trans eq⟩)
  have := List.length_pos_of_mem hi
  rw [Net.price,Net.price,mx,List.length_erase_of_mem hi];omega

namespace TrioProject
variable (h : TrioProject σ τ n a q i j u r k m)
include h

theorem reach (free : FreeAt τ.Dom (target τ) m.v (m.X.erase i) i) :
    ReachesAnd τ.Dom m.v m.X m.G i := by
  obtain ⟨y,hy,_,eq,diff⟩ := free _ (base τ)
  have ne : τ.x0 ≠ y := fun e => diff (by rw [e])
  have seen := h.sees (h.sub.dom _ (base τ)) (h.sub.dom _ hy) ne
  have side : Same τ.Dom (k.port j) (k.port i) := by
    rw [Net.port,Net.port,h.one.values];exact h.clash.symm
  exact ⟨_,_,base τ,hy,fun l hl he => eq _ ((List.mem_erase_of_ne he).mpr hl),
    h.two.sees side (base τ) hy (h.one.sees (h.merge h.sub h.clash) (base τ) hy seen)⟩

theorem impossible (hd : τ.Fp.length < σ.Fp.length) (hc : bill σ τ ≤ 6)
    (hi : ¬AndInput n i) (hj : ¬AndInput n j)
    (free : FreeAt τ.Dom (target τ) m.v (m.X.erase i) i) : False := by
  have := h.big
  have := h.fee
  have := h.price
  unfold bill at hc
  obtain ⟨_,fit,fee⟩ := (h.run.free_reach h.live h.normal (varies_large h.sub.inst (by omega))
    h.names h.degree (h.linear hi hj) free (h.reach free)).fit h.after h.names
  have := h.lowerIH.large fit (by omega) hd
  omega

end TrioProject
end KnuthNet
