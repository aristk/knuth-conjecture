import KnuthConjecture.Network.ShiftedArm

set_option autoImplicit false

/-! # Testing either phase of a triangle arm through an exterior sign -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}


theorem _root_.KnuthChart.Face.aligned_phase (hf : Face σ τ t b)
    (hd : Direct τ u i j) (c : Bool) : ∃ v, σ.Dom v ∧ v i = c ∧ signBit σ v j = signBit σ v u := by
  have hm := hf.mobile hd
  obtain ⟨x,hx,hb⟩ := hf.other hd.rel
  obtain ⟨ha,hb'⟩ := (hf.dom _).mp (base τ)
  obtain ⟨w,hw,hw',eq',_⟩ := hm.align hf.linear ha hb'
  obtain ⟨v,hv,hv',eq,_⟩ := hm.align hf.linear hx hb
  have ne := hf.phase hd.rel ((hf.dom _).mpr ⟨hw,hw'⟩) hv hv' eq' eq
  by_cases e : v i = c
  · exact ⟨_,hv,e,eq⟩
  exact ⟨_,hw,by rw [Bool.eq_not_of_ne ne.symm,Bool.eq_not_of_ne e,Bool.not_not],eq'⟩

theorem independent_test (hf : Face σ τ t b) (hd : Direct τ u i j)
    (hy : Motion σ t j u y) (hk : IndependentSign σ (ExteriorShift σ τ n f [u,i,j]) p)
    (c : Bool) : ∃ v, σ.Dom v ∧ v i = c ∧ target σ v ≠ target σ (xorDir v y) := by
  obtain ⟨v,hv,eq,ev⟩ := hf.aligned_phase hd c
  have zero : ExteriorShift σ τ n f [u,i,j] (fun _ => false) :=
    ⟨ClearAt.zero _ _ _ _,fun _ _ => rfl⟩
  have add : ∀ z, ExteriorShift σ τ n f [u,i,j] z → ∀ w, ExteriorShift σ τ n f [u,i,j] w →
      ExteriorShift σ τ n f [u,i,j] (xorDir z w) :=
    fun _ h _ g => ⟨h.1.add g.1 hf.sub.dom,fun _ he => by simp [xorDir,h.2 _ he,g.2 _ he]⟩
  obtain ⟨w,hw,ne⟩ := hk.vary hf.inst zero add v (-signZ (signBit σ v j))
  have ei := hw.2 i (by simp)
  have ej := hw.2 j (by simp)
  have eu := hw.2 u (by simp)
  have eqj := (signBit_eq σ j (x := xorDir v w) (y := v)).mpr (by simp [xorDir,ej])
  have equ := (signBit_eq σ u (x := xorDir v w) (y := v)).mpr (by simp [xorDir,eu])
  refine ⟨_,dom_translate hv (hw.1.shift.lift hf.sub.dom),by simp [xorDir,ei,eq],fun hn => ne ?_⟩
  rw [← eqj]
  have hm := hf.mobile hd
  exact hy.test hf.inst hm.real.2.2 hm.real.1 hm.distinct.2.1 (eqj.trans (ev.trans equ.symm)) hn

namespace Shadow
variable (h : Shadow σ τ n a m d f)
include h


theorem no_direct (hf : Face σ τ t b) (hm : Mounted τ m d u i j)
    (clear : ∀ z, Shift τ z → ClearAt σ τ n f z)
    (hk : IndependentSign σ (ExteriorShift σ τ n f [u,d i,d j]) p)
    (hg : g ∈ n.G) (hc : g.conj = true) (ha : A ∈ m.G)
    (im : g.image f = some A) (aj : A.reads j)
    (ge : g.reads e) (same : Same σ.Dom (n.port e) (coord (d i))) : False := by
  have mob := hf.mobile hm.direct
  obtain ⟨y,hy⟩ := mob.right
  have hy' := hf.on_plane hy.shift hy.fixed
  have ch := h.channel hm.swap (clear _ hy') hy.first
    (fun l hl => hy.rest _ (hf.old l hl)) hg ha im aj
  obtain ⟨c,block⟩ := Box.blocked_value (h.fit.run.sound _ hg) hc ge
  obtain ⟨s,hs⟩ := same.phase
  obtain ⟨v,hv,ev,ne⟩ := independent_test hf hm.direct hy hk (xor s c)
  have ey := dom_translate hv hy.shift
  have fix := hy.rest _ mob.real.2.1 mob.distinct.2.2 mob.distinct.1
  apply ch.change h.fit.run hy.shift hv ne
  exact block.eq ⟨hv,by simpa [Net.port,wire,coord,ev] using hs v hv⟩
    ⟨ey,by simpa [Net.port,wire,coord,xorDir,ev,fix] using hs _ ey⟩

end Shadow
end KnuthNet
