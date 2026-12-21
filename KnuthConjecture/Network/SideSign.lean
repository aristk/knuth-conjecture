import KnuthConjecture.Network.OldSigns

set_option autoImplicit false

/-! # An exterior sign separates aligned and unaligned inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

theorem IndependentSign.mono {D E : Domain} (h : IndependentSign σ D p)
    (hu : ∀ z, D z → E z) : IndependentSign σ E p := by
  obtain ⟨z,hz,hv⟩ := h.active
  refine ⟨h.mem,⟨_,hu _ hz,hv⟩,?_⟩
  intro l hl ne
  obtain ⟨u,he,eq⟩ := h.sep _ hl ne
  exact ⟨_,hu _ he,eq⟩

theorem IndependentSign.flip (h : IndependentSign σ (ExteriorShift σ τ n f [u,i,j]) p) :
    IndependentSign σ (ExteriorShift σ τ n f [u,j,i]) p :=
  h.mono (fun _ hz => ⟨hz.1,fun _ e => hz.2 _ (((List.Perm.swap _ _ []).cons u).mem_iff.mp e)⟩)

theorem Singles.flip (h : Singles σ τ [u,i,j]) : Singles σ τ [u,j,i] :=
  fun _ e => h _ (((List.Perm.swap _ _ []).cons u).mem_iff.mp e)

theorem Unblocked.flip (h : Unblocked σ τ n f [u,i,j]) : Unblocked σ τ n f [u,j,i] :=
  fun _ hz => h _ ⟨hz.1,fun _ hl he =>
    hz.2 _ hl (fun e => he (((List.Perm.swap _ _ []).cons u).mem_iff.mp e))⟩

namespace Shadow
variable (h : Shadow σ τ n a m d f)
include h

theorem outside_sign (hs : Sub σ τ) (old : τ.Re ⊆ σ.Re)
    (hb : ∀ z, Shift τ z → ClearAt σ τ n f z)
    (hd : Direct τ u i j) (hp : p ∈ τ.Re) (he : SingleSign σ τ p) (np : p ∉ [u,i,j]) :
    IndependentSign σ (ExteriorShift σ τ n f [u,i,j]) p := by
  apply independent_of_shifts h.inst h.clean hs old hp he (fun _ hz => hz.1.shift)
  · obtain ⟨z,hz,ho⟩ := (Coordinates.real h.clean).nz p hp
    obtain ⟨w,hw,hf,eq⟩ := hd.clear hz
    exact ⟨_,⟨hb _ hw,hf⟩,(eq _ hp np).trans ho⟩
  intro l hl ne
  by_cases hm : l ∈ [u,i,j]
  · obtain ⟨z,hz,ho⟩ := (Coordinates.real h.clean).nz p hp
    obtain ⟨w,hw,hf,eq⟩ := hd.clear hz
    exact ⟨_,⟨hb _ hw,hf⟩,by simp [hf _ hm,eq _ hp np,ho]⟩
  obtain ⟨z,hz,ho⟩ := (Coordinates.real h.clean).sep p hp l hl ne.symm
  obtain ⟨w,hw,hf,eq⟩ := hd.clear hz
  exact ⟨_,⟨hb _ hw,hf⟩,by rw [eq _ hp np,eq _ hl hm];exact ho⟩

theorem second_sign (hs : Sub σ τ) (old : τ.Re ⊆ σ.Re)
    (hb : Unblocked σ τ n f [p,e,c]) (hd : Direct τ p e c) (he : SingleSign σ τ p)
    (ws : W ⊆ τ.Re) (apart : ∀ l ∈ W, l ∉ [p,e,c]) :
    IndependentSign σ (ExteriorShift σ τ n f W) p := by
  obtain ⟨x,hx,hx'⟩ := hd.left_motion
  obtain ⟨y,hy,hy'⟩ := hd.swap.left_motion
  have ha : ExteriorShift σ τ n f W x := by
    refine ⟨hb _ hx',?_⟩
    intro l hl
    exact hx'.2 _ (ws hl) (apart l hl)
  have hc : ExteriorShift σ τ n f W y := by
    refine ⟨hb.flip _ hy',?_⟩
    intro l hl
    exact hy'.2 _ (ws hl) (fun t => apart _ hl (((List.Perm.swap _ _ []).cons p).mem_iff.mp t))
  apply independent_of_shifts h.inst h.clean hs old hd.mobile.real.1 he (fun _ hz => hz.1.shift)
    ⟨_,ha,hx.second⟩
  intro l hl ne
  by_cases eq : l = e
  · exact ⟨_,hc,by rw [eq,hy.second,hy.rest _ hd.mobile.real.2.1 hd.mobile.distinct.2.2
      hd.mobile.distinct.1];decide⟩
  exact ⟨_,ha,by rw [hx.second,hx.rest _ hl eq ne];decide⟩

end Shadow
end KnuthNet
