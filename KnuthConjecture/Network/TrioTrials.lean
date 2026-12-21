import KnuthConjecture.Network.PairTrial

set_option autoImplicit false

/-! # Both phases of the fixed sign require a sensitive pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem external (hr : Relates ρ [w,c,e]) :
    ∃ p ∈ ρ.Re, p ∉ [w,c,e] ∧ p ≠ a i := by
  have len : 5 ≤ ρ.Re.length := by
    have := rank_le (inst11_of_inst37 h.clean) (L := ρ.Re) (fun _ hz => hz.zero_of_real h.clean)
    have := h.rank
    have := h.six
    apply Nat.le_of_not_gt
    intro small
    exact hr.not_free (independent_free h.clean (by omega))
  apply Classical.byContradiction
  intro no
  have := nodup_length_le145 _ [w,c,e,a i] h.clean.normal.Renodup (by
    intro v hv
    by_cases ev : v = a i
    · simp [ev]
    have : v ∈ [w,c,e] := Classical.byContradiction fun ne => no ⟨_,hv,ne,ev⟩
    exact List.mem_append_left [a i] this)
  simp at this
  omega

theorem vary (hp : p ∈ ρ.Re) (ne : p ≠ a i) (hw : τ.Re.Perm (w::c::e::p::W)) (s : Bits)
    (d : Int) : ∃ x, ρ.Dom x ∧ ((p::W).map (signed s x)).sum % 3 ≠ d % 3 := by
  have nd := hw.nodup_iff.mp h.face.clean.normal.Renodup
  have nn := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
    (List.nodup_cons.mp nd).2).2).2).1
  have pm := h.clean.normal.realSub _ hp
  obtain ⟨k,hk,hp'⟩ := h.clean.normal.nonzero _ pm
  have sep (v) (hv : v ∈ ρ.Re) (nv : p ≠ v) : ∃ z, Shift ρ z ∧ z p ≠ z v := by
    obtain ⟨l,hl,no⟩ := (inst11_of_inst37 h.clean).distinct _ pm _ (h.clean.normal.realSub _ hv) nv
    exact ⟨_,generator ρ hl,no⟩
  apply singleton_vary ⟨_,generator ρ hk,hp'⟩
  intro v hv
  by_cases eq : v = a u
  · have off := (h.cut.shift.mp (generator ρ hk)).2
    exact ⟨_,generator ρ hk,by rw [eq,off,hp'];decide⟩
  by_cases ej : v = a j
  · obtain ⟨z,hz,nz⟩ := sep _ h.kept ne
    exact ⟨_,hz,by rw [ej,← h.same.shift hz];exact nz⟩
  exact sep _ ((h.real_all _).mpr ⟨hw.mem_iff.mpr (by simp [hv]),ej,eq⟩)
    (fun e => nn (e.symm ▸ hv))

theorem trial (hm : Mounted ρ l a w y₁ y₂) (hz : Shift τ z) :
    ∃ y, PairTrial τ w (a y₁) (a y₂) y ∧
      signBit τ y (a y₁) = parityOver [w,a y₁,a y₂] (signBit τ (xorDir ρ.x0 z)) ∧
      y (a u) = xorDir ρ.x0 z (a u) := by
  let L := [w,a y₁,a y₂]
  let d := parityOver L (signBit τ (xorDir ρ.x0 z))
  have hr := hm.direct.rel
  obtain ⟨p,hp,off,ne⟩ := h.external hr
  have sub : L ⊆ τ.Re := fun _ h' => ((h.real_all _).mp (hr.real _ h')).1
  obtain ⟨S,hs⟩ := hr.split sub
  have ps : p ∈ S := by
    have pp := hs.mem_iff.mp ((h.real_all _).mp hp).1
    exact (List.mem_append.mp (show p ∈ L ++ S from pp)).resolve_left off
  have hw := hs.trans ((((List.perm_cons_erase ps).cons _).cons _).cons _)
  obtain ⟨x,hx,nz⟩ := h.vary hp ne hw (xorDir τ.sign z) (-bias τ - signZ d)
  have he (v) : term τ (xorDir x z) v = signed (xorDir τ.sign z) x v := by
    simp [term,signed,signBit,xorDir,Bool.xor_comm (x v) (z v)]
  have phase : parityOver L (signBit τ (xorDir x z)) = d := by
    unfold d signBit xorDir
    simp only [parityOver_xor]
    rw [hr.fixed.eq hx (base ρ)]
  obtain ⟨hf,hg⟩ := h.lifted hm
  obtain ⟨y,test,eq,same⟩ := trials h.face.clean (dom_translate (h.cut.sub _ hx) hz)
    hw hf hg phase (by rw [List.map_congr_left (fun v _ => he v)];exact nz)
  have mem : a u ∈ p :: S.erase p := by
    have pp := hw.mem_iff.mp h.rotate.swap.member
    apply (List.mem_append.mp (show a u ∈ L ++ p :: S.erase p from pp)).resolve_left
    exact fun e => h.outside hm _ e (by simp)
  have xu := (signBit_eq τ (a u)).mp
    (((h.cut _).mp hx).2.trans ((h.cut _).mp (base ρ)).2.symm)
  exact ⟨_,test,eq,by rw [← same _ mem];simp [xorDir,xu]⟩


theorem both (hm : Mounted ρ l a w y₁ y₂) :
    ∃ x y, PairTrial τ w (a y₁) (a y₂) x ∧ PairTrial τ w (a y₁) (a y₂) y ∧
      x (a u) ≠ y (a u) ∧ (x (a y₁) = y (a y₁) → Relates τ [w,a y₁,a y₂]) := by
  obtain ⟨x,hx,ex,ux⟩ := h.trial hm (Shift.origin τ)
  obtain ⟨z,hz,ho,other⟩ := h.cut.other h.face.clean h.rotate.swap.member
  obtain ⟨y,hy,ey,uy⟩ := h.trial hm hz
  have eq : xorDir ρ.x0 (fun _ => false) = ρ.x0 := by funext l;simp [xorDir]
  rw [eq] at ex ux
  refine ⟨_,_,hx,hy,by simp [ux,uy,xorDir,ho],?_⟩
  intro same
  apply Classical.byContradiction
  intro no
  obtain ⟨hd,hb⟩ := other _ (base ρ)
  have he := h.cut.phase hm.direct.rel
    (fun _ e => ((h.real_all _).mp (hm.direct.rel.real _ e)).1) no hd hb
  rw [he,← ex,(signBit_eq τ _).mpr same] at ey
  simp at ey

end TrioProjection
end KnuthNet
