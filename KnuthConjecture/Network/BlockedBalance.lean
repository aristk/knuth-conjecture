import KnuthConjecture.Network.Inlet

set_option autoImplicit false

/-! # A balanced instance cannot have two disjoint triangles at a block -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace Stop
variable (h : Stop σ τ n a q t p b g H m f)
include h

theorem inlets (hm : Mounted τ m a u i j) :
    ∃ A B e c, Inlet σ τ n a q t p b g H m f u i j A B e ∧
      Inlet σ τ n a q t p b g H m f u j i A B c := by
  obtain ⟨B,hb,hc,bi,bj⟩ := hm.shared
  obtain ⟨A,ha,im⟩ := List.mem_filterMap.mp (h.prog ▸ hb : B ∈ rewrite f H)
  obtain ⟨e,ae,ei⟩ := Box.reads.preimage im bi
  obtain ⟨c,ac,cj⟩ := Box.reads.preimage im bj
  exact ⟨_,_,_,_,⟨h,hm,ha,hb,hc,im,ae,ei,bj⟩,⟨h,hm.swap,ha,hb,hc,im,ac,cj,bi⟩⟩

end Stop

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

theorem diff (k : Inlet σ τ n a q t p b g H m f u j i A B c) : e ≠ c :=
  fun eq => h.ne (Option.some.inj (h.ei.symm.trans (eq ▸ k.ei)))

theorem direct_large (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (hb : Balanced σ) (eq : e = i) : c ∉ n.X ∧ ¬PrivateWire n c :=
  (h.partner_large hb h.left h.ag h.andA (eq ▸ h.ae) k.ae (eq ▸ k.diff h)).2

theorem spare_of_direct (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (hb : Balanced σ) (eq : e = i) : Spare σ n q H f j := by
  obtain ⟨off,big⟩ := h.direct_large k hb eq
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,_,hp⟩ := k.ordinary no (fun ex => off (ex ▸ k.left))
  exact big hp

theorem distinct_paths
    (hc : C ∈ H) (cg : C.reads g.dst) (ci : f C.dst = some i)
    (hl : B₁ ∈ H) (lg : B₁.reads g.dst) (lj : f B₁.dst = some j) : False := by
  rw [(h.sole hc cg).only _ (h.subG hl) lg] at lj
  exact h.ne (Option.some.inj (ci.symm.trans lj))

end Inlet

namespace Stop
variable (h : Stop σ τ n a q t p b g H m f)
include h

theorem needs_spare (hb : Balanced σ) (hm : Mounted τ m a u i j) :
    ∃ l, a l ∈ [u,a i,a j] ∧ Spare σ n q H f l := by
  obtain ⟨A,B,e,c,hi,hj⟩ := h.inlets hm
  by_cases si : Spare σ n q H f i
  · exact ⟨_,by simp,si⟩
  by_cases sj : Spare σ n q H f j
  · exact ⟨_,by simp,sj⟩
  obtain ⟨C,hc,ce,cg,_⟩ := hi.ordinary si (fun eq => sj (hi.spare_of_direct hj hb eq))
  obtain ⟨T,ht,tc,tg,_⟩ := hj.ordinary sj (fun eq => si (hj.spare_of_direct hi hb eq))
  exact (hi.distinct_paths hc cg (ce ▸ hi.ei) ht tg (tc ▸ hj.ei)).elim

theorem balanced_face (hb : Balanced σ) (ha : Aligned τ) (hp : Ports τ m a) :
    Balanced τ := by
  apply ha.balanced h.face.clean
  apply Classical.byContradiction
  intro ht
  obtain ⟨_,_,_,hr⟩ := exists_triple h.face.clean ht
  obtain ⟨u,i,j,hm,_⟩ := hp _ (hr.real _ List.mem_cons_self) hr.not_isolated
  obtain ⟨w,hw,sw⟩ := h.needs_spare hb hm
  obtain ⟨L,hl⟩ := hm.direct.rel.remainder
  have iso (x) (hx : x ∈ L) : Isolated τ x := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨u',i',j',hm',hx'⟩ := hp _ (hl.mem_iff.mpr (by simp [hx])) hn
    obtain ⟨v,hv,sv⟩ := h.needs_spare hb hm'
    rw [h.one_extra sv sw] at hv
    have nd := List.nodup_append.mp
      (show ([u,a i,a j] ++ L).Nodup from hl.nodup_iff.mp h.face.clean.normal.Renodup)
    exact nd.2.2 _ ((hm.direct.overlap h.face.clean hm'.direct.rel hw hv).mem_iff.mp hx') _ hx rfl
  have := ha.one_triangle h.face.clean hm.direct hl iso
  have := h.face.constant.trans hb.1
  cases e : triple τ u (a i) (a j) <;> simp [e,signZ] at * <;> omega

end Stop
#print axioms Stop.balanced_face
end KnuthNet
