import KnuthConjecture.Network.DirectLift
import KnuthConjecture.Network.SignCut

set_option autoImplicit false

/-! # Exact restrictions outside a triangle

Fixing an isolated sign keeps all the other directions distinct. If a
triangle becomes a direct summand, its two shifts already work upstairs.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {i j u t p : Nat} {b : Bool}

structure IsolatedCut (σ τ : State145) (t : Nat) (b : Bool) : Prop where
  inst : Inst37 σ
  clean : Inst37 τ
  cut : SignCut σ τ t b
  real : ∀ i, i ∈ τ.Re ↔ i ∈ σ.Re ∧ i ≠ t
  price : phi11 τ = phi11 σ - 4
  rank : τ.Fp.length + 1 = σ.Fp.length

theorem Isolated.primary (h : Isolated σ t) (hi : Inst37 σ) (hm : t ∈ σ.Re)
    (hp : 18 ≤ phi11 σ) (hv : p ∈ σ.Fp) (ho : σ.dir p t = true) (b : Bool) :
    IsolatedCut σ (cut11 σ (input11 t) p b) t (xor (σ.sign t) b) := by
  obtain ⟨mem,hz,hc⟩ := primary_forms_at hi h hm hv ho b
  have he := inst11_of_inst37 hi
  have ht := cut_inst11 he (input11 t) hv b
  refine ⟨hi,inst37_of_inst11 ht (ht.accepts (by omega)) hz,?_,?_,hc,cut_dim11 _ hv b⟩
  · intro x
    rw [cut_dom11 he (l := input11 t) (coordinateEvaluation_boolLinear t) hv ho]
    simp [signBit,xorDir,input11]
  intro j
  rw [mem,List.Nodup.mem_erase_iff hi.normal.Snodup]
  exact ⟨fun e => ⟨real_of_mem hi e.2,e.1⟩,fun e => ⟨e.2,hi.normal.realSub _ e.1⟩⟩

namespace IsolatedCut

variable (h : IsolatedCut σ τ t b)
include h

theorem flip (hf : FlipPair τ i j) : FlipPair σ i j := by
  obtain ⟨z,hz,ei,ej,rest⟩ := hf
  obtain ⟨hz',et⟩ := h.cut.shift.mp hz
  refine ⟨z,hz',ei,ej,?_⟩
  intro l hl ne ne'
  by_cases e : l = t
  · exact e.symm ▸ et
  exact rest _ ((h.real _).mpr ⟨hl,e⟩) ne ne'

theorem lift (hr : Relates σ [u,i,j]) (hd : Direct τ u i j) : Direct σ u i j :=
  ⟨hr,h.flip hd.left,h.flip hd.right⟩

theorem triple (ht : Isolated σ t) (hr : Relates σ [u,i,j]) :
    Relates τ [u,i,j] := by
  refine ⟨hr.nd,?_,fun _ hp => hr.direction ((h.cut.shift.mp (generator τ hp)).1)⟩
  intro l hl
  refine (h.real _).mpr ⟨hr.real _ hl,?_⟩
  rintro rfl
  simp at hl
  rcases hl with rfl | rfl | rfl
  · exact hr.not_isolated ht
  · exact (hr.perm (.swap _ _ _)).not_isolated ht
  exact (hr.perm (List.perm_middle (l₁ := [u,i]) (l₂ := []))).not_isolated ht

end IsolatedCut
end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix KnuthEquality

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {i q p t : Nat} {b : Bool}

theorem Below.equality (ih : Below Lower σ) (ir : Below FullRank σ)
    (hi : Inst37 τ) (hd : τ.Fp.length < σ.Fp.length) (hp : 16 ≤ phi11 τ)
    (hm : Fit τ m) (he : (m.price : Int) + 6 ≤ phi11 τ) :
    ∃ k d, Equality τ k d ∧ k.price = m.price ∧ k.X = m.X ∧ k.v = m.v := by
  have := ih.large hm (by omega) hd
  obtain ⟨k,ho,hb,hv,hx,hf⟩ := (ih.same hm (by omega) hd (by omega)).basic_same
    (nonconstant hi (by omega))
  obtain ⟨d,ha⟩ := ho.src.reads
  exact ⟨k,d,⟨hi,hp,by omega,ho,hb,ha,fun _ hu hh => ih _ hu (by omega),
    fun _ hu hh => ir _ hu (by omega)⟩,hv,hx,hf⟩

theorem Equality.isolated_strict (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (ip : Below PortStep σ) (ht : ¬TriangleFree σ) (hn : ¬HasDirect σ)
    (hs : IsolatedCut σ τ t b) (hi : Isolated σ t) : Strict τ := by
  intro m hm
  have := hs.price
  have hd : τ.Fp.length < σ.Fp.length := Nat.le_of_eq hs.rank
  apply Int.le_of_not_gt
  intro he
  obtain ⟨k,d,eq,_⟩ := h.lowerIH.equality h.rankIH hs.clean hd (by omega) hm (by omega)
  obtain ⟨u,i,j,hr⟩ := exists_triple h.inst ht
  have hh := hs.triple hi hr
  obtain ⟨_,_,_,g,hu⟩ := ip τ hs.clean hd k d eq u (hh.real _ List.mem_cons_self) hh.not_isolated
  exact hn ⟨_,_,_,hs.lift hr (g.direct.of_group hs.clean hu hh)⟩

#print axioms Equality.isolated_strict

end KnuthNet
