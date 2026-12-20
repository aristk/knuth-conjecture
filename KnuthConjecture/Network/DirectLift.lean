import KnuthConjecture.Network.PortStep

set_option autoImplicit false

/-! # The presence of one direct summand suffices for all triangles -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {u i j t k r : Nat} {b : Bool} {W : List Nat} {z : Bits}

def HasDirect (σ : State145) : Prop := ∃ u i j, Direct σ u i j

theorem Direct.at_name (h : Direct σ u i j) (ht : t ∈ [u,i,j]) :
    ∃ k r, Direct σ t k r := by
  simp at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨_,_,h⟩
  · exact ⟨_,_,h.turn⟩
  exact ⟨_,_,h.swap.turn⟩

theorem Direct.of_group (h : Direct σ u i j) (hi : Inst37 σ)
    (ht : t ∈ [u,i,j]) (hr : Relates σ [t,k,r]) : Direct σ t k r := by
  obtain ⟨_,_,hd⟩ := h.at_name ht
  rcases hd.unique hi hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hd
  exact hd.swap

theorem Slice.zero (h : Slice σ τ W u i j b) (hz : Shift τ z) : z i = false := by
  have eq := (signBit_eq σ i).mp (((h.dom _).mp (dom_translate (base τ) hz)).2.trans
    ((h.dom _).mp (base τ)).2.symm)
  exact Bool.xor_right_inj.mp (eq.trans (Bool.xor_false _).symm)

theorem Slice.flip (h : Slice σ τ W u i j b) (hd : Direct σ u i j)
    (hw : σ.Re.Perm (u::i::j::W)) (hk : k ∈ W) (hr : r ∈ W)
    (hf : FlipPair τ k r) : FlipPair σ k r := by
  obtain ⟨v,hv,ek,er,rest⟩ := hf
  have nd := List.nodup_cons.mp (h.real ▸ h.clean.normal.Renodup : (j :: W).Nodup)
  have ej := rest j (by rw [h.real]; simp) (fun e => nd.1 (e.symm ▸ hk)) (fun e => nd.1 (e.symm ▸ hr))
  have hz := hv.lift h.view.sub
  have eu := hd.rel.pair.dir (coordinateEvaluation_boolLinear _) hz
  rw [h.zero hv,ej,Bool.false_xor] at eu
  refine ⟨v,hz,ek,er,?_⟩
  intro l hl hn hn'
  rcases List.mem_cons.mp (hw.mem_iff.mp hl) with rfl | ht
  · exact eu.symm
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h.zero hv
  exact rest _ (by rw [h.real]; exact ht) hn hn'

theorem Slice.lift_direct (h : Slice σ τ W u i j b) (hd : Direct σ u i j)
    (hw : σ.Re.Perm (u::i::j::W)) (ht : t ∈ W) (hr : Relates σ [t,k,r])
    (hi : Inst37 σ) (hp : Direct τ t k r) : Direct σ t k r := by
  obtain ⟨hk,hr'⟩ := hd.closed hi hw _ ht _ _ hr
  exact ⟨hr,h.flip hd hw hk ht hp.left,h.flip hd hw hr' ht hp.right⟩

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {u i j t : Nat} {W : List Nat}

theorem Equality.touch (h : Equality σ n a) (hf : FlipPair σ i j) :
    i ∈ n.X.map a ∨ j ∈ n.X.map a := by
  obtain ⟨z,hz,hi,_,rest⟩ := hf
  apply Classical.byContradiction
  intro hn
  obtain ⟨v,hv,he,_⟩ := chart_shift (σ := σ) hz
  have eq : v = zerosM145 σ.Fp.length := by
    apply h.span _ hv
    intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    have hm := List.mem_map_of_mem (f := a) hq
    exact (he _).trans (rest _ (h.read_real hm) (fun e => hn (.inl (e ▸ hm)))
      (fun e => hn (.inr (e ▸ hm))))
  rw [← he i,eq,dotB_zerosM_right145] at hi
  contradiction

theorem Equality.direct_read (h : Equality σ n a) (hp : 18 ≤ phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (hd : Direct σ u i j)
    (ht : t ∈ [u,i,j]) : ∃ W v q r, DirectRead σ n a W v q r ∧ t ∈ [v,a q,a r] := by
  have visit (u i j) (hd : Direct σ u i j) (ht : t ∈ [u,i,j])
      (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a) :
      ∃ W v q r, DirectRead σ n a W v q r ∧ t ∈ [v,a q,a r] := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
    obtain ⟨W,hw⟩ := hd.rel.remainder
    exact ⟨_,_,_,_,⟨h,hp,hk,hq,hr,hd,hw⟩,ht⟩
  rcases h.touch hd.turn.right with hj | hi
  · rcases h.touch hd.left with hi | hu
    · exact visit _ _ _ hd ht hi hj
    exact visit _ _ _ hd.turn ((List.Perm.swap _ _ _).mem_iff.mp ht) hu hj
  rcases h.touch hd.right with hj | hu
  · exact visit _ _ _ hd ht hi hj
  exact visit _ _ _ hd.swap.turn (by simp at ht ⊢; grind only) hu hi

theorem DirectRead.all_direct (h : DirectRead σ n a W u i j)
    (ip : Below PortStep σ) {k r : Nat} (hr : Relates σ [t,k,r]) : Direct σ t k r := by
  by_cases hm : t ∈ [u,a i,a j]
  · exact h.direct.of_group h.inst hm hr
  have hw := (List.mem_append.mp ((show σ.Re.Perm ([u,a i,a j] ++ W) from h.perm).mem_iff.mp
    (hr.real _ List.mem_cons_self))).resolve_left hm
  obtain ⟨τ,hs⟩ := h.direct.slice h.inst (by have := h.big; omega) h.perm (triple σ u (a i) (a j))
  obtain ⟨m,he,_⟩ := h.smaller hs
  obtain ⟨hk,hr'⟩ := h.direct.closed h.inst h.perm _ hw _ _ hr
  have rel := (hs.view.relation (by simp [hw,hk,hr'] : [t,k,r] ⊆ W)).mpr hr
  obtain ⟨_,_,_,ha,ht⟩ := ip τ hs.clean (by have := hs.rank; omega) m a he t (hs.view.new hw)
    rel.not_isolated
  exact hs.lift_direct h.direct h.perm hw hr h.inst (ha.direct.of_group hs.clean ht rel)

theorem Equality.of_direct (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (ih : Below BalanceStep σ) (ip : Below PortStep σ)
    (hd : HasDirect σ) : Aligned σ ∧ Ports σ n a := by
  obtain ⟨u,i,j,hd⟩ := hd
  obtain ⟨_,_,_,_,hr,_⟩ := h.direct_read (by omega) hk hd List.mem_cons_self
  refine ⟨hr.aligned ih,?_⟩
  intro t ht hn
  obtain ⟨k,r,rel⟩ := triangle_of_linked h.inst ht hn
  obtain ⟨_,_,_,_,hh,hm⟩ := h.direct_read (by omega) hk (hr.all_direct ip rel) List.mem_cons_self
  exact (hh.mounted ih hp).located hm

#print axioms Equality.of_direct

end KnuthNet
