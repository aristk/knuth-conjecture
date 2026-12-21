import KnuthConjecture.Network.BranchCollision

set_option autoImplicit false

/-! # Freely flippable pairs on opposite sides of a collision -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem MainCase.sole_count (h : MainCase σ n a) (hr : r ∈ n.R) :
    (n.soleInputs r).length ≤ 1 := by
  by_cases e : n.soleInputs r = []
  · simp [e]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ e
  have nd : (n.soleInputs r).Nodup := (h.basic.normal.distinct _ hr).filter _
  exact nodup_length_le145 _ [i] nd (fun _ hm => List.mem_singleton.mpr (h.sole hr hm hi))

namespace AuxFace
variable (h : AuxFace σ n a q t p)
include h

theorem cancelled (hc : cost11 σ t p b = 6) (pair : PairAt σ t i j) :
    ∃ k, k ∈ pairZ145 (sect145 σ t p b) := by
  by_cases e : rep145 (sect145 σ t p b) i ∈ pairZ145 (sect145 σ t p b)
  · exact ⟨_,e⟩
  have hn := (pair.other h.inst h.pivot h.odd).mpr e
  rw [pairZ_swap_distinct145 h.fit.inst.pre h.fit.inst.distinct t h.pivot b] at hn
  have := List.length_pos_of_mem hn
  have he := cost_exact11 h.fit.inst t h.pivot b
  dsimp only at he
  exact List.exists_mem_of_length_pos (by omega)

theorem free_pair (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 3 ≤ saving n q r)
    (hc : cost11 σ t p b = 6) (hz : u ∈ pairZ145 (sect145 σ t p b))
    (pair : PairAt σ t i j) (eq : rep145 (sect145 σ t p b) i = u) : FlipPair σ i j := by
  obtain ⟨m,fit,_,_,_,fee⟩ := h.projected hs hr (b := b) (by omega)
  obtain ⟨hu,hn⟩ := (mem_cancel_iff h.inst h.pivot).mp hz
  have := h.big
  have := h.price
  have := h.rank b
  unfold cost11 at hc
  exact pair.free h.inst h.linear h.pivot h.odd eq.symm
    (h.lowerIH.free_zero fit (by omega) (by omega) (by omega) hu hn)

theorem unique_read (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 4 ≤ saving n q r ∨ (3 ≤ saving n q r ∧ q ∉ r))
    (hp : q ∈ n.P) (pair : PairAt σ t i j)
    (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a) : False := by
  by_cases e : 3 ≤ n.d q
  · exact h.one_read e pair hi hj
  have lower : 2 ≤ n.d q := by
    have := List.count_pos_iff.mpr (h.fit.run.lin.square.det.mem h.aux)
    have := List.count_pos_iff.mpr hp
    rw [Net.d,Net.L,List.count_append]
    omega
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  have val := (h.value.trans (pair.form h.linear)).trans ((h.reads _ hx).2.xor (h.reads _ hy).2).symm
  obtain ⟨k,run,kx,kv,kg,ke,_,fee,hy',_,up,_⟩ :=
    (hs.pivot h.fit.run hr).install_at h.fit.run (h.basic.normal.distinct _ (hs.row hr)) hx hy val
  have low := h.opt.low _ run (h.opt.src.inherit kv (fun _ e => kx ▸ e))
  have off : q ∉ r := by
    intro hm
    have hw := hw.resolve_right (fun k => k.2 hm)
    have := List.count_pos_iff.mpr hm
    have := h.sole_count (hs.row hr)
    have he := hs.count h.basic hr
    change saving n q r + 2 + r.count q = r.length + (n.soleInputs r).length + n.d q at he
    omega
  have := up off
  obtain ⟨m,hm,mv,gl⟩ := h.redesign run kx kv kg ke
    (by have := h.basic.normal.wide _ (hs.row hr);omega)
  have ey := gl.keep _ hy' (by omega)
  have mx := gl.inputs.trans kx
  exact hm.no_pair_sum ey (by rw [gl.degree (List.mem_append_right _ ey)];omega)
    (mx.symm ▸ hx) (mx.symm ▸ hy) (fun e => pair.ne h.pivot h.odd (congrArg _ e))
    (by rw [Net.port,mv];exact val)

theorem on_side (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 4 ≤ saving n q r ∨ (3 ≤ saving n q r ∧ q ∉ r))
    (hp : q ∈ n.P) (hc : cost11 σ t p b = 6) (pair : PairAt σ t i j) :
    ∃ x ∈ n.X, ∃ l, PairAt σ t (a x) l ∧ FlipPair σ (a x) l ∧ l ∉ n.X.map a ∧
      ∀ v, σ.Dom v → (signBit σ v (a x) ≠ signBit σ v l ↔ t v = b) := by
  obtain ⟨k,hk⟩ := h.cancelled hc pair
  have km := ((mem_cancel_iff h.inst h.pivot).mp hk).1
  have old := ((mem_nz145 (sect145 σ t p b) _).mp ((mem_reps145 _ _).mp km).1).1
  obtain ⟨l,pl,ek⟩ := PairAt.of_cancel h.inst h.odd hk (real_of_mem h.inst old)
    (colEq_refl145 _ _ _)
  have read : ∃ w ∈ n.X.map a,
      colEq145 (σ.Fp.erase p) (pivotDirection t σ.dir p) w k = true := by
    rcases h.read hs hr (by omega) pl with he | he
    · exact ⟨_,he,colEq_refl145 _ _ _⟩
    exact ⟨_,he,pl.swap.equal h.pivot h.odd⟩
  obtain ⟨w,hm,ec⟩ := read
  obtain ⟨s,ps,es⟩ := PairAt.of_cancel h.inst h.odd hk (h.read_real hm) ec
  have move := h.free_pair hs hr (by omega) hc hk ps es
  have off : s ∉ n.X.map a := fun e => h.unique_read hs hr hw hp ps hm e
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  refine ⟨_,hv,_,ps,move,off,?_⟩
  intro x hx
  have erased : rep145 (sect145 σ t p b) (a v) ∈ pairZ145 (sect145 σ t p b) := es ▸ hk
  by_cases e : t x = b
  · have ne := (ps.cancels h.inst h.pivot h.odd
      ((cut_dom11 h.fit.inst h.linear h.pivot h.odd b x).mpr ⟨hx,e⟩)).mp erased
    exact iff_of_true ne e
  have other := ps.cancels h.inst h.pivot h.odd
    ((cut_dom11 h.fit.inst h.linear h.pivot h.odd (!b) x).mpr ⟨hx,Bool.eq_not_of_ne e⟩)
  exact iff_of_false (fun ne => (ps.other h.inst h.pivot h.odd).mp (other.mpr ne) erased) e

end AuxFace
end KnuthNet
