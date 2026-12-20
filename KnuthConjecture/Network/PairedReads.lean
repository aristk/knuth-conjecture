import KnuthConjecture.Network.TriangleProject
import KnuthConjecture.Network.RankFive
import KnuthConjecture.Network.SevenSigns

set_option autoImplicit false

/-! # At index three each unread name is the sum of two reads -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j k : Nat}

theorem Relates.pair (h : Relates σ [k,i,j]) : PairAt σ (input11 k) i j := by
  refine ⟨h.real _ (by simp), h.real _ (by simp), fun t ht => ?_⟩
  have he := h.zero t ht
  simp only [parityOver, List.foldr_cons, List.foldr_nil, Bool.xor_false] at he
  exact (bxor_false145 he).symm

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {B : List Nat} {i j k p u : Nat}

def PairedReads (σ : State145) (B : List Nat) : Prop :=
  ∀ k ∈ σ.Re, k ∉ B → ∃ i ∈ B, ∃ j ∈ B, PairAt σ (input11 k) i j

theorem SevenShape.paired (h : SevenShape σ B) : PairedReads σ B := by
  obtain ⟨u, v, i, j, k, l, t, hp, hb, hu, hv, _⟩ := h
  intro r hr hm
  rcases List.mem_cons.mp (hp.mem_iff.mp hr) with rfl | hr
  · exact ⟨i, hb.mem_iff.mpr (by simp), j, hb.mem_iff.mpr (by simp), hu.pair⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨k, hb.mem_iff.mpr (by simp), l, hb.mem_iff.mpr (by simp), hv.pair⟩
  exact (hm hr).elim

namespace Equality

theorem three_size (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length) :
    n.X.length = σ.Fp.length ∧ 5 ≤ σ.Fp.length ∧ n.surplus = 1 ∧
      phi11 σ = 2 * (σ.Fp.length : Int) + 6 := by
  have := h.large
  have := h.price
  have := h.span.length
  have := h.opt.run.surplus h.basic
  have he : phi11 σ = 2 * (σ.Fp.length : Int) + 6 := by rw [phi11, h.inst.noAux]; omega
  omega

theorem three_triangle (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (hq : 18 ≤ phi11 σ) :
    ∃ i ∈ n.X.map a, ∃ j ∈ n.X.map a, ∃ k, k ∉ n.X.map a ∧ SeparateTriangle σ i j k := by
  obtain ⟨hd, hf, he, _⟩ := h.three_size hk
  have hb : HasBlock σ n a := by
    apply (h.opt.partial_or_block h.basic h.reads (nonconstant h.inst (by omega))
      (by omega) he).resolve_left
    rintro ⟨w, hw, i, hi, j, hj, hwi, hwj⟩
    exact h.span.rigid h.inst h.reads hd (by omega) hw hi hj hwi hwj
  obtain ⟨q, hq', v, hv, hne, b, hb⟩ := hb
  obtain ⟨p, g⟩ := h.reads.primary h.inst h.opt h.basic hq'
  have hn := hb.not_isolated h.reads h.span hd g hv hne h.lowerIH hq hk (Int.le_of_eq h.price.symm)
  obtain ⟨j, k, hp⟩ : ∃ j k, PairAt σ (input11 (a q)) j k := by
    apply Classical.byContradiction
    intro ht
    apply hn
    intro j hj k hk
    exact Classical.byContradiction fun h' => ht ⟨j, k, hj, hk, fun t ht =>
      Classical.byContradiction fun e => h' ⟨t, ht, e⟩⟩
  have hi : a q ∈ n.X.map a := List.mem_map.mpr ⟨_, hq', rfl⟩
  obtain ⟨_, _, _, h'⟩ := h.one_pair g hq (.inr hd) hp
  rcases h' with ⟨hj, _⟩ | ⟨hk, _⟩
  · exact ⟨_, hi, _, hj, _, h.separate hq (.inr hd) hi hj hp⟩
  · exact ⟨_, hi, _, hk, _, h.separate hq (.inr hd) hi hk hp.swap⟩

private theorem projected_pair (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (hd : n.X.length = σ.Fp.length) (hi : i ∈ n.X.map a)
    (ht : SeparateTriangle σ i j k) (hu : u ∈ σ.Re) (hui : u ≠ i) (huj : u ≠ j) (huk : u ≠ k)
    (hn : u ∉ n.X.map a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (ih : ∀ τ : State145, τ.Fp.length < σ.Fp.length → ∀ {m d}, Equality τ m d →
      τ.Re.length + 3 = 2 * τ.Fp.length → PairedReads τ (m.X.map d)) :
    ∃ v ∈ n.X.map a, ∃ w ∈ n.X.map a, v ≠ i ∧ w ≠ i ∧ v ≠ j ∧ w ≠ j ∧
      ∀ z, Shift σ z → z i = false → xor (z v) (z w) = z u := by
  obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hi
  obtain ⟨p, g⟩ := h.reads.primary h.inst h.opt h.basic hq'
  obtain ⟨b, hs, _⟩ := h.one_pair g hq (.inr hd) ht.pair
  let l := input11 (a q)
  let P := sect145 σ l p b
  let τ := cut11 σ l p b
  let d := rep145 P ∘ a
  obtain ⟨m, hm, hx⟩ := h.descend hq g hs
  have hl : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 l g.pivot b
  have he : τ.Re.length + 3 = 2 * τ.Fp.length := by
    have hc : phi11 σ - phi11 τ = 2 := hs.cost
    have clean : aux145 τ = 0 := hs.clean.noAux
    rw [phi11, phi11, h.inst.noAux, clean] at hc
    omega
  have real (t) (ht : t ∈ τ.Re) : t ∈ σ.Re := real_of_mem h.inst
    ((mem_nz145 P _).mp ((mem_reps145 P _).mp (hs.clean.normal.realSub t ht)).1).1
  have old (t) (hm : t ∈ m.X.map d) (hu : t ∈ τ.Re) (hj : t ≠ j) (hk : t ≠ k) :
      t ∈ n.X.map a ∧ t ≠ a q := by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    rw [hx] at hr
    have hh := List.mem_of_mem_erase hr
    have hv := h.reads r hh
    have eq : d r = a r := ht.singleton h.inst g.odd (real _ hu) hj hk
      (real_of_mem h.inst hv.1) (colEq_symm145 (rep_colEq145 P hv.1).2)
    refine ⟨List.mem_map.mpr ⟨r, hh, eq.symm⟩, ?_⟩
    intro he
    have hf := (mem_nz145 P _).mp ((mem_reps145 P _).mp (hs.clean.normal.realSub _ hu)).1
    rw [he] at hf
    exact Bool.false_ne_true (hf.2.symm.trans (cut_zero11 g.odd))
  have hu' : u ∈ τ.Re := ht.stays h.inst g.odd hu hui huj huk hs.clean
  obtain ⟨v, hv, w, hw, hp⟩ := ih τ (by omega) hm he u hu'
    (fun h => hn (old _ h hu' huj huk).1)
  have from_projection {v w} (hp : PairAt τ (input11 u) v w) (hv : v ∈ m.X.map d) :
      v ∈ n.X.map a ∧ v ≠ a q ∧ v ≠ j := by
    have hj : v ≠ j := by
      intro eq
      subst v
      exact ht.not_merged g.odd hu hui huj huk (real _ hp.right) hp
    have hk : v ≠ k := by
      intro eq
      subst v
      exact ht.reverse.not_merged g.odd hu hui huk huj (real _ hp.right) hp
    have := old _ hv hp.left hj hk
    exact ⟨this.1, this.2, hj⟩
  have hv' := from_projection hp hv
  have hw' := from_projection hp.swap hw
  exact ⟨v, hv'.1, w, hw'.1, hv'.2.1, hw'.2.1, hv'.2.2, hw'.2.2, fun _ hz h0 =>
    hp.dir (coordinateEvaluation_boolLinear _) (hz.restrict h.fit.inst
      (coordinateEvaluation_boolLinear _) g.pivot g.odd b h0)⟩

theorem three_paired (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length) :
    PairedReads σ (n.X.map a) := by
  induction d : σ.Fp.length using Nat.strongRecOn generalizing σ n a with
  | ind d ih =>
    obtain ⟨hd, hf, _, he⟩ := h.three_size hk
    by_cases h5 : σ.Fp.length = 5
    · have hp := h.price
      exact (Seven.classify h.inst (by omega) h.opt h.basic h.reads h.span
        (by omega) h5 (by omega)).1.paired
    have hq : 18 ≤ phi11 σ := by omega
    obtain ⟨i, hi, j, hj, k, _, ht⟩ := h.three_triangle hk hq
    intro u hu hn
    by_cases huk : u = k
    · subst u
      exact ⟨_, hi, _, hj, ht.pair.swap.turn ht.real⟩
    have hui : u ≠ i := fun e => hn (e.symm ▸ hi)
    have huj : u ≠ j := fun e => hn (e.symm ▸ hj)
    have step (τ : State145) (hl : τ.Fp.length < σ.Fp.length) {m f}
        (hm : Equality τ m f) (h' : τ.Re.length + 3 = 2 * τ.Fp.length) :=
      ih τ.Fp.length (by omega) hm h' rfl
    obtain ⟨v, hv, w, hw, hvi, hwi, _, _, h1⟩ :=
      h.projected_pair hq hd hi ht hu hui huj huk hn hk step
    obtain ⟨v', hv', w', hw', _, _, hv'i, hw'i, h2⟩ :=
      h.projected_pair hq hd hj ht.swap hu huj hui huk hn hk step
    obtain ⟨z, hz, hz'⟩ := (h.free hd).unit i
    have hji := ht.pair.primary_ne h.inst
    have hzu : z u = false := by
      have hh := h2 z hz (by simp [hz' _ hj, unitDir, hji])
      simpa [hz' _ hv', hz' _ hw', unitDir, hv'i, hw'i] using hh.symm
    refine ⟨v, hv, w, hw, h.read_real hv, h.read_real hw, fun t ht' => ?_⟩
    have ht : Shift σ (σ.dir t) := generator σ ht'
    cases hv'' : σ.dir t i
    · exact h1 _ ht hv''
    have hh := h1 _ (ht.add hz) (by simp [xorDir, hv'', hz' _ hi, unitDir])
    simpa [xorDir, hz' _ hv, hz' _ hw, hvi, hwi, hzu, unitDir, input11] using hh

#print axioms three_paired

end Equality
end KnuthNet
