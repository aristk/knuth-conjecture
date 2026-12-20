import KnuthConjecture.Network.PlaneRank

set_option autoImplicit false

/-! # Rank deficiency one at equality -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n : Net} {a d : Nat → Nat} {z u w : Bits} {i j p : Nat} {b : Bool}

theorem Equality.kill (h : Equality σ n a) (hz : Invisible σ n a z)
    (hi : i ∈ σ.Re) (he : z i = true) (hu : Invisible σ n a u) (hf : u i = false) :
    u = fun _ => false := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨j, hj, hj'⟩ := hu.nonzero h.inst hn
  cases eq : z j
  · exact Plane.impossible (show Plane σ n a z u i j from
      ⟨h, hz, hu, ⟨hi, he, hf⟩, ⟨hj, hj', eq⟩⟩)
  exact Plane.impossible (show Plane σ n a (xorDir z u) u i j from
    ⟨h, hz.add hu, hu, ⟨hi, by simp [xorDir, he, hf], hf⟩,
      ⟨hj, hj', by simp [xorDir, eq, hj']⟩⟩)

/-- Even before ruling out the last invisible shift, the reads
    supplemented by any coordinate it moves determine the whole point. -/
theorem Equality.one_more (h : Equality σ n a) (hz : Invisible σ n a z)
    (hn : z ≠ fun _ => false) : σ.Fp.length ≤ n.X.length + 1 := by
  obtain ⟨i, hi, he⟩ := hz.nonzero h.inst hn
  have ht := rank_le (L := i :: n.X.map a) h.fit.inst (by
    intro w hw hf
    exact h.kill hz hi he ⟨hw, fun q hq =>
      hf _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩))⟩ (hf i List.mem_cons_self))
  simpa using ht

structure Deficiency (σ : State145) (n : Net) (a : Nat → Nat) (z : Bits) : Prop
    extends Equality σ n a where
  inv : Invisible σ n a z
  nz : z ≠ fun _ => false
  index : σ.Re.length + 2 = 2 * σ.Fp.length
  balanced : Balanced σ
  len : n.X.length + 1 = σ.Fp.length
  excess : n.surplus = 1

theorem Equality.deficiency (h : Equality σ n a) (hz : Invisible σ n a z)
    (hn : z ≠ fun _ => false) : Deficiency σ n a z := by
  have hl := h.one_more hz hn
  have hp := h.large
  have hx := h.fit.two_inputs h.inst (by omega)
  have he := h.price
  have hb := h.budget
  rw [phi11, h.inst.noAux] at he hb
  rcases h.reads.span_or h.opt.run h.inst (by omega) with hs | hk
  · exact (hn (h.reads.invisible_iff.mp ((h.reads.separates_iff h.fit.inst).mpr hs) _ hz)).elim
  obtain ⟨hi, hu⟩ := hk (by omega)
  have hv := h.opt.run.surplus h.basic
  exact ⟨h, hz, hn, hi, hu, by omega, by omega⟩

#print axioms Equality.deficiency

/-- Only relative changes of the ports matter in transporting a period. -/
theorem ReadPeriod.restrict (hw : ReadPeriod σ n a w)
    (ha : Reads σ n a) (hd : Reads τ n d) (he : Restriction σ τ) : ReadPeriod τ n d w := by
  intro x hx y hy hh
  obtain ⟨hx', tx⟩ := he x hx
  obtain ⟨hy', ty⟩ := he y hy
  rw [tx, ty]
  apply hw _ hx' _ hy'
  intro q hq
  exact (ha q hq).2.diff hx' hy' |>.symm.trans (((hd q hq).2.diff hx hy).trans (hh q hq))

theorem Below.clean_of_separates (ih : Below Lower σ) (h : Fit τ n)
    (hp : 14 < phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (he : phi11 τ = (n.price : Int) + 6) (hs : Separates τ.Dom n) : Inst37 τ := by
  have ho := ih.same h hp hd he
  obtain ⟨a, ha⟩ := ho.src.reads
  apply inst37_of_inst11 h.inst (h.inst.accepts (by omega))
  apply Nat.sub_eq_zero_of_le
  apply nodup_length_le145 _ _ h.inst.pre.Snodup
  intro i hi
  apply Classical.byContradiction
  intro hn
  obtain ⟨hu, u, hz, hi', hf⟩ := ih.zero_group h hp hd he hi hn
  have hw : Invisible τ n a u :=
    ⟨hz, fun q hq => hf _ (ha q hq).1 (fun e => hu q hq (e ▸ (ha q hq).2))⟩
  exact Bool.false_ne_true ((congrFun (ha.invisible_iff.mp hs u hw) i).symm.trans hi')

namespace Deficiency

theorem enough (h : Deficiency σ n a z) : 5 ≤ n.X.length := by
  have hp := h.large
  rw [phi11, h.inst.noAux] at hp
  have := h.index
  have := h.len
  omega

theorem unique (h : Deficiency σ n a z) (hu : Invisible σ n a u)
    (hn : u ≠ fun _ => false) : u = z := by
  obtain ⟨i, hi, he⟩ := h.inv.nonzero h.inst h.nz
  have ht : u i = true := by
    cases e : u i
    · exact (hn (h.kill h.inv hi he hu e)).elim
    rfl
  have hh := h.kill h.inv hi he (hu.add h.inv) (by simp [xorDir, ht, he])
  exact funext fun k => bxor_false145 (congrFun hh k)

/-- A cut interchanged by the unique nonzero invisible shift keeps
    an independent read basis. If neutral, its index is three. -/
theorem neutral_section (h : Deficiency σ n a z)
    (e : Neutral σ n i j p b ρ) (hd : z i ≠ z j) :
    Inst37 ρ ∧ Separates ρ.Dom n ∧ ρ.Re.length + 3 = 2 * ρ.Fp.length := by
  obtain ⟨ht, ho⟩ := e.tight h.toEquality
  obtain ⟨d, ha⟩ := ho.src.reads
  have hs : Separates ρ.Dom n := by
    apply ha.invisible_iff.mpr
    intro u hu
    apply Classical.byContradiction
    intro hn
    have eq := h.unique (hu.lift h.reads ha (fun _ hx => (e.restriction _ hx).1)) hn
    have hh := (hu.shift.congr e.domain).col (xor11_colEq e.odd b)
    exact hd (eq ▸ hh)
  have hp := Int.le_trans h.large e.potential
  have hr := h.lowerIH.clean_of_separates e.fit (by omega) (Nat.le_of_eq e.dim) ht hs
  refine ⟨hr, hs, ?_⟩
  have hi := h.index
  have hh := h.price
  have hf := e.dim
  rw [phi11, hr.noAux] at ht
  rw [phi11, h.inst.noAux] at hh
  omega

theorem rigid (h : Deficiency σ n a z) (hw : ReadPeriod σ n a w)
    {k l : Nat} (hk : k ∈ n.X) (hl : l ∈ n.X) (hwk : w k = false) (hwl : w l = true) :
    False := by
  have const (i j) (hi : i ∈ σ.Re) (hj : j ∈ σ.Re)
      (hui : i ∉ n.X.map a) (huj : j ∉ n.X.map a) : z i = z j := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨_, _, ρ, e⟩ := h.reads.neutral h.inst h.fit h.inv.shift
      (h.inv.period h.reads h.fit) hi hj hui huj hn
    obtain ⟨hr, hs, hi'⟩ := h.neutral_section e hn
    obtain ⟨d, hd⟩ := (e.tight h.toEquality).2.src.reads
    have hdim := e.dim
    have hlen := h.len
    exact ((hd.separates_iff e.fit.inst).mp hs).rigid hr hd (by omega) (Nat.le_of_eq hi')
      (hw.restrict h.reads hd e.restriction) hk hl hwk hwl
  have hu : Uniform σ n a := by
    intro u hu hp i j hi hj hui huj
    apply Classical.byContradiction
    intro hn
    obtain ⟨_, r, t, hs⟩ := h.four h.inv h.nz hu hp hi hj hui huj hn (const _ _ hi hj hui huj)
    obtain ⟨s, hm, he⟩ := h.inv.nonzero h.inst h.nz
    have hle := nodup_length_le145 σ.Re (n.X.map a ++ [i,j,r,t]) h.inst.normal.Renodup (by
      intro q hq
      by_cases hq' : q ∈ n.X.map a
      · exact List.mem_append_left _ hq'
      exact List.mem_append_right _ (hs.cover q hq
        ((const _ _ hq hm hq' (h.inv.unread he)).trans he)))
    have := h.enough
    have := h.len
    have := h.index
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hle
    omega
  have hn : ¬Spans σ n a := fun hs =>
    h.nz (h.reads.invisible_iff.mp ((h.reads.separates_iff h.fit.inst).mpr hs) _ h.inv)
  exact hu.rigid h.inst h.fit h.reads hn h.len h.balanced hw hk hl hwk hwl

#print axioms rigid

end Deficiency
end KnuthNet
