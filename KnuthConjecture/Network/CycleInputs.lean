import KnuthConjecture.Network.AsymTest

set_option autoImplicit false

/-! # The external part of a critical cube -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch TableSearch.Variation KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {U L : List Nat} {t d p o : Nat}
  {e : Samples σ.Dom (target σ) t} {D : Domain} {G : Program} {v : Values}
  {x y : Bits}

theorem Chain.same_operands (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ i ∈ U, v x i = v y i) :
    ∀ g ∈ G, v x g.a = v y g.a ∧ v x g.b = v y g.b := by
  induction G generalizing U with
  | nil => simp
  | cons g G ih =>
    have ha : wire v g.a x = wire v g.a y := hi _ h.1
    have hb : wire v g.b x = wire v g.b y := hi _ h.2.1
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨ha,hb⟩
    apply ih h.2.2.2 hs.tail _ _ hr
    intro i hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have hg := hs.head
      unfold Box.ok Op at hg
      split at hg
      · obtain ⟨_,_,hop⟩ := hg
        exact hop.agree hx hy (by rw [ha,hb])
      exact hg.agree hx hy (by rw [ha,hb])
    exact hi i hm

namespace Equality

variable (h : Equality σ n a) (hn : ¬Symmetry σ n a)
include h hn

/-- If the external forms fail to span the space, the missing direction
    fixes every operand in the ordinary program. -/
theorem external_rank : σ.Fp.length ≤ n.G.length + 1 := by
  obtain ⟨U,act,sub⟩ := active_part h.opt (nonconstant h.inst (by have := h.large; omega))
  have ex (i) : ∃ l, i ∈ U → BoolLinearForm l ∧ Same σ.Dom (n.port i) l := by
    by_cases hm : i ∈ U
    · obtain ⟨l,hl⟩ := h.opt.affine _ (sub i hm)
      exact ⟨l,fun _ => hl⟩
    exact ⟨fun _ => false,fun e => (hm e).elim⟩
  let l i := Classical.choose (ex i)
  have he (i) (hi : i ∈ U) : BoolLinearForm (l i) ∧ Same σ.Dom (n.port i) (l i) :=
    Classical.choose_spec (ex i) hi
  let B := chartDirs σ.Fp σ.dir
  let L := U.map (fun i => B.map (l i))
  have hl : ∀ r ∈ L, r.length = σ.Fp.length := by
    intro r hr
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    simp [B,chartDirs]
  suffices hh : Ann0_145 σ.Fp.length L by
    exact Nat.le_trans (by simpa [L] using length_ge_of_ann0_145 _ L hl hh) act.length
  intro u hu ho
  let z := spanShift B u
  have hz : Shift σ z := ⟨u,by funext i; simp [z,B]⟩
  have zero (i) (hm : i ∈ U) : l i z = false := by
    rw [show z = spanShift B u from rfl,linear_dot11 (he _ hm).1]
    exact ho _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have no : z = fun _ => false := by
    apply Classical.byContradiction
    intro ne
    have hx := base σ
    have hy := dom_translate hx hz
    have same (i) (hi : i ∈ U) : n.v σ.x0 i = n.v (xorDir σ.x0 z) i :=
      (he i hi).2.agree hx hy (by rw [(he i hi).1.map_xor,zero i hi,Bool.xor_false])
    exact hn ⟨z,hz,ne,_,h.fit.run.labels hx hy
      (fun r hr _ => act.chain.same_operands act.sound hx hy same _ hr),h.reads.delta hz hx⟩
  apply full h.fit.inst h.inst.noAux u hu
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((mem_freq h.fit.inst _).mp ht)
  rw [← spanShift_chart37]
  exact congrFun no i

theorem external_test (hd : σ.Fp.length = 5) (hm : σ.Re.length = 5) (hb : Balanced σ)
    (hg : n.G.length ≤ d) (hp : (places n.X n.R).length ≤ p) :
    let t := goal false Seven.five
    anyChoice (fun L => Nat.beq (Nat.land (separation L) t) t &&
      scan false t d true [] false (L.map (pack 0))) (d+1)
      (Seven.five.drop p ++ sums (Seven.five.take p)) [] = true := by
  let P := n.R.flatten.contains
  let U := n.X.filter P
  let W := n.X.filter fun i => !P i
  have hU : (U ++ W).Perm n.X := List.filter_append_perm P n.X
  have hl : U.length ≤ p := by
    refine Nat.le_trans (nodup_length_le145 _ _ (h.fit.run.lin.inputs.filter P) ?_) hp
    intro i hi
    have hh := List.mem_filter.mp hi
    exact places.mem.mpr ⟨List.contains_iff_mem.mp hh.2,hh.1⟩
  obtain ⟨e,f,disp,hf,bad⟩ := h.independent_table hn hb (hm.trans hd.symm) hU
    (L := Seven.five) (by rw [hm]; rfl) (by simp [Seven.five])
  have all := disp.linear (X := Seven.five) (p := p) h.fit.run (by
    intro i hi
    rw [← hf]
    exact List.mem_map.mpr ⟨_,hU.mem_iff.mpr hi,rfl⟩) (by
    intro j hj
    obtain ⟨hr,hj⟩ := places.mem.mp hj
    have ht : j ∈ U := List.mem_filter.mpr ⟨hj,List.contains_iff_mem.mpr hr⟩
    rw [← hf,List.map_append,List.take_append,List.take_of_length_le
      (by simpa using hl : (U.map f).length ≤ p)]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ht,rfl⟩))
  obtain ⟨V,act,sub⟩ := active_part h.opt (nonconstant h.inst (by have := h.large; omega))
  let L := Seven.five.drop p ++ sums (Seven.five.take p)
  have ex (i) : ∃ y, i ∈ V → y ∈ L ∧ Shows e (n.port i) y := by
    by_cases hi : i ∈ V
    · obtain ⟨y,hy⟩ := all _ (sub i hi)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (hi h).elim⟩
  let w i := Classical.choose (ex i)
  have he (i) (hi : i ∈ V) : w i ∈ L ∧ Shows e (n.port i) (w i) :=
    Classical.choose_spec (ex i) hi
  have hw : Displays e n.v V w := fun i hi => (he i hi).2
  apply anyChoice.sound (U := V.map w) (by rw [List.length_map]; have := act.length; omega)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (he _ hi).1
  intro M hp
  rw [List.append_nil] at hp
  exact Bool.and_eq_true_iff.mpr ⟨act.cover hw hp,Variation.plain act hw hg hp bad⟩

end Equality

#print axioms Equality.external_rank
#print axioms Equality.external_test

end KnuthNet
