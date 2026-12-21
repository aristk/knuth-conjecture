import KnuthConjecture.Network.TrioStrict

set_option autoImplicit false

/-! # The common bit reaches a conjunction on the opposite side -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Identified.unique (h : Identified n m i j) (h' : Identified n k i j) : m = k := by
  have hx := h.inputs.trans h'.inputs.symm
  have hy := h.aux.trans h'.aux.symm
  have hr := h.rows.trans h'.rows.symm
  have hg := h.gates.trans h'.gates.symm
  have ho := h.output.trans h'.output.symm
  have hv := h.values.trans h'.values.symm
  cases m;cases k;congr

theorem Opt.free_three (h : Opt ρ.Dom (target ρ) (Input ρ) n) (hi : Inst37 ρ) (hp : 16 ≤ phi11 ρ)
    (read : Reads ρ n a) (hq : q ∈ n.X) (hd : n.d q = 2) (no : ¬AndInput n q)
    (solo : Solo ρ (a q) z) (run : Runs D s n) (var : ¬Fixed D s)
    (free : FreeAt D s n.v (n.X.erase q) q) : Drops D s n q 3 := by
  have reach : ReachesAnd D n.v n.X n.G q := by
    obtain ⟨x,hx⟩ : ∃ x, D x := Classical.byContradiction fun e =>
      var ⟨false,fun x hx => (e ⟨x,hx⟩).elim⟩
    obtain ⟨y,hy,same,agree,diff⟩ := free _ hx
    refine ⟨_,_,hx,hy,fun _ e ne => agree _ ((List.mem_erase_of_ne ne).mpr e),?_⟩
    apply Classical.byContradiction
    intro hn
    have lab := run.labels hx hy (fun g hg hc =>
      ⟨Classical.byContradiction fun e => hn ⟨g,hg,hc,g.a,.inl rfl,e⟩,
        Classical.byContradiction fun e => hn ⟨g,hg,hc,g.b,.inr rfl,e⟩⟩)
    obtain ⟨v,hv,ans⟩ := (accepts_point (inst11_of_inst37 hi)).mp hi.accepting
    have res := lab.result h.run hv (dom_translate hv solo.shift) (by
      intro i hm
      rw [read.delta solo.shift hv i hm]
      by_cases eq : i = q
      · subst i
        exact solo.flip.trans (bne_iff_ne.mpr diff).symm
      have ne : a i ≠ a q := fun e => eq (read.injective h (KnuthNet.nonconstant hi (by omega)) hm hq e)
      rw [solo.rest _ (real_of_mem hi (read _ hm).1) ne]
      simp [xorDir,agree _ ((List.mem_erase_of_ne eq).mpr hm)])
    have out := (run.result.diff hx hy).symm
    rw [same,Bool.xor_self] at out
    exact solo.exclusive hi ans ((bxor_false145 (res.trans out)).symm.trans ans)
  obtain ⟨m,ho,hb,price,hv,holds,gl⟩ := h.tidy_track (KnuthNet.nonconstant hi (by omega)) run.holds
  have hr : Runs D s m := ⟨ho.run.lin,holds,ho.run.wide,ho.run.chain,by rw [gl.gates,hv];exact run.sound,
    by rw [Net.port,gl.out,hv];exact run.result⟩
  have mx := gl.inputs.symm ▸ hq
  have md := (gl.degree (List.mem_append_left _ mx)).trans hd
  have lin (g) (hg : g ∈ m.G) (gq : g.reads q) : g.conj = false :=
    Bool.eq_false_iff.mpr fun e => no ⟨_,gl.gates ▸ hg,e,gq⟩
  obtain ⟨k,run',kx,hk,fee⟩ := hr.free_reach hb.live hb.normal var mx md lin
    (by rw [hv,gl.inputs];exact free) (by rw [hv,gl.inputs,gl.gates];exact reach)
  rw [gl.inputs] at kx
  rw [hv] at hk
  unfold Net.price at price
  rw [gl.inputs] at price
  exact ⟨_,run',kx,hk,by omega⟩

namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem twin (no : ¬AndInput m u)
    (ho : ¬Fixed (OppositeSide τ (a i) (a j) (a u)) (target τ)) :
    Runs (OppositeSide τ (a i) (a j) (a u)) (target τ) l := by
  let D := OppositeSide τ (a i) (a j) (a u)
  have he (x) (hx : D x) :
      signBit τ x (a u) = !triple τ (a i) (a j) (a u) := Bool.eq_not_of_ne hx.2
  have fixed : Fixed D (m.port u) := by
    apply ((h.res.reads _ (h.res.inputs.symm ▸ h.third)).2.restrict (fun _ hx => hx.1)).fixed
    exact Fixed.of_eq fun _ hx _ hy => (signBit_eq τ _).mp ((he _ hx).trans (he _ hy).symm)
  have run := h.trace.twin (h.res.run.restrict (E := D) (fun _ hx => hx.1)) h.different h.zero fixed no
  have eq : Same D (coord (a j)) (coord (a i)) := by
    have hh : Same D (fun x => signBit τ x (a j)) (fun x => signBit τ x (a i)) :=
      ⟨true,fun _ hx => bne_iff_ne.mpr (h.other_sign hx).symm⟩
    exact (Same.of_phase (b := τ.sign (a j)) (by intro x _;simp [signBit,coord,xorDir])).symm.trans
      (hh.trans (Same.of_phase (b := τ.sign (a i)) (fun _ _ => rfl)))
  have read (x) (hx : x ∈ k.X) : Same D (k.port x) (coord (a x)) := by
    rw [Net.port,h.trace.val]
    exact (h.res.reads _ (h.trace.marked_off hx).1).2.restrict (fun _ hx => hx.1)
  obtain ⟨l',hr,hl,_⟩ := run.identify_full h.kleft h.kright h.distinct.1
    ((read _ h.kright).trans (eq.trans (read _ h.kleft).symm)) ho
  exact hl.unique h.merged ▸ hr

end TrioProjection
end KnuthNet
