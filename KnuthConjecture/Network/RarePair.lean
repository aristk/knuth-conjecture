import KnuthConjecture.Network.TwinEnd

set_option autoImplicit false

/-! # The zero-bias slice in the exceptional projection -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n : Net} {x : Bits} {r : Row} {q i j p : Nat}
    {b : Bool} {g : Box} {e : Nat} {W : List Nat} {s₁ : Row} {F : Int} {d' : Bool}

theorem _root_.KnuthChart.PairView.sub (h : PairView σ ρ i j b d' F) :
    ∀ x, ρ.Dom x → σ.Dom x := fun _ hx => ((h.dom _).mp hx).1

theorem _root_.KnuthChart.PairView.test (h : PairView σ ρ i j b d' F)
    (hi : Inst37 σ)
    (eq : F % 3 = (bias σ + term σ x j + term σ x i) % 3) : target ρ x = target σ x := by
  have same : term ρ x = term σ x := by unfold term signBit;rw [h.signs]
  rw [Bool.eq_iff_iff,target_iff (inst11_of_inst37 h.clean),target_iff (inst11_of_inst37 hi),
    sum_map_perm_int145 _ h.perm,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,same]
  have := h.constant
  omega

structure RarePair (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (g : Box) (e : Nat) (s₁ : Row) (W : List Nat) : Prop
    extends ClosePair σ n a q i j r p g e s₁ where
  rank6 : σ.Fp.length = 6
  five : W.length = 5
  list : σ.Re.Perm (a j :: a i :: W)
  zero : ∀ z, Shift σ z → z (a i) = z (a j) → parityOver W z = false
  bias_ne : bias σ % 3 ≠ 0

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem unusual (cmp : KnuthChart.Comparison σ τ (a i) (a j) p b) :
    ∃ W, RarePair σ n a q i j r p g e s₁ W := by
  obtain ⟨ρ,view⟩ := cmp.project h.big h.flip (!b) false (bias σ)
  have old (x) (hx : ρ.Dom x) : Opposite σ a i j x :=
    ⟨view.sub x hx,cmp.opp (((view.dom x).mp hx).2.1)⟩
  have same : Same ρ.Dom (target ρ) (target σ) := by
    apply Same.of_eq
    intro x hx
    apply view.test h.inst
    have := (old x hx).2
    unfold term
    cases ea : signBit σ x (a i) <;> cases eb : signBit σ x (a j) <;>
      simp [ea,eb,signZ] at this ⊢ <;> omega
  obtain ⟨m,run,sub,hv,cost⟩ :
      ∃ m : Net, Runs (Opposite σ a i j) (target σ) m ∧ m.X ⊆ n.X ∧
        (∀ w ∈ m.X, ∀ x, Opposite σ a i j x → m.v x w = n.v x w) ∧ m.price + 8 < n.price := by
    exact Classical.byContradiction fun no => h.exceptional_price fun _ a b c =>
      Nat.le_of_not_gt fun e => no ⟨_,a,b,c,e⟩
  have fi : Fixed ρ.Dom (n.port i) :=
    ((h.reads _ h.left).2.restrict view.sub).fixed ⟨false,fun _ e => ((view.dom _).mp e).2.2⟩
  have fj := (h.clash_opp.restrict old).fixed fi
  have fit : Fit ρ m := by
    refine ⟨inst11_of_inst37 view.clean,(run.restrict old).target same,?_⟩
    intro w hw
    have he : Same ρ.Dom (m.port w) (n.port w) := Same.of_eq fun _ e => hv w hw _ (old _ e)
    have read := h.reads _ (sub hw)
    apply atom_iff.mpr
    rcases List.mem_cons.mp (view.perm.mem_iff.mp
      (h.read_real (List.mem_map_of_mem (sub hw)))) with aj|mem
    · have eq := h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) (sub hw) h.right aj
      exact .inl (he.fixed (eq.symm ▸ fj))
    rcases List.mem_cons.mp mem with ai|mem
    · have eq := h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) (sub hw) h.left ai
      exact .inl (he.fixed (eq.symm ▸ fi))
    exact .inr ⟨_,view.clean.normal.realSub _ mem,he.trans (read.2.restrict view.sub)⟩
  have := view.rank
  have := view.price
  have := h.price
  obtain ⟨ex,_⟩ := (h.lowerIH _ view.clean (by omega) m fit).resolve_left (by omega)
  have rel : Relates ρ ρ.Re := ⟨view.clean.normal.Renodup,fun _ e => e,ex.relation⟩
  refine ⟨ρ.Re,h,by have := ex.rank;omega,ex.length,view.perm,?_,?_⟩
  · intro z hz eq
    obtain ⟨w,hw,he⟩ := view.extend z hz eq
    exact (par_congr he).symm.trans (rel.direction hw)
  have hp : phi11 ρ = 14 := by rw [phi11,view.clean.noAux,ex.rank,ex.length];rfl
  have hc := fit.five_bias view.clean ex.rank ex.length rel (by omega)
  rw [← view.constant,hc]
  cases parityOver _ _ <;> decide

end ClosePair

/-! ## The two possible relations and the zero-bias slice -/

namespace RarePair
variable (h : RarePair σ n a q i j r p g e s₁ W)
include h

theorem rev : RarePair σ n a q j i r p g e s₁ W :=
  ⟨h.reverse,h.rank6,h.five,h.list.trans (List.Perm.swap _ _ _),fun _ e z => h.zero _ e z.symm,h.bias_ne⟩

theorem seven : σ.Re.length = 7 := by
  rw [h.list.length_eq,List.length_cons,List.length_cons,h.five]

theorem potential : phi11 σ = 22 := by rw [phi11,h.inst.noAux,h.rank6,h.seven];rfl

theorem price16 : n.price = 16 := by have := h.price;rw [h.potential] at this;omega

theorem one_more : σ.Re.length = σ.Fp.length + 1 := by rw [h.rank6,h.seven]

theorem left_out : a i ∉ W :=
  (List.nodup_cons.mp (List.nodup_cons.mp (h.list.nodup_iff.mp h.inst.normal.Renodup)).2).1

theorem right_out : a j ∉ W := h.rev.left_out

theorem relation : Relates σ W ∨ Relates σ σ.Re := by
  have hd (t) (ht : t ∈ σ.Fp) (ne : σ.dir t (a i) ≠ σ.dir t (a j)) :
      parityOver W (σ.dir t) = parityOver W (σ.dir p) := by
    have eq : xorDir (σ.dir t) (σ.dir p) (a i) = xorDir (σ.dir t) (σ.dir p) (a j) := by
      simp [xorDir,Bool.eq_not_of_ne ne,Bool.eq_not_of_ne h.different]
    have he := h.zero _ (Shift.add (generator σ ht) (generator σ h.pivot)) eq
    rw [(parityOver_boolLinear W).map_xor] at he
    exact bxor_false145 he
  cases e : parityOver W (σ.dir p) with
  | false =>
    refine .inl ⟨(List.nodup_cons.mp (List.nodup_cons.mp
      (h.list.nodup_iff.mp h.inst.normal.Renodup)).2).2,fun _ e =>
      h.list.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)),?_⟩
    intro t ht
    by_cases ne : σ.dir t (a i) = σ.dir t (a j)
    · exact h.zero _ (generator σ ht) ne
    exact (hd t ht ne).trans e
  | true =>
    refine .inr ⟨h.inst.normal.Renodup,fun _ e => e,?_⟩
    intro t ht
    rw [par_perm h.list]
    change xor (σ.dir t (a j)) (xor (σ.dir t (a i)) (parityOver W (σ.dir t))) = false
    by_cases ne : σ.dir t (a i) = σ.dir t (a j)
    · simp [h.zero _ (generator σ ht) ne,ne]
    simp [(hd t ht ne).trans e,Bool.eq_not_of_ne ne]

theorem zero_slice (cmp : KnuthChart.Comparison σ τ (a i) (a j) p b) :
    ∃ ρ d, PairView σ ρ (a i) (a j) b d 0 ∧ Relates ρ ρ.Re ∧
      Same ρ.Dom (target ρ) (target σ) := by
  obtain ⟨c,hc⟩ : ∃ c, signZ c % 3 = bias σ % 3 := by
    have := h.bias_ne
    by_cases hc : bias σ % 3 = 1
    · exact ⟨false,hc.symm⟩
    exact ⟨true,by change 2 = _;omega⟩
  obtain ⟨ρ,view⟩ := cmp.project h.big h.flip b (xor (σ.sign (a i)) c) 0
  have perm := (view.perm.symm.trans h.list).cons_inv.cons_inv
  refine ⟨ρ,_,view,⟨view.clean.normal.Renodup,fun _ e => e,?_⟩,?_⟩
  · intro t ht
    have hz : Shift ρ (ρ.dir t) := generator ρ ht
    have hs : Shift τ (ρ.dir t) :=
      hz.lift fun _ hx => (cmp.dom _).mpr ⟨view.sub _ hx,((view.dom _).mp hx).2.1⟩
    exact (par_perm perm _).trans (h.zero _ (hz.lift view.sub) (bxor_false145 (cmp.zero hs)))
  apply Same.of_eq
  intro x hx
  obtain ⟨hx',he,eq⟩ := (view.dom x).mp hx
  have hh := cmp.equal ((cmp.dom x).mpr ⟨hx',he⟩)
  have hc' : signBit σ x (a i) = c := by simp [signBit,xorDir,eq]
  apply view.test h.inst
  unfold term
  rw [← hh,hc']
  omega

end RarePair

end KnuthNet
