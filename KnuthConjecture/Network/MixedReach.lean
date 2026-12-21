import KnuthConjecture.Network.TwinInside

set_option autoImplicit false

/-! # Tracking a sensitive pair through the mixed restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {x z : Bits} {r : Row} {q i j p : Nat}
    {b : Bool} {f : Wiring} {g : Box} {u w e : Nat} {D : Domain} {l : Net} {s₁ : Row} {α : Int}

structure MixedHalf (σ : State145) (n : Net) (a : Nat → Nat) (i j : Nat) (g : Box)
    (D : Domain) (z : Bits) : Prop where
  shift : TwinFlip σ n a i j z
  sub : ∀ x, D x → σ.Dom x
  all : ∀ x, Opposite σ a i j x → D x
  fixed : Fixed D (n.port g.dst)
  test : ∃ x, D x ∧ D (xorDir x z) ∧ target σ x ≠ target σ (xorDir x z)

theorem TwinFlip.symm (h : TwinFlip σ n a i j z) : TwinFlip σ n a j i z := by
  refine ⟨h.shift,h.right,h.left,fun l hl nj ni => h.rest l hl ni nj,?_,
    fun _ e => (h.moves _ e).symm,fun w hw nj ni => h.other _ hw ni nj⟩
  rw [Opposite.symm]
  exact h.turns

namespace MixedHalf
variable (h : MixedHalf σ n a i j g D z)
include h

theorem symm : MixedHalf σ n a j i g D z :=
  ⟨h.shift.symm,h.sub,by rw [Opposite.symm];exact h.all,h.fixed,h.test⟩

theorem varies : ¬Fixed D (target σ) := by
  obtain ⟨_,hx,hy,ne⟩ := h.test
  exact fun fixed => ne (fixed.eq hx hy)

theorem present (run : Runs D (target σ) m) (sub : m.X ⊆ n.X) (val : m.v = n.v) :
    i ∈ m.X ∨ j ∈ m.X := by
  obtain ⟨_,hx,hy,ne⟩ := h.test
  apply Classical.byContradiction
  intro hn
  apply ne
  apply run.agree hx hy
  rw [val]
  intro w hw
  exact h.shift.other _ (sub hw) (fun e => hn (.inl (e ▸ hw)))
    (fun e => hn (.inr (e ▸ hw))) _ (h.sub _ hx)

end MixedHalf

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem passage (cmp : KnuthChart.Comparison σ τ (a i) (a j) p b) :
    ¬ Fixed τ.Dom (n.port g.dst) ∧ Same τ.Dom (n.port g.dst) (n.port e) := by
  have nc := nonconstant h.inst (by have := h.big;omega)
  have no : ¬ Fixed τ.Dom (n.port g.dst) := by
    intro hg
    apply h.opt.no_copy nc h.first.gate (List.mem_append_right _ h.turn.aux)
    apply unary_same (h.opt.variable_gate nc h.first.gate)
    intro x hx y hy eq
    have tt := h.value.symm.agree hx hy eq
    by_cases ex : xor11 (a i) (a j) x = b
    · exact hg.eq ((cmp.dom x).mpr ⟨hx,ex⟩) ((cmp.dom y).mpr ⟨hy,tt.symm.trans ex⟩)
    exact h.shut.eq ⟨hx,cmp.opp (Bool.eq_not_of_ne ex)⟩
      ⟨hy,cmp.opp (tt.symm.trans (Bool.eq_not_of_ne ex))⟩
  have op : Op σ.Dom true (n.port q) (n.port e) (n.port g.dst) := by
    have hv := h.fit.run.sound _ h.first.gate
    rw [Box.ok,h.first.conj] at hv
    rcases Box.inputs h.arg h.other h.apart with ⟨eq,eq'⟩ | ⟨eq,eq'⟩ <;> rw [eq,eq'] at hv
    · exact hv
    exact hv.swap
  have fixed : Fixed τ.Dom (n.port q) :=
    (h.value.restrict cmp.sub.dom).fixed ⟨b,fun _ e => ((cmp.dom _).mp e).2⟩
  exact ⟨no,((op.restrict cmp.sub.dom).fixed_left fixed).resolve_left no⟩

theorem mixed (cmp : KnuthChart.Comparison σ τ (a i) (a j) p b)
    (hf : TwinFlip σ n a i j z) (steady : Steady σ n z e) :
    ∃ D, MixedHalf σ n a i j g D z := by
  have solo : Solo τ (a i) z :=
    ⟨cmp.kept,cmp.on_plane hf.shift (by simp [xor11,hf.left,hf.right]),hf.left,
      fun t ht ne => hf.rest t (cmp.old _ ht) ne ((cmp.real _).mp ht).2⟩
  obtain ⟨nc,pass⟩ := h.passage cmp
  obtain ⟨l,hl,el⟩ := h.opt.affine _ (h.first.mem h.other)
  have same := pass.trans (el.restrict cmp.sub.dom)
  obtain ⟨u,hu,odd⟩ := affine_pivot hl (fun he => nc (same.fixed he))
  have even : l z = false := by
    obtain ⟨x,hx,_⟩ := (accepts_point h.fit.inst).mp h.inst.accepting
    have he := el.symm.agree hx (dom_translate hx hf.shift) (steady _ hx)
    rw [hl.map_xor] at he
    exact Bool.xor_right_inj.mp (he.symm.trans (Bool.xor_false _).symm)
  obtain ⟨c,hc⟩ := h.shut
  obtain ⟨d,hd⟩ := same.phase
  have idx : τ.Re.length + 4 ≤ 2 * τ.Fp.length := by
    have := h.index;have := cmp.length;have := cmp.rank;omega
  obtain ⟨x,hx,he,diff⟩ := solo.sensitive cmp.clean idx hl hu odd even (xor d c)
  have hy := dom_translate hx solo.shift
  have eq : n.port g.dst x = c := by rw [hd x hx,he];simp
  have eq' : n.port g.dst (xorDir x z) = c := by rw [hd _ hy,hl.map_xor,even,he];simp
  refine ⟨fun x => σ.Dom x ∧ n.port g.dst x = c,hf,fun _ e => e.1,
    fun _ e => ⟨e.1,hc _ e⟩,⟨c,fun _ e => e.2⟩,x,⟨cmp.sub.dom _ hx,eq⟩,
    ⟨cmp.sub.dom _ hy,eq'⟩,?_⟩
  exact fun e => diff ((restriction_of_sub h.fit.inst cmp.sub _ hx).2.trans
    (e.trans (restriction_of_sub h.fit.inst cmp.sub _ hy).2.symm))

end ClosePair

/-! ## Exact cost of deleting the constant output on a mixed domain -/

theorem OppositePrice.drop (bound : OppositePrice σ n a i j) (sub : m.X ⊆ n.X)
    (val : m.v = n.v) (hi : w ∈ m.X) (hd : Drops (Opposite σ a i j) (target σ) m w u) :
    n.price + u + 1 ≤ m.price + 8 := by
  obtain ⟨l,run,hx,hv,fee⟩ := hd
  rw [val] at hv
  have := bound l run (by rw [hx];exact (List.erase_sublist.subset.trans sub)) hv
  rw [Net.price,Net.price,hx,List.length_erase_of_mem hi] at this
  have := List.length_pos_of_mem hi
  unfold Net.price
  omega

namespace MixedHalf
variable (h : MixedHalf σ n a i j g D z)
include h

theorem cost (pair : ClosePair σ n a q i j r p g e s₁) (bound : OppositePrice σ n a i j)
    (run : Runs D (target σ) l) (norm : Basic l) (sub : l.X ⊆ n.X) (val : l.v = n.v)
    (old : l.X ⊆ m.X) (hi : i ∈ m.X) (hj : j ∈ m.X) :
    n.price ≤ l.gates + m.X.length + 4 := by
  have hr := run.restrict h.all
  by_cases li : i ∈ l.X
  · by_cases lj : j ∈ l.X
    · have := pair.cost_both bound hr norm sub val li lj
      have pi : 0 < l.d i := List.count_pos_iff.mpr (norm.used _ li)
      have pj : 0 < l.d j := List.count_pos_iff.mpr (norm.used _ lj)
      have := nodup_length_le145 _ _ run.lin.inputs old
      unfold Net.price at *
      omega
    have := bound.drop sub val li (hr.free_input norm pair.opp_varies li
      (h.shift.free run.lin.inputs sub val lj))
    have := nodup_length_le145 _ _ (List.nodup_cons.mpr ⟨lj,run.lin.inputs⟩)
      (List.cons_subset.mpr ⟨hj,old⟩)
    simp only [Net.price,List.length_cons] at *
    omega
  have lj := (h.present run sub val).resolve_left li
  have := bound.drop sub val lj (hr.free_input norm pair.opp_varies lj (by
    rw [Opposite.symm];exact h.shift.symm.free run.lin.inputs sub val li))
  have := nodup_length_le145 _ _ (List.nodup_cons.mpr ⟨li,run.lin.inputs⟩)
    (List.cons_subset.mpr ⟨hi,old⟩)
  simp only [Net.price,List.length_cons] at *
  omega

end MixedHalf

structure MixedTrace (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (g : Box) (e : Nat) (s₁ : Row) (k : Net) (D : Domain) (z : Bits)
    (m : Net) (f : Wiring) (l : Net) : Prop extends PairTail σ n a q i j r p g e s₁ k where
  half : MixedHalf σ n a i j g D z
  bound : OppositePrice σ n a i j
  mark : SingleMark D (target σ) k m g.dst f
  names : m.X = n.X.erase e
  runL : Runs D (target σ) l
  norm : Basic l
  subset : l.X ⊆ m.X
  values : l.v = n.v
  program : l.G = m.G
  feeL : l.gates + m.X.length + 4 ≤ n.price
  keep : ∀ w ∈ m.X, 0 < k.d w → w ∈ l.X

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem mixed_half (bound : OppositePrice σ n a i j) : ∃ D z, MixedHalf σ n a i j g D z := by
  obtain ⟨z,hf⟩ := h.twins
  obtain ⟨τ,b,_,cmp⟩ := h.comparison
  rcases cmp with cmp|cmp
  · obtain ⟨_,hm⟩ := h.mixed cmp hf (h.stationary bound hf)
    exact ⟨_,_,hm⟩
  obtain ⟨_,hm⟩ := h.reverse.mixed cmp hf.symm (h.stationary bound hf)
  exact ⟨_,_,hm.symm⟩

theorem mixed_trace (bound : OppositePrice σ n a i j) :
    ∃ D z m f l, MixedTrace σ n a q i j r p g e s₁ k D z m f l := by
  obtain ⟨D,z,half⟩ := h.mixed_half bound
  have run := h.run.restrict half.sub
  have eq {S : List Nat} (hn : g.dst ∉ S) : omitNames [g.dst] S = S := by
    apply List.filter_eq_self.mpr
    intro w hw
    have ne : w ≠ g.dst := fun e => hn (e ▸ hw)
    simp [ne]
  obtain ⟨m,f,tr⟩ := run.trace_inputs h.ext_live half.varies (M := [g.dst])
    (by simp [h.kg]) (by simp) (by
      simp only [List.mem_singleton];rintro _ rfl;rw [Net.port,h.value'];exact half.fixed)
    (by intro s hs;rw [eq (h.row_free hs)];have := h.run.wide _ hs;omega)
  have names : m.X = n.X.erase e := by
    rw [tr.inputs,h.inputs]
    have hn : g.dst ∉ n.X.erase e := fun he =>
      h.fresh (List.mem_append_left _ (List.mem_of_mem_erase he)) rfl
    simpa [omitNames] using eq hn
  obtain ⟨l,rl,hl,sub,hv,hg,persist⟩ := tr.run.tidy_inputs half.varies
  have val := hv.trans (tr.val.trans h.value')
  have old : l.X ⊆ n.X := by rw [names] at sub;exact sub.trans List.erase_sublist.subset
  have mi : i ∈ m.X := names.symm ▸ h.left_kept
  have mj : j ∈ m.X := names.symm ▸ h.right_kept
  have := half.cost h.toClosePair bound rl hl old val sub mi mj
  have := h.positive
  have := h.fee
  have fee := tr.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Net.price] at fee
  have eq' : l.gates = m.gates := by unfold Net.price at *;omega
  have zero : bonus f k.G k.o = 0 := by unfold Net.price at *;omega
  obtain ⟨prog,_,keep⟩ := persist eq'
  refine ⟨_,_,_,_,_,h,half,bound,⟨tr,run,h.ext_live,h.kg,by unfold Net.price at *;omega,zero⟩,
    names,rl,hl,sub,val,prog,by unfold Net.price at *;omega,?_⟩
  intro w hw hd
  apply (keep w hw).2
  exact tr.used run h.ext_live zero hw (by
    intro r hr _ u hu
    rw [List.mem_singleton.mp hu]
    exact h.row_free hr) hd

end PairTail

/-! ## A common flip must reach an AND after phase-independent simplification -/

namespace MixedHalf
variable (h : MixedHalf σ n a i j g D z)
include h

theorem difference (sub : m.X ⊆ n.X) (val : m.v = n.v) (hx : D x) :
    ∀ w ∈ m.X, xor (m.v x w) (m.v (xorDir x z) w) = [i,j].contains w := by
  intro w hw
  rw [val]
  have hs := h.sub _ hx
  by_cases wi : w = i
  · subst w;simpa using bne_iff_ne.mpr (h.shift.moves _ hs).1
  by_cases wj : w = j
  · subst w;simpa using bne_iff_ne.mpr (h.shift.moves _ hs).2
  simp [wi,wj,h.shift.other _ (sub hw) wi wj _ hs]

theorem detect (run : Runs D (target σ) m) (sub : m.X ⊆ n.X) (val : m.v = n.v)
    (hx : Opposite σ a i j x) : sees m.G m.v x (xorDir x z) := by
  obtain ⟨hy,he⟩ := h.shift.turns _ hx
  apply Classical.byContradiction
  intro hn
  have lab := run.labels (h.all _ hx) (h.all _ hy) (fun g hg hc =>
    ⟨Classical.byContradiction fun e => hn ⟨g,hg,hc,g.a,.inl rfl,e⟩,
      Classical.byContradiction fun e => hn ⟨g,hg,hc,g.b,.inr rfl,e⟩⟩)
  obtain ⟨u,hu,hv,ne⟩ := h.test
  have out := lab.result run hu hv (fun w hw => (h.difference sub val hu w hw).trans
    (h.difference sub val (h.all _ hx) w hw).symm)
  have old := run.result.diff (h.all _ hx) (h.all _ hy)
  rw [he,Bool.xor_self] at old
  exact ne (bxor_false145 (out.trans old.symm))

theorem separated (run : Runs D (target σ) m) (sub : m.X ⊆ n.X) (val : m.v = n.v)
    (hi : i ∈ m.X) (hj : j ∈ m.X) (ne : i ≠ j) (di : m.d i = 1) (dj : m.d j = 1) :
    ∀ r ∈ m.R, i ∈ r → j ∉ r := by
  intro r hr ir jr
  have lone {w} (hw : w ∈ m.X) (hd : m.d w = 1) (wr : w ∈ r) :
      r.count w = 1 ∧ w ∉ (m.R.erase r).flatten ∧ w ∉ refs m.G m.o := by
    rw [m.degree (List.mem_append_left _ hw),(List.perm_cons_erase hr).flatten.count_eq,
      List.flatten_cons,List.count_append] at hd
    have := List.count_pos_iff.mpr wr
    exact ⟨by omega,List.count_eq_zero.mp (by omega),List.count_eq_zero.mp (by omega)⟩
  obtain ⟨ci,oi,ni⟩ := lone hi di ir
  obtain ⟨cj,oj,nj⟩ := lone hj dj jr
  have off {w} (hw : w ∈ refs m.G m.o) : [i,j].contains w = false := by
    simp [show w ≠ i by rintro rfl;contradiction,show w ≠ j by rintro rfl;contradiction]
  have lab : Labels m [i,j].contains := by
    constructor
    · intro s hs
      rw [parityOver_filter145,← count_over_subset (show [i,j].Nodup by simp [ne])]
      by_cases eq : s = r
      · rw [eq, List.map_cons,List.map_cons,ci,cj,List.map_nil];decide
      have hm := (List.mem_erase_of_ne eq).mpr hs
      have si : i ∉ s := fun e => oi (List.mem_flatten.mpr ⟨_,hm,e⟩)
      have sj : j ∉ s := fun e => oj (List.mem_flatten.mpr ⟨_,hm,e⟩)
      simp [List.count_eq_zero.mpr si,List.count_eq_zero.mpr sj]
    intro A ha
    have dst {w} (hw : w ∈ m.X) : A.dst ≠ w :=
      fun he => run.chain.sep (List.mem_append_left _ hw) (mem_ids.mpr ⟨_,ha,he⟩)
    rw [off (box_refs ha m.o).1,off (box_refs ha m.o).2]
    simp [dst hi,dst hj]
  obtain ⟨u,hu,hv,diff⟩ := h.test
  exact diff (bxor_false145 ((lab.result run hu hv (h.difference sub val hu)).trans
    (off (answer_ref _ _))))

end MixedHalf

namespace MixedTrace
variable (h : MixedTrace σ n a q i j r p g e s₁ k D z m f l)
include h

theorem swap : MixedTrace σ n a q j i r p g e s₁ k D z m f l :=
  ⟨h.reverse_tail,h.half.symm,h.bound.symm,h.mark,h.names,h.runL,h.norm,h.subset,h.values,
    h.program,h.feeL,h.keep⟩

theorem old : l.X ⊆ n.X := h.subset.trans (by rw [h.names];exact List.erase_sublist.subset)

theorem leftM : i ∈ m.X := h.names.symm ▸ h.left_kept
theorem rightM : j ∈ m.X := h.swap.leftM

theorem runO : Runs (Opposite σ a i j) (target σ) l := h.runL.restrict h.half.all

theorem degree_pair (hi : i ∈ l.X) (hj : j ∈ l.X) : l.d i = 1 ∧ l.d j = 1 := by
  have := h.cost_both h.bound h.runO h.norm h.old h.values hi hj
  have pi : 0 < l.d i := List.count_pos_iff.mpr (h.norm.used _ hi)
  have pj : 0 < l.d j := List.count_pos_iff.mpr (h.norm.used _ hj)
  have := nodup_length_le145 _ _ h.runL.lin.inputs h.subset
  have := h.feeL
  unfold Net.price at *
  omega

end MixedTrace

end KnuthNet
