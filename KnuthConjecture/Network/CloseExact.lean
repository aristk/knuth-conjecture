import KnuthConjecture.Network.PairDisjoint

set_option autoImplicit false

/-! # The transmitting phase of a private comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ ρ : State145} {a : Nat → Nat} {n m k : Net} {r : Row} {q i j p : Nat} {b : Bool}
    {g : Box} {u w e : Nat} {l : Net} {s₁ : Row}

open RowPair

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem cancelled_read (hu : u ∈ (side σ a i j p b).S) (hn : u ∉ (side σ a i j p b).Re) :
    ∃ w ∈ n.X, Same (side σ a i j p b).Dom (n.port w) (coord u) ∧
      ∃ z, PairAt σ (xor11 (a i) (a j)) (a w) z := by
  have high := h.high b
  obtain ⟨_,_,_,_,_,fit,hx,hv,sep,le,_⟩ := h.project b (by omega)
  have read : ∃ w ∈ n.X, Same (side σ a i j p b).Dom (n.port w) (coord u) := by
    apply Classical.byContradiction
    intro no
    obtain ⟨ρ,fit',rank,_,_,_,_,pr⟩ := fit.refund_separated sep hu hn (by
      intro w hw he
      rw [Net.port,hv] at he
      exact no ⟨_,List.mem_of_mem_erase (hx ▸ hw),he⟩)
    have := h.rank b
    have := h.exit.degree
    have := h.big
    have := h.price
    have he : phi11 σ - phi11 (side σ a i j p b) ≤ 8 := h.upper_cost b
    have := h.lowerIH.large fit' (by omega) (by omega)
    omega
  obtain ⟨w,hw,eq⟩ := read
  have col := coord_equal (h.sub b).inst (((h.reads _ hw).2.restrict (h.sub b).dom).symm.trans eq)
  have hm := (mem_cancel_iff h.inst h.pivot).mpr ⟨hu,hn⟩
  obtain ⟨z,pair,_⟩ := PairAt.of_cancel h.inst h.odd hm (h.read_real (List.mem_map_of_mem hw)) col
  exact ⟨w,hw,eq,z,pair⟩

theorem away (hw : w ∈ n.X) (wi : w ≠ i) (wj : w ≠ j) : w ∉ r := by
  intro hm
  have he := h.row.mem_iff.mp hm
  simp [wi,wj,h.fit.run.lin.sep hw h.exit.aux] at he

theorem primary_out (hw : w ∈ n.X) (wi : w ≠ i) (wj : w ≠ j)
    (pair : PairAt σ (xor11 (a i) (a j)) (a w) u) : w ≠ e := by
  intro eq
  subst w
  obtain ⟨_,hs,_⟩ := h.primary_block hw h.first.gate h.first.conj h.other
    (.inr ⟨_,h.arg,h.apart,.inr (.inl ⟨_,h.exit⟩)⟩)
  obtain ⟨z,hz,ze,all⟩ := hs.flip
  have inj {x y : Nat} := h.reads.injective (i := x) (j := y) h.opt
    (nonconstant h.inst (by have := h.big;omega))
  have zi := all _ h.pair.left (fun e => wi (inj hw h.left e.symm))
  have zj := all _ h.pair.right (fun e => wj (inj hw h.right e.symm))
  have zu := all _ pair.right (pair.ne h.pivot h.odd).symm
  have := pair.dir (boolLinear_pair114 _ _) hz
  simp [ze,zu,xor11,zi,zj] at this

theorem private_out (hw : w ∈ n.X) (wi : w ≠ i) (wj : w ≠ j)
    (pair : PairAt σ (xor11 (a i) (a j)) (a w) u) : w ∉ n.soleInputs s₁ := by
  intro mem
  have sw := (privateInputs.mem.mp mem).1
  obtain ⟨pe,sm⟩ := h.mate.resolve_left (by rintro ⟨rfl,_⟩;simp at sw)
  have len : s₁.length = 3 := by
    have := h.basic.normal.wide _ pe.row
    have := List.length_pos_of_mem mem
    have he := pe.low h.toMainCase sm
    change s₁.length + (n.soleInputs s₁).length ≤ 4 at he
    omega
  obtain ⟨t,pr⟩ := three_perm len pe.mem sw (h.fit.run.lin.sep hw pe.aux).symm
  have tu := h.fit.run.lin.rows t (List.mem_flatten.mpr ⟨_,pe.row,pr.mem_iff.mpr (by simp)⟩)
  have tx := (List.mem_append.mp tu).resolve_right (fun ty => pe.no_mixed h.toMainCase h.pack sm
    ty (pr.trans ((List.Perm.swap _ _ []).cons e)) (by simp [List.cons_subset,hw]))
  obtain ⟨p',other⟩ := h.close_pair h.pack h.max h.first h.other h.arg h.apart.symm pe
    (.inr ⟨h.exit,h.small⟩) hw tx pr
  obtain ⟨z,hz,zw,_,off⟩ := other.flip
  have inj {x y : Nat} := h.reads.injective (i := x) (j := y) h.opt
    (nonconstant h.inst (by have := h.big;omega))
  have hi := off _ h.pair.left (fun he => wi (inj hw h.left he.symm))
    (fun he => h.disjoint (inj h.left tx he ▸ other.jr))
  have hj := off _ h.pair.right (fun he => wj (inj hw h.right he.symm))
    (fun he => h.reverse.disjoint (inj h.right tx he ▸ other.jr))
  have eq : u = a t := by
    apply Classical.byContradiction
    intro ne
    have hu := off _ pair.right (pair.ne h.pivot h.odd).symm ne
    have := pair.dir (boolLinear_pair114 _ _) hz
    simp [zw,hu,xor11,hi,hj] at this
  have same := h.value.trans (pair.form (boolLinear_pair114 _ _))
  rw [eq] at same
  exact h.apart (h.opt.aux_distinct (nonconstant h.inst (by have := h.big;omega))
    h.basic h.exit.aux (h.first.mem h.other) (same.trans other.value.symm))

end ClosePair

/-! ## Counting an additional mark on a comparison section -/

open RowPair

theorem Fit.merge (h : Fit σ n) (hp : 10 < phi11 σ) (hi : i ∈ n.X) (hj : j ∈ n.X)
    (ne : i ≠ j) (eq : Same σ.Dom (n.port i) (n.port j)) :
    ∃ m, Fit σ m ∧ m.price + 1 = n.price := by
  obtain ⟨m,run,hx,hv,fee,_⟩ := h.run.identify hi hj ne eq.symm (varies_large h.inst hp)
  refine ⟨_,⟨h.inst,run,?_⟩,fee⟩
  rw [hx,hv]
  exact h.atoms.subset List.erase_subset

theorem Basic.width_single (hb : Basic n) (hr : r ∈ n.R) (w : Nat) :
    2 ≤ (omitNames [w] r).length := by
  have he := length_omit [w] r (by simp)
  have := hb.normal.wide _ hr
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,(hb.normal.distinct _ hr).count]
    at he
  split at he <;> omega

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem extra (hs : Sub (side σ a i j p b) ρ) (hp : 10 < phi11 ρ)
    (hw : w ∈ n.X) (wi : w ≠ i) (wj : w ≠ j) (hf : Fixed ρ.Dom (n.port w)) :
    ∃ m, Fit ρ m ∧ m.price + 5 ≤ n.price := by
  have ht := h.fit.sub (sub_trans (h.sub b) hs)
  have eq := h.fit.run.lin.sep hw h.exit.aux
  have iq := h.fit.run.lin.sep h.left h.exit.aux
  have jq := h.fit.run.lin.sep h.right h.exit.aux
  have wide (s) (he : s ∈ (n.turn q r).R) : 2 ≤ (omitNames [q,w] s).length := by
    have off : q ∉ s := fun ho => h.exit.outside (List.mem_flatten.mpr ⟨_,he,ho⟩)
    have hh : omitNames [q,w] s = omitNames [w] s := by
      apply List.filter_congr
      intro t ht
      simp [show t ≠ q from fun e => off (e ▸ ht)]
    rw [hh]
    exact h.basic.width_single (List.mem_of_mem_erase he) w
  obtain ⟨m,f,tr⟩ := (h.turn.run ht.run).trace_inputs h.basic.live (varies_large ht.inst hp)
    (M := [q,w]) (by simp [List.cons_subset,Net.turn,hw]) (by simp [eq.symm])
    (by intro i hi;rcases List.mem_cons.mp hi with rfl|hi
        · exact (h.fixed b).restrict hs.dom
        rw [List.mem_singleton.mp hi];exact hf) wide
  have mv : m.v = n.v := tr.val
  have fit : Fit ρ m := by
    refine ⟨ht.inst,tr.run,?_⟩
    rw [mv,tr.inputs]
    apply ht.atoms.subset
    intro l hl
    obtain ⟨mem,ne⟩ := mem_omit.mp hl
    exact (List.mem_cons.mp mem).resolve_left (fun e => ne (by simp [e]))
  have has (t) (ht : t ∈ n.X) (ne : t ≠ q) (ne' : t ≠ w) : t ∈ m.X := by
    rw [tr.inputs]
    exact mem_omit.mpr ⟨List.mem_cons_of_mem _ ht,by simp [ne,ne']⟩
  obtain ⟨k,fit',fee⟩ := fit.merge hp (has _ h.left iq wi.symm) (has _ h.right jq wj.symm)
    h.ne (by rw [Net.port,Net.port,mv];exact (h.clash b).restrict hs.dom)
  have hh := tr.price
  rw [h.turn_price] at hh
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil] at hh
  have hd := h.turn.count (List.mem_append_left _ hw)
  rw [List.count_eq_zero.mpr (h.away hw wi wj)] at hd
  have := h.turn.one h.basic q (List.mem_append_right _ h.exit.aux) h.qr
  have := h.exit.degree
  have := h.degrees hw
  exact ⟨_,fit',by omega⟩

end ClosePair

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem extra (hs : Sub (side σ a i j p b) ρ) (hp : 10 < phi11 ρ)
    (block : Fixed (side σ a i j p b).Dom (n.port g.dst))
    (hw : w ∈ n.X) (wi : w ≠ i) (wj : w ≠ j) (hf : Fixed ρ.Dom (n.port w))
    (pair : PairAt σ (xor11 (a i) (a j)) (a w) u) : ∃ m, Fit ρ m ∧ m.price + 7 ≤ n.price := by
  have we := h.primary_out hw wi wj pair
  have wx := (List.mem_erase_of_ne we).mpr hw
  have hd : 1 ≤ k.d w := by
    have he := h.degree wx
    rw [List.count_eq_zero.mpr (h.away hw wi wj)] at he
    have := h.degrees hw
    by_cases mem : w ∈ s₁
    · have pe := (h.mate.resolve_left (by rintro ⟨rfl,_⟩;simp at mem)).1
      rw [count_once (h.basic.normal.distinct _ pe.row) mem] at he
      have ne : n.d w ≠ 1 := fun e => h.private_out hw wi wj pair
        (privateInputs.mem.mpr ⟨mem,hw,e⟩)
      omega
    rw [List.count_eq_zero.mpr mem] at he
    omega
  obtain ⟨m,_,_,fit,mv,mx,le⟩ := h.trace (sub_trans (h.sub b) hs) hp (block.restrict hs.dom)
    (W := [w]) (by simp [List.cons_subset,wx]) (by simp)
    (fun t ht => List.mem_singleton.mp ht ▸ hf)
    (fun _ he => h.basic.width_single (List.mem_of_mem_erase (h.rows he)) _)
  have mx' (t) (ht : t ∈ n.X.erase e) (ne : t ≠ w) : t ∈ m.X := by
    rw [mx];exact mem_omit.mpr ⟨ht,by simp [ne]⟩
  obtain ⟨k,fit',fee⟩ := fit.merge hp (mx' _ h.left_kept wi.symm) (mx' _ h.right_kept wj.symm)
    h.ne (by rw [Net.port,Net.port,mv];exact (h.clash b).restrict hs.dom)
  have := h.positive
  simp at le
  exact ⟨_,fit',by omega⟩

end PairTail

/-! ## A private comparison passes on equality of signs -/

open RowPair

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem left_degree : k.d i + 1 = n.d i := by
  have he := h.degree h.left_kept
  rw [count_once (h.basic.normal.distinct _ h.exit.row) h.ir,
    List.count_eq_zero.mpr h.disjoint,Nat.add_zero] at he
  exact he

theorem right_degree : k.d j + 1 = n.d j := by
  have he := h.degree h.right_kept
  rw [count_once (h.basic.normal.distinct _ h.exit.row) h.jr,
    List.count_eq_zero.mpr h.reverse.disjoint,Nat.add_zero] at he
  exact he

theorem repeated_leaf : 1 ≤ k.d i + k.d j := by
  have := h.left_degree
  have := h.right_degree
  have := h.repeat_one
  omega

theorem fix_both (hs : Sub σ ρ) (hp : 10 < phi11 ρ)
    (block : Fixed ρ.Dom (n.port g.dst)) (fi : Fixed ρ.Dom (n.port i))
    (fj : Fixed ρ.Dom (n.port j)) :
    ∃ m f, InputTrace ρ.Dom (target ρ) k m [g.dst,i,j] f ∧ Fit ρ m ∧
      m.v = n.v ∧ m.X = omitNames [i,j] (n.X.erase e) ∧
      m.price + 5 + (s₁.length - 3) + k.d g.dst + k.d i + k.d j +
        bonus f k.G k.o ≤ n.price := by
  have sub : [i,j] ⊆ n.X.erase e := by simp [List.cons_subset,h.left_kept,h.right_kept]
  obtain ⟨m,f,tr,fit,hv,hx,fee⟩ := h.trace hs hp block sub (by simp [h.ne])
    (by intro t ht; simp at ht;rcases ht with rfl|rfl <;> assumption)
    (fun s he => h.width [i,j] (by simp) s (h.rows he))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
    List.length_nil] at fee
  exact ⟨_,_,tr,fit,hv,hx,by omega⟩

end PairTail

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem clean (fee : cost11 σ (xor11 (a i) (a j)) p b = 4 ∨
    (cost11 σ (xor11 (a i) (a j)) p b = 6 ∧ Fixed (side σ a i j p b).Dom (n.port g.dst))) :
    Inst37 (side σ a i j p b) := by
  have ht := (h.sub b).inst
  have := h.big
  have := h.price
  have := h.rank b
  change phi11 σ - phi11 (side σ a i j p b) = 4 ∨
    (phi11 σ - phi11 (side σ a i j p b) = 6 ∧ _) at fee
  have hp : 16 ≤ phi11 (side σ a i j p b) := by omega
  apply inst37_of_inst11 ht (ht.accepts (by omega))
  apply Nat.sub_eq_zero_of_le
  apply nodup_length_le145 _ _ ht.pre.Snodup
  intro c hc
  apply Classical.byContradiction
  intro no
  obtain ⟨w,hw,eq,u,pair⟩ := h.cancelled_read hc no
  obtain ⟨ρ,hs,_,le,dim,fix⟩ := zero_section ht (ht.accepts (by omega)) (by omega) hc no
  have fw := (eq.restrict hs.dom).fixed fix
  by_cases same : w = i ∨ w = j
  · have fi : Fixed ρ.Dom (n.port i) :=
      same.elim (fun e => e ▸ fw) (fun e => ((h.clash b).restrict hs.dom).fixed (e ▸ fw))
    have fj := ((h.clash b).symm.restrict hs.dom).fixed fi
    rcases fee with a|⟨a,block⟩
    · obtain ⟨m,_,_,fit,_,hh⟩ := h.fix hs (by omega) fi
      have := h.lowerIH.large fit (by omega) (by omega)
      have := h.repeat_one
      have := h.degrees h.left
      have := h.degrees h.right
      have := h.exit.degree
      omega
    obtain ⟨k,pk⟩ := h.tail
    obtain ⟨m,_,_,fit,_,_,hh⟩ := pk.fix_both (sub_trans (h.sub b) hs) (by omega)
      (block.restrict hs.dom) fi fj
    have := h.lowerIH.large fit (by omega) (by omega)
    have := pk.repeated_leaf
    have := pk.positive
    omega
  obtain ⟨wi,wj⟩ := not_or.mp same
  rcases fee with a|⟨a,block⟩
  · obtain ⟨m,fit,hh⟩ := h.extra hs (by omega) hw wi wj fw
    have := h.lowerIH.large fit (by omega) (by omega)
    omega
  obtain ⟨k,pk⟩ := h.tail
  obtain ⟨m,fit,hh⟩ := pk.extra hs (by omega) block hw wi wj fw pair
  have := h.lowerIH.large fit (by omega) (by omega)
  omega

theorem block_eight (block : Fixed (side σ a i j p b).Dom (n.port g.dst)) :
    cost11 σ (xor11 (a i) (a j)) p b = 8 := by
  have ne : cost11 σ (xor11 (a i) (a j)) p b ≠ 6 := by
    intro he
    have clean := h.clean (.inr ⟨he,block⟩)
    obtain ⟨k,hk⟩ := h.face.cancelled he h.pair
    obtain ⟨hm,hn⟩ := (mem_cancel_iff h.inst h.pivot).mp hk
    exact hn (real_of_mem clean hm)
  have := h.blocking_cost block
  have := h.upper_cost b
  have := cost_even11 σ (xor11 (a i) (a j)) p b
  omega

theorem comparison : ∃ τ b, Fixed (side σ a i j p (!b)).Dom (n.port g.dst) ∧
    (KnuthChart.Comparison σ τ (a i) (a j) p b ∨
      KnuthChart.Comparison σ τ (a j) (a i) p b) := by
  obtain ⟨d,hd⟩ := h.face.blocking h.first.gate h.first.conj h.arg
  let b := !d
  have hb : cost11 σ (xor11 (a i) (a j)) p b = 4 := by
    have := h.block_eight hd
    have := h.lower_cost (!d)
    have := cost_avg11 h.fit.inst (xor11 (a i) (a j)) h.pivot d
    unfold b;omega
  have hc := h.clean (.inl hb)
  let τ := side σ a i j p b
  have pr : phi11 τ = phi11 σ - 4 := by
    change phi11 σ - phi11 τ = 4 at hb;omega
  have face := Face.cut h.inst h.free (boolLinear_pair114 (a i) (a j)) h.pivot h.odd hc
  refine ⟨τ,b,by simpa only [b,Bool.not_not] using hd,?_⟩
  by_cases hj : a j ∈ τ.Re
  · right
    have swap : xor11 (a j) (a i) = xor11 (a i) (a j) := by funext x;exact Bool.xor_comm _ _
    refine ⟨by rw [swap];exact face,h.pair.right,h.pair.left,h.pivot,h.different.symm,
      by rw [swap],pr,?_⟩
    intro hi
    exact h.pair.ne h.pivot h.odd ((same_of_col face.sub.inst (h.pair.equal h.pivot h.odd)).name
      face.sub.inst (hc.normal.realSub _ hi) (hc.normal.realSub _ hj))
  exact .inl ⟨face,h.pair.left,h.pair.right,h.pivot,h.different,rfl,pr,hj⟩

#print axioms comparison

end ClosePair

end KnuthNet
