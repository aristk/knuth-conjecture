import KnuthConjecture.Network.Fourth

set_option autoImplicit false

/-! # The two sections of a branching bottom XOR -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

theorem Anti.balanced {σ : State145} (h : Anti σ) (hi : Inst37 σ) (hp : 16 < phi11 σ) :
    Balanced σ := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨v,hv,_,hm⟩ := chart_shift hz
  have hc := inst11_of_inst37 hi
  apply KnuthSpectrum.anti_critical (full hc hi.noAux) hv _ (by rwa [Q_eq hc hi.noAux])
  intro y hy
  rw [← point_spec, Ne, ← point_spec, hm _ hy]
  have := he (σ.point y) ⟨y,rfl⟩
  cases h1 : target σ (σ.point y) <;> cases h2 : target σ (xorDir (σ.point y) z) <;>
    simp_all only [Bool.false_xor,Bool.xor_self,Bool.false_eq_true,not_false_eq_true,
      not_true_eq_false, iff_self]

structure Fork (σ : State145) (n : Net) (a : Nat → Nat) (g : Box) (G : Program) (p : Nat) :
    Prop extends Fourth σ n a where
  head : n.G = g :: G
  lin : g.conj = false
  branch : 2 ≤ (refs G n.o).count g.dst
  pivot : p ∈ σ.Fp
  different : σ.dir p (a g.a) ≠ σ.dir p (a g.b)

namespace Fork

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {g : Box} {G : Program} {p i : Nat}
  {b : Bool}

theorem shape (h : Fork σ n a g G p) : Chain n.X (g :: G) n.o := h.head ▸ h.chain

theorem left (h : Fork σ n a g G p) : g.a ∈ n.X := h.shape.1

theorem right (h : Fork σ n a g G p) : g.b ∈ n.X := h.shape.2.1

theorem ne (h : Fork σ n a g G p) : g.a ≠ g.b :=
  h.opt.different h.varies g (by rw [h.head]; exact List.mem_cons_self)

theorem tail (h : Fork σ n a g G p) : Chain (g.dst :: n.X) G n.o := h.shape.2.2.2

theorem live (h : Fork σ n a g G p) : Live G n.o :=
  (show Live (g :: G) n.o from h.head ▸ h.basic.live).tail h.shape

theorem tail_sound (h : Fork σ n a g G p) (sub : Sub σ τ) : Sound τ.Dom n.v G :=
  (show Sound τ.Dom n.v (g :: G) from h.head ▸ (h.fit.sub sub).run.sound).tail

abbrev line (a : Nat → Nat) (g : Box) := xor11 (a g.a) (a g.b)

abbrev side (σ : State145) (a : Nat → Nat) (g : Box) (p : Nat) (b : Bool) :=
  cut11 σ (line a g) p b

theorem odd (h : Fork σ n a g G p) : line a g (σ.dir p) = true := bne_iff_ne.mpr h.different

theorem sub (h : Fork σ n a g G p) (b) : Sub σ (side σ a g p b) :=
  X11.netCutSub h.fit.inst (boolLinear_pair114 _ _) h.pivot h.odd b

theorem dim (h : Fork σ n a g G p) (b) :
    (side σ a g p b).Fp.length + 1 = σ.Fp.length := cut_dim11 _ h.pivot b

theorem clash (h : Fork σ n a g G p) (b) :
    Same (side σ a g p b).Dom (n.port g.a) (n.port g.b) := by
  have hs := h.sub b
  refine ((h.reads _ h.left).2.restrict hs.dom).trans (Same.trans ?_
    ((h.reads _ h.right).2.restrict hs.dom).symm)
  exact ⟨b,fun x hx => ((cut_dom11 h.fit.inst (boolLinear_pair114 _ _) h.pivot h.odd b x).mp hx).2⟩

theorem fixed (h : Fork σ n a g G p) (b) :
    Fixed (side σ a g p b).Dom (n.port g.dst) := by
  have hs := (h.fit.sub (h.sub b)).run.sound g (by rw [h.head]; exact List.mem_cons_self)
  unfold Box.ok at hs
  rw [h.lin] at hs
  exact Same.fixed hs (h.clash b)

/-- Identify the two primary labels and remove the first gate.
    Each use of its output marks a position in the remaining circuit. -/
theorem project (h : Fork σ n a g G p) (b) (hq : 10 < phi11 (side σ a g p b)) :
    let τ := side σ a g p b
    ∃ (f : Wiring) (r : Nat),
      Reduction τ n (n.X.erase g.b) (rewrite f G) r f ∧ Action f G ∧
      f g.dst = none ∧ f g.b = some g.a ∧
      (rewrite f G).length + (refs G n.o).count g.dst + bonus f G n.o ≤ G.length := by
  intro τ
  let k i := if i = g.dst then none else if i = g.b then some g.a else some i
  have hn := h.shape.2.2.1
  have hk (i) (hi : i ∈ n.X) : k i = if i = g.b then some g.a else some i :=
    ite_eq_right (show i ≠ g.dst from fun e => hn (e ▸ hi))
  have hs := h.sub b
  have hh : Faithful τ.Dom n.v k (g.dst :: n.X) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (h.fixed b).same (by simp [k,signal]; exact Fixed.const _ _)
    rw [hk _ hi]
    split
    · subst i; exact (h.clash b).symm
    exact Same.refl _ _
  have ht := h.tail_sound hs
  obtain ⟨f,hm,hf,ha,_⟩ := h.tail.propagate_fixed ht hh
  have fix : f g.dst = none := (hm _ List.mem_cons_self).trans (ite_eq_left rfl)
  have old (i) (hi : i ∈ n.X) := (hm _ (List.mem_cons_of_mem _ hi)).trans (hk _ hi)
  have hb : f g.b = some g.a := (old _ h.right).trans (ite_eq_left rfl)
  have nd := h.opt.run.lin.inputs
  have id (i) (hi : i ∈ n.X.erase g.b) : f i = some i :=
    (old _ (List.mem_of_mem_erase hi)).trans (ite_eq_right (nd.mem_erase_iff.mp hi).1)
  have arr : Arrives f n.X (n.X.erase g.b) := by
    intro i hi j hj
    by_cases he : i = g.b
    · rw [he,hb] at hj
      exact Option.some.inj hj ▸ (List.mem_erase_of_ne h.ne).mpr h.left
    have hu := (List.mem_erase_of_ne he).mpr hi
    exact Option.some.inj ((id i hu).symm.trans hj) ▸ hu
  have arr' : Arrives f (g.dst :: n.X) (n.X.erase g.b) := by
    intro i hi j hj
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [fix] at hj; contradiction
    exact arr _ hi _ hj
  obtain ⟨r,ho⟩ : ∃ r, f n.o = some r := by
    cases he : f n.o with
    | none =>
      have hfo := hf n.o h.tail.answer
      rw [he] at hfo
      exact (varies_large hs.inst hq ((h.fit.sub hs).run.result.fixed
        (hfo.fixed (Fixed.const _ _)))).elim
    | some r => exact ⟨r,rfl⟩
  refine ⟨f,r,⟨fun _ hi => List.mem_of_mem_erase hi,nd.erase _,?_,id,arr,?_,ho,
    h.tail.rewrite_ok ha arr' (fun _ hi => h.tail.sep
      (List.mem_cons_of_mem _ (List.mem_of_mem_erase hi))) ho,
    h.tail.rewrite_sound ht hf,?_⟩,ha,fix,hb,
    h.tail.mark_fee h.live ha ho List.mem_cons_self fix⟩
  · rw [List.length_erase_of_mem h.right]
    have := List.length_pos_of_mem h.right
    omega
  · intro i hi
    rw [h.head] at hi
    apply hf
    rcases List.mem_append.mp hi with hm | hm
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hm)
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.mem_append_left _ List.mem_cons_self
    exact List.mem_append_right _ hm
  obtain ⟨P,L,hr,hl⟩ := ha.routing
  rw [h.head]
  refine ⟨P,g.a :: L,hr.discard (by simp) (by simp) (by simp [fix]) ?_,by
    simp only [List.length_cons]; omega⟩
  intro i hi hn'
  have eq := id _ ((List.mem_erase_of_ne h.ne).mpr h.left)
  have := (hi.elim (fun e => Option.some.inj (eq.symm.trans e))
    (fun e => Option.some.inj (hb.symm.trans e)))
  exact (hn' (List.mem_cons.mpr (.inl this.symm))).elim

#print axioms project

theorem separates_side (h : Fork σ n a g G p) (b : Bool) {m : Net}
    (hx : m.X = n.X.erase g.b) (hv : m.v = n.v) : Separates (side σ a g p b).Dom m := by
  intro x hx' y hy' he
  rw [hx,hv] at he
  apply h.applies (h.sub b) _ hx' _ hy'
  intro q hq
  by_cases hn : q = g.b
  · subst q
    exact (h.clash b).symm.agree hx' hy' (he _ ((List.mem_erase_of_ne h.ne).mpr h.left))
  exact he _ ((List.mem_erase_of_ne hn).mpr hq)

theorem cost_lower (h : Fork σ n a g G p) (b) : 6 ≤ cost11 σ (line a g) p b := by
  have hp := h.big
  have hv := h.price
  have hd := h.dim b
  have he := cost_even11 σ (line a g) p b
  apply Int.le_of_not_gt
  intro hn
  let τ := side σ a g p b
  change phi11 σ - phi11 τ < 6 at hn
  change (phi11 σ - phi11 τ) % 2 = 0 at he
  have hq : 14 < phi11 τ := by omega
  obtain ⟨f,r,hr,_,_,_,hl⟩ := h.project b (by change 10 < phi11 τ; omega)
  let m : Net := ⟨n.X.erase g.b,[],[],rewrite f G,r,n.v⟩
  have hm : Fit τ m := hr.fit h.fit (h.sub b) h.ordinary (List.Sublist.refl _)
    (fun _ x => x) hr.nd hr.chain
  have hm' : m.price + 4 ≤ n.price := by
    have := h.branch
    have := List.length_pos_of_mem h.right
    simp only [Net.price, Net.gates, m, h.rows, h.head,List.length_cons, List.flatten_nil,
      List.length_nil, List.length_erase_of_mem h.right]
    omega
  change τ.Fp.length + 1 = σ.Fp.length at hd
  have heq := (h.paid hm hq (by omega) (by omega)).1
  have clean : Inst37 τ := by
    apply inst37_of_inst11 hm.inst (hm.inst.accepts (by omega))
    apply Nat.sub_eq_zero_of_le
    apply nodup_length_le145 _ _ hm.inst.pre.Snodup
    intro i hi
    apply Classical.byContradiction
    intro hu
    have hz := (h.lowerIH.zero_group hm hq (by omega) heq hi hu).1
    obtain ⟨ρ,hh,hd',_,_,_,_,hp'⟩ := hm.refund_separated (h.separates_side b rfl rfl) hi hu hz
    have := h.lowerIH.large hh (by omega) (by omega)
    omega
  have hc : Face σ τ (line a g) b := Face.cut h.inst h.freeList (boolLinear_pair114 _ _) h.pivot h.odd clean
  have ht := (hr.tight h.toEquality hp h.index h.ordinary hc hd (by change phi11 τ = _; omega)).1
  rw [h.head, List.length_cons] at ht
  have := h.branch
  omega

theorem cost (h : Fork σ n a g G p) (b) : cost11 σ (line a g) p b = 6 := by
  have := h.cost_lower b
  have := h.cost_lower (!b)
  have := cost_avg11 h.fit.inst (line a g) h.pivot b
  omega

theorem pot (h : Fork σ n a g G p) (b) :
    phi11 (side σ a g p b) = 2 * (side σ a g p b).Fp.length + 4 ∧
    14 ≤ phi11 (side σ a g p b) := by
  have hc : phi11 σ - phi11 (side σ a g p b) = 6 := h.cost b
  have := h.big
  have := h.index
  have := h.dim b
  have eq : phi11 σ = 2 * (σ.Fp.length : Int) + 8 := by rw [phi11,h.inst.noAux]; omega
  omega

theorem reduced (h : Fork σ n a g G p) (b) :
    let τ := side σ a g p b
    ∃ m, Fit τ m ∧ Separates τ.Dom m ∧ m.X = n.X.erase g.b ∧ m.v = n.v ∧ m.Y = [] ∧
      m.G.length ≤ τ.Fp.length ∧ m.X.length = τ.Fp.length := by
  intro τ
  obtain ⟨f,r,hr,_,_,_,hl⟩ := h.project b (by have := (h.pot b).2; omega)
  let m : Net := ⟨n.X.erase g.b,[],[],rewrite f G,r,n.v⟩
  have hm : Fit τ m := hr.fit h.fit (h.sub b) h.ordinary (List.Sublist.refl _)
    (fun _ x => x) hr.nd hr.chain
  refine ⟨m,hm,h.separates_side b rfl rfl,rfl,rfl,rfl,?_,?_⟩
  · have := h.branch
    have hh := h.dimensions.2.1
    rw [h.head, List.length_cons] at hh
    have := h.dim b
    change (rewrite f G).length ≤ (side σ a g p b).Fp.length
    omega
  have := hr.size
  have := h.dimensions.1
  have := h.dim b
  change (n.X.erase g.b).length = (side σ a g p b).Fp.length
  omega

#print axioms cost
#print axioms reduced

end Fork
end KnuthNet
