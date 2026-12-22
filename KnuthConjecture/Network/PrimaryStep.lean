import KnuthConjecture.Network.PrimaryCut
import KnuthConjecture.Network.PrimaryMarks

set_option autoImplicit false

/-! # The two phases of a primary read in a minimum network

In a violation of A with Q ≥ 20 an input occurs at most twice. At
equality it occurs at most three times. In both cases saturation forces
two smaller equalities in the actual restricted programs.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {q i p : Nat}

/-- The triangle-free part of P at this particular list. -/
def Sharp (σ : State145) : Prop :=
  16 ≤ phi11 σ → TriangleFree σ → ¬Balanced σ →
    ∀ n : Net, Fit σ n → phi11 σ ≤ (n.price : Int) + 5

structure Primary (σ : State145) (n : Net) (q i p : Nat) : Prop where
  inst : Inst37 σ
  opt : Opt σ.Dom (target σ) (Input σ) n
  basic : Basic n
  input : q ∈ n.X
  real : i ∈ σ.Re
  same : Same σ.Dom (n.port q) (coord i)
  pivot : p ∈ σ.Fp
  odd : σ.dir p i = true

theorem Reads.primary {a : Nat → Nat} (h : Reads σ n a) (hi : Inst37 σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (hq : q ∈ n.X) :
    ∃ p, Primary σ n q (a q) p := by
  obtain ⟨hm, hs⟩ := h q hq
  obtain ⟨p, hp, hu⟩ := hi.normal.nonzero _ hm
  exact ⟨p, hi, ho, hb, hq, real_of_mem hi hm, hs, hp, hu⟩

namespace Primary

theorem restrict (h : Primary σ n q i p) (b : Bool)
    (hv : 10 < phi11 (cut11 σ (input11 i) p b)) :
    let τ := cut11 σ (input11 i) p b
    ∃ m f, Fit τ m ∧ Rebuilt τ.Dom (target τ) n m f ∧ m.X = n.X.erase q ∧
      m.price + bonus f n.G n.o + 1 + n.d q ≤ n.price := by
  intro τ
  have hi := inst11_of_inst37 h.inst
  have sub : Sub σ τ := X11.netCutSub hi (coordinateEvaluation_boolLinear i) h.pivot h.odd b
  have hf : Fixed τ.Dom (n.port q) := by
    apply (h.same.restrict sub.dom).fixed
    exact ⟨b, fun x hx => ((cut_dom11 hi (coordinateEvaluation_boolLinear i)
      h.pivot h.odd b x).mp hx).2⟩
  have ht := (h.opt.fit hi).sub sub
  obtain ⟨m, f, hm, hx, hc⟩ := ht.run.fix_input h.basic (varies_large sub.inst hv) h.input hf
  exact ⟨m, f, ht.rebuilt hm, hm, hx, hc⟩

theorem cost_bound (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (b : Bool) : phi11 σ + n.d q ≤ (n.price : Int) + 5 + cost11 σ (input11 i) p b ∨
      4 < cost11 σ (input11 i) p b := by
  by_cases hc : 4 < cost11 σ (input11 i) p b
  · exact .inr hc
  left
  unfold cost11 at hc ⊢
  obtain ⟨m, f, hm, _, _, he⟩ := h.restrict b (by omega)
  have := ih.large hm (by omega) (Nat.le_of_eq (cut_dim11 _ h.pivot b))
  omega

theorem degree (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ) :
    phi11 σ + n.d q ≤ (n.price : Int) + 9 := by
  have hav := cost_input11 (inst11_of_inst37 h.inst) (h.inst.normal.realSub i h.real)
    h.pivot h.odd false
  rw [ite_eq_left h.real] at hav
  have h0 := h.cost_bound ih hp false
  have h1 := h.cost_bound ih hp (!false)
  omega

theorem exact_cost (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (hd : (n.price : Int) + 9 ≤ phi11 σ + n.d q) (b : Bool) :
    cost11 σ (input11 i) p b = 4 := by
  have hav := cost_input11 (inst11_of_inst37 h.inst) (h.inst.normal.realSub i h.real)
    h.pivot h.odd b
  rw [ite_eq_left h.real] at hav
  have h0 := h.cost_bound ih hp b
  have h1 := h.cost_bound ih hp (!b)
  omega

theorem exact_section (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (hd : (n.price : Int) + 9 ≤ phi11 σ + n.d q) (b : Bool) :
    let τ := cut11 σ (input11 i) p b
    ∃ m f, Fit τ m ∧ Opt τ.Dom (target τ) (Input τ) m ∧
      Rebuilt τ.Dom (target τ) n m f ∧ m.X = n.X.erase q ∧
      phi11 τ = (m.price : Int) + 6 ∧ bonus f n.G n.o = 0 := by
  intro τ
  have hc : phi11 σ - phi11 τ = 4 := h.exact_cost ih hp hd b
  have hv : 14 < phi11 τ := by omega
  have hr : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ h.pivot b)
  obtain ⟨m, f, hm, he, hx, hl⟩ := h.restrict b (show 10 < phi11 τ by omega)
  have : phi11 τ ≤ (m.price : Int) + 6 := ih.large hm hv hr
  exact ⟨m, f, hm, ih.same (τ := τ) hm hv hr (by omega), he, hx, by omega, by omega⟩

theorem gates_vary (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (hd : (n.price : Int) + 9 ≤ phi11 σ + n.d q) (b : Bool) :
    ∀ j ∈ ids n.G, ¬Fixed (cut11 σ (input11 i) p b).Dom (n.port j) := by
  let τ := cut11 σ (input11 i) p b
  have hi := inst11_of_inst37 h.inst
  have ht := nonconstant h.inst (by omega)
  have hc : phi11 σ - phi11 τ = 4 := h.exact_cost ih hp hd b
  obtain ⟨_, _, hm, hm', he, _, _, hz⟩ := h.exact_section ih hp hd b
  have sub : Sub σ τ := X11.netCutSub hi (coordinateEvaluation_boolLinear i) h.pivot h.odd b
  exact he.gates_vary ((h.opt.fit hi).sub sub).run (h.opt.different ht)
    hm' (varies_large hm.inst (show 10 < phi11 τ by omega))
    (fun j hj => h.opt.only_primary hi h.basic ht h.input h.same h.pivot h.odd
      (h.opt.run.lin.ports j hj)) hz

/-- Neither phase may block an AND, regardless of its position in the program. -/
theorem no_and (h : Primary σ n q i p) (ih : Below Lower σ) (hp : 20 ≤ phi11 σ)
    (hd : (n.price : Int) + 9 ≤ phi11 σ + n.d q) (g : Box) (hg : g ∈ n.G)
    (ha : g.a = q ∨ g.b = q) : g.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have op : Op σ.Dom true (n.port q) (n.port (if g.a = q then g.b else g.a)) (n.port g.dst) := by
    have hh := h.opt.run.sound g hg
    unfold Box.ok at hh
    rw [he] at hh
    split
    · rename_i e; rw [← e]; exact hh
    · rename_i e; rw [← ha.resolve_left e]; exact hh.swap
  obtain ⟨a, d, hs⟩ := (show ∃ a d : Bool, Same σ.Dom (n.port g.dst)
    (fun x => (xor a (n.port q x)) && (xor d (n.port (if g.a = q then g.b else g.a) x))) from op)
  obtain ⟨c, hc⟩ := h.same.phase
  apply h.gates_vary ih hp hd (xor c a) g.dst (mem_ids.mpr ⟨g, hg, rfl⟩)
  have hk := cut_dom11 (inst11_of_inst37 h.inst) (coordinateEvaluation_boolLinear i)
    h.pivot h.odd (xor c a)
  apply (hs.restrict (fun x hx => ((hk x).mp hx).1)).fixed
  refine ⟨false, fun x hx => ?_⟩
  obtain ⟨hx', he'⟩ := (hk x).mp hx
  simp [hc x hx', coord, he']

/-- Without a four-term relation the two sections remain triangle-free.
    One is noncritical, so equality cannot hold on both. -/
theorem four (h : Primary σ n q i p) (ih : Below Sharp σ) (hp : 20 ≤ phi11 σ)
    (ht : TriangleFree σ) (hd : (n.price : Int) + 9 ≤ phi11 σ + n.d q) : FourAt σ i := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨b, hb⟩ := primary_unbalanced (inst11_of_inst37 h.inst) h.real h.pivot h.odd
  let τ := cut11 σ (input11 i) p b
  obtain ⟨_, hz, hc⟩ := primary_forms h.inst ht h.real h.pivot h.odd b
  change phi11 τ = phi11 σ - 4 at hc
  have hτ : Inst11 τ := cut_inst11 (inst11_of_inst37 h.inst) _ h.pivot b
  have hi := inst37_of_inst11 hτ (hτ.accepts (by omega)) hz
  have hf := (primary_triangle h.inst ht h.real h.pivot h.odd b).mpr hn
  obtain ⟨m, _, hm, _, _, he⟩ := h.restrict b (show 10 < phi11 τ by omega)
  have := ih τ hi (Nat.le_of_eq (cut_dim11 _ h.pivot b)) (by omega) hf hb m hm
  omega

#print axioms degree
#print axioms exact_section
#print axioms no_and
#print axioms four

end Primary
end KnuthNet
