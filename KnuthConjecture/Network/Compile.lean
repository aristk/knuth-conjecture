import KnuthConjecture.Network.Cherry
import KnuthConjecture.Small.KnuthOutputGuard

set_option autoImplicit false

/-! # Compiling an ordinary network back into a circuit -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {s t : Sig} {G : Program} {o : Nat} {v : Values}
variable {D : Domain} {e : Bits → Bits} {c : Circuit} {w : Wire}

def loaded (c : Circuit) (w : Wire) : Sig := fun x => getWire x (runCircuitAux x [] c) w

theorem Same.pull (h : Same D s t) (he : ∀ x, D (e x)) :
    Same (fun _ => True) (s ∘ e) (t ∘ e) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun x _ => hb _ (he x)⟩

theorem Op.pull {u : Sig} {b : Bool} (h : Op D b s t u) (he : ∀ x, D (e x)) :
    Op (fun _ => True) b (s ∘ e) (t ∘ e) (u ∘ e) := by
  cases b
  · exact Same.pull h he
  obtain ⟨a, a', ha⟩ := (show ∃ a a', Same D u (fun x => xor a (s x) && xor a' (t x)) from h)
  exact ⟨a, a', ha.pull he⟩

theorem Op.gate {u : Sig} {b : Bool} (h : Op (fun _ => True) b s t u) :
    ∃ fn : GateFn, ∀ x, evalGate fn (s x) (t x) = u x := by
  cases b
  · obtain ⟨c, hc⟩ := Same.phase (show Same (fun _ => True) u (fun x => xor (s x) (t x)) from h)
    exact ⟨.xorLike c, fun x => by rw [hc _ trivial, evalGate, Bool.xor_comm c]⟩
  obtain ⟨a, a', ha⟩ := (show ∃ a a', Same (fun _ => True) u
    (fun x => xor a (s x) && xor a' (t x)) from h)
  obtain ⟨c, hc⟩ := ha.phase
  exact ⟨.andLike a a' c, fun x => by
    rw [hc _ trivial, evalGate, Bool.xor_comm c, Bool.xor_comm a, Bool.xor_comm a']⟩

theorem loaded.append (hw : wireRefOk c.length w) (g : GateDef) :
    wireRefOk (c ++ [g]).length w ∧ loaded (c ++ [g]) w = loaded c w := by
  cases w with
  | inp => exact ⟨trivial, rfl⟩
  | const => exact ⟨trivial, rfl⟩
  | gate k =>
    change k < c.length at hw
    refine ⟨by simp [wireRefOk]; omega, ?_⟩
    funext x
    simp only [loaded, getWire, KnuthOutputGuard.runCircuitAux_append, List.nil_append, runCircuitAux]
    exact getD_append_lt _ _ _ _ (by rw [runCircuitAux_length]; exact hw)

theorem loaded.last (c : Circuit) (g : GateDef) (x : Bits) :
    circuitOutput (c ++ [g]) x = evalGate g.fn (loaded c g.lhs x) (loaded c g.rhs x) ∧
    loaded (c ++ [g]) (.gate c.length) x = circuitOutput (c ++ [g]) x := by
  simp only [loaded, getWire, circuitOutput, KnuthOutputGuard.runCircuitAux_append,
    List.nil_append, runCircuitAux, List.getLastD_concat, true_and]
  conv => lhs; arg 2; rw [← runCircuitAux_length x [] c]
  exact getD_append_eq _ _ _

/-- Prefix wires realize the available signals up to input phases.
    The final gate absorbs the output phase. -/
theorem Chain.compile (h : Chain U G o) (hl : Live G o) (hg : G ≠ [])
    (hs : Sound D v G) (hr : Same D s (wire v o)) (he : ∀ x, D (e x))
    (hf : WFFrom 0 c)
    (hu : ∀ i ∈ U, ∃ w, wireRefOk c.length w ∧
      Same (fun _ => True) (loaded c w) (wire v i ∘ e)) :
    ∃ d : Circuit, WFFrom 0 d ∧ d.length = c.length + G.length ∧
      ∀ x, circuitOutput d x = s (e x) := by
  induction G generalizing U c with
  | nil => contradiction
  | cons g G ih =>
    obtain ⟨l, h1, hl'⟩ := hu g.a h.1
    obtain ⟨r, h2, hr'⟩ := hu g.b h.2.1
    have hop := (Op.pull hs.head he).congr hl' hr' (Same.refl _ _)
    have wf (fn : GateFn) : WFFrom 0 (c ++ [⟨fn, l, r⟩]) :=
      WFFrom_append_singleton _ _ _ hf (by simpa using h1) (by simpa using h2)
    by_cases hnil : G = []
    · subst G
      have eq : g.dst = o := List.mem_singleton.mp (hl.first h)
      have hd : Same D s (wire v g.dst) := eq.symm ▸ hr
      obtain ⟨fn, hc⟩ := (hop.congr (Same.refl _ _) (Same.refl _ _) (hd.pull he)).gate
      exact ⟨_, wf fn, by simp, fun x => (loaded.last _ _ x).1.trans (hc x)⟩
    obtain ⟨fn, hc⟩ := hop.gate
    let gd : GateDef := ⟨fn, l, r⟩
    obtain ⟨d, hw, hlen, hout⟩ :=
        ih h.2.2.2 (hl.tail h) hnil hs.tail (wf fn) (by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · refine ⟨.gate c.length, by simp [wireRefOk], Same.of_eq ?_⟩
            intro x _
            exact (loaded.last c gd x).2.trans ((loaded.last _ _ x).1.trans (hc x))
          obtain ⟨w, hw, hw'⟩ := hu i hi
          exact ⟨w, (loaded.append hw gd).1, (loaded.append hw gd).2.symm ▸ hw'⟩)
    exact ⟨d, hw, by simp at hlen ⊢; omega, hout⟩

#print axioms Chain.compile

theorem Opt.compile {n : Net} {A : Sig → Prop} (ho : Opt D s A n)
    (hb : Basic n) (hp : NoPair n.R) (hz : n.surplus ≤ 3) (hl : 2 ≤ n.X.length)
    (he : ∀ x, D (e x))
    (ha : ∀ i ∈ n.X, ∃ j, Same (fun _ => True) (coord j) (n.port i ∘ e)) :
    ∃ d : Circuit, WFFrom 0 d ∧ d.length = n.gates ∧ ∀ x, circuitOutput d x = s (e x) := by
  obtain ⟨m, hm, _, hx, hy, hr, hprice, hv, _⟩ := ho.ordinary hb hp hz
  have hc : Chain n.X m.G m.o := by simpa [Net.U, hx, hy] using hm.run.chain
  have hg : m.G.length = n.gates := by simpa [Net.price, Net.gates, hr, hx] using hprice
  have := ho.run.inputs_le hb
  have hn := List.ne_nil_of_length_pos (by omega : 0 < m.G.length)
  obtain ⟨d, hw, hlen, heq⟩ := hc.compile hm.live hn hm.run.sound hm.run.result he
    (c := []) trivial (by
      intro i hi
      obtain ⟨j, hj⟩ := ha i hi
      refine ⟨.inp j, trivial, ?_⟩
      change Same _ (coord j) (m.port i ∘ e)
      rwa [hv _ hi])
  exact ⟨d, hw, by simpa using hlen.trans (congrArg (0 + ·) hg), heq⟩

#print axioms Opt.compile

end KnuthNet
