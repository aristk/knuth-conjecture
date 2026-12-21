import KnuthConjecture.Network.MatchedGroup

set_option autoImplicit false

/-! # Tracing a projected primary back through ordinary gates -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

theorem Chain.induct_wires (h : Chain X G o) {P : Nat → Prop} (hu : ∀ i ∈ X, P i)
    (step : ∀ g ∈ G, P g.a → P g.b → P g.dst) : ∀ i ∈ X ++ ids G, P i := by
  induction G generalizing X with
  | nil => simpa [ids] using hu
  | cons g G ih =>
    intro i he
    refine ih h.2.2.2 ?_ (fun _ hg => step _ (List.mem_cons_of_mem _ hg)) i ?_
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact step g List.mem_cons_self (hu _ h.1) (hu _ h.2.1)
      exact hu j hj
    simpa [ids,or_assoc,or_left_comm,or_comm] using he

def Steady (σ : State145) (n : Net) (z : Bits) (i : Nat) : Prop :=
  ∀ x, σ.Dom x → n.v x i = n.v (xorDir x z) i

/-- At each single block the direction preserves both operands. An
unrouted input may also be a port dropped at that block. -/
structure ClearAt (σ τ : State145) (n : Net) (f : Wiring) (z : Bits) : Prop where
  shift : Shift τ z
  initial : ∀ i ∈ n.P, f i = none → Steady σ n z i
  block : ∀ g ∈ n.G, blocked f g = true → ∀ i, g.reads i → Steady σ n z i

/-- The data needed from a linear restriction. In particular the
ordinary gates only undergo propagation of the marked constants. -/
structure Shadow (σ τ : State145) (n : Net) (a : Nat → Nat) (m : Net)
    (d : Nat → Nat) (f : Wiring) : Prop extends MainCase σ n a where
  sub : ∀ x, τ.Dom x → σ.Dom x
  clean : Inst37 τ
  high : 10 < phi11 τ
  optimal : Opt τ.Dom (target τ) (Input τ) m
  reads' : Reads τ m d
  value : m.v = n.v
  inputs : m.X ⊆ n.X
  label : ∀ i ∈ m.X, Same τ.Dom (coord (a i)) (coord (d i))
  prog : m.G = rewrite f n.G
  out : f n.o = some m.o
  action : Action f n.G
  arrives : Arrives f n.P m.U
  routed : ∀ i ∈ n.P ++ ids n.G, ∀ j, f i = some j → Same τ.Dom (n.port i) (n.port j)
  single : ∀ g ∈ n.G, f g.dst = none → (refs n.G n.o).count g.dst ≤ 1

theorem Affine.steady {s : Sig} (h : Affine σ.Dom s) (hz : Shift σ z) (hx : σ.Dom x)
    (e : s x = s (xorDir x z)) : ∀ y, σ.Dom y → s y = s (xorDir y z) := by
  intro y hy
  have eq := (h.translate hz (D := σ.Dom) (fun _ k => k)).diff hx hy
  change Bool.xor (s (xorDir x z)) (s (xorDir y z)) = _ at eq
  rw [← e] at eq
  revert eq
  cases s x <;> simp <;> exact Eq.symm

namespace Shadow
variable (h : Shadow σ τ n a m d f)
include h

theorem transfer (hz : Shift τ z) (hi : i ∈ n.P) (e : n.v τ.x0 i = n.v (xorDir τ.x0 z) i) :
    Steady σ n z i :=
  (h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ (mem_ports.mp hi).2).steady
    (hz.lift h.sub) (h.sub _ (base τ)) e

theorem stable (hz : ClearAt σ τ n f z) (he : e ∈ n.P ++ ids n.G)
    (hf : f e = none ∨ ∃ i ∈ m.X, f e = some i ∧ z (d i) = false) :
    Steady σ n z e := by
  suffices ∀ c ∈ n.P ++ ids n.G,
      (f c = none ∨ ∃ i ∈ m.X, f c = some i ∧ z (d i) = false) → Steady σ n z c
    from this e he hf
  refine h.fit.run.chain.on_ports.induct_wires (P := fun c =>
    (f c = none ∨ ∃ i ∈ m.X, f c = some i ∧ z (d i) = false) → Steady σ n z c) ?_ ?_
  · intro c hc hh
    rcases hh with hh | ⟨i,hi,ef,zi⟩
    · exact hz.initial _ hc hh
    have hu := h.routed _ (List.mem_append_left _ hc) _ ef
    have ha := (h.reads' i hi).2
    rw [Net.port,h.value] at ha
    apply h.transfer hz.shift hc
    exact (hu.trans ha).agree (base τ) (dom_translate (base τ) hz.shift)
      (by simp [coord,xorDir,zi])
  intro g hg ha hb hw
  have eq : Steady σ n z g.a → Steady σ n z g.b → Steady σ n z g.dst := by
    intro ea eb x hx
    obtain ⟨F,hF⟩ := Box.table (h.fit.run.sound _ hg)
    exact hF.agree hx (dom_translate hx (hz.shift.lift h.sub)) (by rw [ea _ hx,eb _ hx])
  by_cases blocked' : blocked f g = true
  · exact eq (hz.block _ hg blocked' _ (.inl rfl)) (hz.block _ hg blocked' _ (.inr rfl))
  have hs := h.action g hg
  cases ga : f g.a <;> cases gb : f g.b
  · exact eq (ha (.inl ga)) (hb (.inl gb))
  · simp only [Box.step,ga,gb] at hs
    rcases hs with hs | hs
    · exact eq (ha (.inl ga)) (hb (by rw [gb,← hs];exact hw))
    simp [blocked,ga,gb,hs] at blocked'
  · simp only [Box.step,ga,gb] at hs
    rcases hs with hs | hs
    · exact eq (ha (by rw [ga,← hs];exact hw)) (hb (.inl gb))
    simp [blocked,ga,gb,hs] at blocked'
  simp only [Box.step,ga,gb] at hs
  rcases hw with e | ⟨i,hi,ei,_⟩
  · rw [e] at hs; contradiction
  have hgi := Option.some.inj (hs.symm.trans ei)
  exact (h.fit.run.chain.sep (List.mem_append_left _ (h.inputs hi))
    (mem_ids.mpr ⟨_,hg,hgi⟩)).elim

end Shadow
end KnuthNet
