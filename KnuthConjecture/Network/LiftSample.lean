import KnuthConjecture.Network.LiftWidth

set_option autoImplicit false

/-! # Fixing the two primaries while preserving the pruned program -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

def clearPair (x y : Bits) (i j : Nat) (z : Bits) : Bits :=
  xorDir (xorDir z (toggleBit x (z i))) (toggleBit y (z j))

theorem Steady.toggle (h : Steady σ n x i) (hz : σ.Dom z) (b : Bool) :
    n.v z i = n.v (xorDir z (toggleBit x b)) i := by
  cases b
  · rw [show xorDir z (toggleBit x false) = z by funext l; simp [xorDir,toggleBit]]
  rw [show toggleBit x true = x by funext l; simp [toggleBit]]
  exact h _ hz

def Net.fed (n : Net) (g : Box) (H : Program) (v : Values) : Net :=
  {n with X := g.dst::n.X, G := H, v := v}

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

local notation "E" => clearPair x y (a i) (a j)

theorem sample (hz : σ.Dom z) : σ.Dom (E z) :=
  dom_translate (dom_translate hz (toggle_shift h.first.shift _)) (toggle_shift h.second.shift _)

theorem reset (_hz : σ.Dom z) : (E z) (a i) = false ∧ (E z) (a j) = false := by
  simp [clearPair,toggleBit,xorDir,h.first.first,h.second.first,h.rest h.swap.input h.ne.symm,
    h.swap.rest h.input h.ne]

theorem same (hz : σ.Dom z) (hq : q ∈ n.X) (qi : q ≠ i) (qj : q ≠ j) :
    n.v (E z) q = n.v z q :=
  (h.reads _ hq).2.agree (h.sample hz) hz
    (by simp [coord,clearPair,toggleBit,xorDir,h.rest hq qi,h.swap.rest hq qj])

theorem at_port (hz : σ.Dom z) (hq : q ∈ n.U) (hr : q ∈ refs H n.o) :
    n.v (E z) q = n.v z q :=
  ((h.unchanged hq hr).toggle hz _ |>.trans
    ((h.swap.unchanged hq hr).toggle (dom_translate hz (toggle_shift h.first.shift _)) _)).symm

theorem feed :
    ∃ v, Runs ρ.Dom (target ρ) (n.fed g H v) ∧
      (∀ l ∈ [g.dst,i,j], Fixed ρ.Dom (wire v l)) ∧
      ∀ l ∈ n.X, l ≠ i → l ≠ j → ∀ z, ρ.Dom z → v z l = n.v z l := by
  let v : Values := fun z l => if l ∈ n.U then n.v (E z) l else n.v z l
  have old {l} (hl : l ∈ n.U) (z) : v z l = n.v (E z) l := ite_eq_left hl
  have ref {l} (hl : l ∈ refs H n.o) : Same ρ.Dom (wire v l) (n.port l) := by
    refine Same.of_eq (fun z hz => ?_)
    by_cases hn : l ∈ n.U
    · exact (old hn z).trans (h.at_port (h.equal.sub _ hz) hn hl)
    exact ite_eq_right hn
  have fix {l} (hl : l ∈ n.X) (he : ∀ z, σ.Dom z → (E z) (a l) = false) :
      Fixed ρ.Dom (wire v l) := by
    obtain ⟨b,hb⟩ := (h.reads _ hl).2.phase
    refine ⟨b,fun z hz => ?_⟩
    change v z l = _
    rw [old (List.mem_append_left _ hl)]
    exact (hb _ (h.sample (h.equal.sub _ hz))).trans (by simp [coord,he _ (h.equal.sub _ hz)])
  refine ⟨v,⟨⟨List.nodup_cons.mpr ⟨h.fresh,h.fit.run.lin.names⟩,
    fun _ e => List.mem_cons_of_mem _ (h.fit.run.lin.rows _ e),fun _ e => (mem_ports.mp e).2,
    h.fit.run.lin.square⟩,?_,h.fit.run.wide,h.core,?_,?_⟩,?_,?_⟩
  · have hs := h.fit.run.sample E (D := ρ.Dom) (s := target σ ∘ E)
      (fun z hz => h.sample (h.equal.sub _ hz)) (fun _ _ => rfl)
    exact hs.holds.congr (fun _ hl => Same.of_eq (fun z _ => old (h.fit.run.lin.rows _ hl) z))
  · intro A ha
    exact Op.congr ((h.fit.run.restrict h.equal.sub).sound _ (h.subH ha))
      (ref (Box.reads.refs (Or.inl rfl : A.reads A.a) ha _))
      (ref (Box.reads.refs (Or.inr rfl : A.reads A.b) ha _)) (ref (h.live _ ha))
  · exact ((Same.of_eq h.equal.answer).trans
      (h.fit.run.result.restrict h.equal.sub)).trans (ref (answer_ref _ _)).symm
  · intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact (ref h.seen).fixed h.fixed_gate
    · exact fix h.input (fun _ hz => (h.reset hz).1)
    exact fix h.swap.input (fun _ hz => (h.reset hz).2)
  intro l hl ei ej z hz
  exact (old (List.mem_append_left _ hl) z).trans (h.same (h.equal.sub _ hz) hl ei ej)

end LiftCore
end KnuthNet
