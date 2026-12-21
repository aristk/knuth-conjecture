import KnuthConjecture.Network.GateOrder

set_option autoImplicit false

/-! # Two independent open conjunctions -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

structure TwoOpen (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (b : Bool) (g T : Box) (w : Bits) : Prop
    extends OpenSum σ n a q i j r p b, OddPair n q g T w

namespace TwoOpen

variable (h : TwoOpen σ n a q i j r p b g T w)
include h

theorem swap : TwoOpen σ n a q i j r p b T g w := ⟨h.toOpenSum,h.toOddPair.swap⟩

theorem flip_pair : TwoOpen σ n a q j i r p b g T w := ⟨h.toOpenSum.swap,h.toOddPair⟩

theorem fixed : Fixed (Opp σ (a i) (a j) b) (n.port g.dst) := h.blocks g h.gate h.conj h.arg

theorem retarget (hb : Before n.G g T) (hr : B.dst = T.dst) (ha : B.a ∈ n.U ∨ B.a = g.dst)
    (hc : B.b ∈ n.U ∨ B.b = g.dst) (ok : B.ok σ.Dom n.v) :
    B.a ≠ B.b ∧ ¬B.valid w := by
  obtain ⟨G,J,hp,he,hc⟩ := h.fit.run.chain.retarget_before hb hr
    (ha.imp_right Or.inl) (hc.imp_right Or.inl)
  let m := {n with G := G}
  have run : Runs σ.Dom (target σ) m :=
    ⟨h.fit.run.lin.program_ports _ _,h.fit.run.holds,h.fit.run.wide,hc,
      h.fit.run.sound.replace_gate hp he ok,h.fit.run.result⟩
  have opt : Opt σ.Dom (target σ) (Input σ) m := by
    refine ⟨run,⟨h.opt.src.input⟩,fun l hl src => ?_⟩
    have eq : m.price = n.price := by simp [m,Net.price,Net.gates,hp.length_eq,he.length_eq]
    rw [eq];exact h.opt.low _ hl src
  have nc := nonconstant h.inst (by have := h.big;omega)
  refine ⟨opt.different nc _ (he.mem_iff.mpr List.mem_cons_self),?_⟩
  intro valid
  have hg : g ∈ m.G := he.mem_iff.mpr (List.mem_cons_of_mem _
    ((List.mem_cons.mp (hp.mem_iff.mp h.gate)).resolve_left h.toTwoReaders.ne))
  have pl : PartialLabels m w (· = g) := by
    refine ⟨h.partial'.input,h.partial'.answer,h.partial'.rows,?_⟩
    intro l hl ne
    rcases List.mem_cons.mp (he.mem_iff.mp hl) with rfl | hl
    · exact valid
    refine h.partial'.valid _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hl)) (not_or.mpr ⟨ne,?_⟩)
    exact fun e => (List.nodup_cons.mp ((hp.map Box.dst).nodup_iff.mp h.fit.run.chain.nd)).1
      (List.mem_map.mpr ⟨_,hl,congrArg Box.dst e⟩)
  obtain ⟨t,ht,ne⟩ := Box.reads.other h.arg (h.opt.different nc _ h.gate)
  exact opt.one_defect h.inst h.reads nc h.balanced pl hg h.conj h.arg ht h.even
    (h.odd ht ne) h.first

theorem different_on (hb : Before n.G g T) :
    ¬Same (fun v => σ.Dom v ∧ xor11 (a i) (a j) v = b) (n.port T.dst) (n.port g.dst) := by
  intro he
  obtain ⟨u,hu⟩ := he.phase
  obtain ⟨v,hv⟩ := (h.swap.fixed.same h.fixed).phase
  by_cases eq : v = u
  · have hh : Same σ.Dom (n.port T.dst) (n.port g.dst) := by
      apply Same.of_phase (b := u)
      intro x hx
      by_cases e : xor11 (a i) (a j) x = b
      · exact hu _ ⟨hx,e⟩
      exact eq ▸ hv _ ⟨hx,Bool.eq_not_of_ne e⟩
    exact (h.retarget (B := ⟨T.dst,g.dst,g.dst,true⟩) hb rfl (.inr rfl) (.inr rfl)
      ⟨false,false,hh.trans (Same.of_eq (by intro x _;simp [Net.port]))⟩).1 rfl
  have hh : Same σ.Dom (n.port T.dst) (fun x => xor (n.v x q) (n.v x g.dst)) := by
    apply Same.trans _ (h.output.xor (Same.refl _ (n.port g.dst))).symm
    apply Same.of_phase (b := xor u b)
    intro x hx
    by_cases e : xor11 (a i) (a j) x = b
    · simp [e,hu _ ⟨hx,e⟩,Bool.xor_left_comm,Bool.xor_comm]
    simp [Bool.eq_not_of_ne e,hv _ ⟨hx,Bool.eq_not_of_ne e⟩,Bool.eq_not_of_ne eq,
      Bool.xor_left_comm,Bool.xor_comm]
  exact (h.retarget (B := ⟨T.dst,q,g.dst,false⟩) hb rfl (.inl (List.mem_append_right _ h.turn.aux))
    (.inr rfl) hh).2 ⟨by simp [h.even,h.first,h.second],by simp⟩

theorem separate (hc : g.reads c) (ne : c ≠ q) : ¬T.reads c := by
  intro ht
  have eq := (h.transmits h.other h.and₂ h.next ht ne).trans
    (h.transmits h.gate h.conj h.arg hc ne).symm
  rcases before_or h.gate h.other h.toTwoReaders.ne with e | e
  · exact h.different_on e eq
  exact h.swap.different_on e eq.symm

theorem indirect : ¬T.reads g.dst := by
  intro e
  rcases before_or h.gate h.other h.toTwoReaders.ne with he | he
  · have ne : g.dst ≠ q := by intro eq;have := h.first;rw [eq,h.even] at this;contradiction
    exact h.different_on he (h.transmits h.other h.and₂ h.next e ne)
  exact h.fit.run.chain.forwards he e

theorem passes (hl : A ∈ n.G) (ha : A.reads g.dst) : A.conj = false := by
  have na : A ≠ g := by
    intro e
    subst A
    exact h.fit.run.chain.no_self h.gate ha
  have val := h.partial'.valid A hl (not_or.mpr ⟨na,fun e => h.indirect (e ▸ ha)⟩)
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨ea,eb⟩ := val.2 hc
  have eh : w g.dst = false := ha.elim (fun e => e.symm ▸ ea) (fun e => e.symm ▸ eb)
  exact Bool.false_ne_true (eh.symm.trans h.first)

end TwoOpen
end KnuthNet
