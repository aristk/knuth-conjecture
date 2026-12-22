import KnuthConjecture.Network.XorRelay

set_option autoImplicit false

/-! # Deleting the two XOR readers on the cancelling side -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

def Net.quiet (n : Net) (q : Nat) (r : Row) (H : Program) (f : Wiring) (o : Nat) : Net :=
  {n with Y := n.Y.erase q, R := n.R.erase r, G := rewrite f H, o := o}

structure QuietCore (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (b : Bool) (g T : Box) (w : Bits) (H L : Program) (f : Wiring) (o : Nat) : Prop
    extends TwoCore σ n a q i j r p b g T w H L where
  faithful : Faithful (Opp σ (a i) (a j) b) n.v f ((g.dst :: T.dst :: n.U) ++ ids H)
  action : Action f H
  head : f g.dst = none
  tail : f T.dst = none
  identity : ∀ l ∈ n.U, f l = some l
  survive : ∀ l ∈ ids H, f l ≠ none
  output : f n.o = some o
  quiet : Runs (Opp σ (a i) (a j) b) (target σ) (n.quiet q r H f o)
  length : (rewrite f H).length + 2 ≤ H.length

theorem TwoCore.transmit (h : TwoCore σ n a q i j r p b g T w H L) :
    ∃ f o, QuietCore σ n a q i j r p b g T w H L f o := by
  let D := Opp σ (a i) (a j) b
  let M := [g.dst,T.dst]
  let U := g.dst :: T.dst :: n.U
  let k : Wiring := fun l => if l ∈ M then none else some l
  have sub (x) (hx : D x) := hx.1
  have ss : Sound D n.v H := fun _ e => Op.restrict (h.run.sound _ e) sub
  have pure (A) (ha : A ∈ H) (he : A.a ∈ M ∨ A.b ∈ M) : A.conj = false := by
    have old := (h.old ha).1
    simp [M] at he
    rcases he with (e | e) | (e | e)
    · exact h.passes old (.inl e.symm)
    · exact h.swap.passes old (.inl e.symm)
    · exact h.passes old (.inr e.symm)
    exact h.swap.passes old (.inr e.symm)
  have faith : Faithful D n.v k U := by
    intro l _
    unfold k
    split
    · rename_i e
      simp [M] at e
      rcases e with rfl | rfl
      · exact h.fixed.same (Fixed.const D false)
      exact h.swap.fixed.same (Fixed.const D false)
    exact Same.refl _ _
  have subU : M ⊆ U := by simp [U,M]
  obtain ⟨f,eq,faith',ha,hn⟩ := h.core.pure_xor ss h.apart pure faith
    (by intro i _;by_cases e : i ∈ M <;> simp [k,e,show [g.dst,T.dst] = M from rfl]) subU
  have fix (l) (hl : l ∈ M) : f l = none := (eq l (subU hl)).trans (ite_eq_left hl)
  have old (l) (hl : l ∈ n.U) : f l = some l := (eq _ (by simp [hl])).trans
    (ite_eq_right (by simp [M,h.internal_id _ hl,h.swap.internal_id _ hl]))
  have hf := faith' n.o h.core.answer
  obtain ⟨o,ho⟩ : ∃ o, f n.o = some o := by
    cases e : f n.o with
    | none =>
      rw [e] at hf
      exact (h.varies ((h.opt.run.result.restrict sub).fixed (hf.fixed (Fixed.const D false)))).elim
    | some o => exact ⟨_,rfl⟩
  have len := h.core.mark_mass h.live ha ho subU (by simp [M,h.distinct]) fix
  simp [M,h.budget.1,h.swap.budget.1] at len
  refine ⟨_,_,h,faith',ha,fix _ (by simp [M]),fix _ (by simp [M]),old,hn,ho,?_,by omega⟩
  let t := n.quiet q r H f o
  have lt : Lin t.X t.Y t.R t.P := by
    have lin := h.turn.run h.fit.run
    have perm : (n.turn q r).U = q :: t.U := rfl
    have nd := List.nodup_cons.mp (show (q :: t.U).Nodup from lin.lin.names)
    exact ⟨nd.2,fun _ e => (List.mem_cons.mp (lin.lin.rows _ e)).resolve_left
      (fun he => h.count.1 (he ▸ e)),fun _ e => (mem_ports.mp e).2,lin.lin.square⟩
  have arr : Arrives f (n.coreNet q r g T H).U t.U := by
    intro l hl j he
    obtain ⟨hl,ne⟩ := (h.inputs _).mp hl
    rcases List.mem_cons.mp hl with rfl | hl
    · rw [fix _ (by simp [M])] at he;contradiction
    rcases List.mem_cons.mp hl with rfl | hl
    · rw [fix _ (by simp [M])] at he;contradiction
    rw [old _ hl] at he
    exact (Option.some.inj he) ▸ (List.mem_cons.mp (h.turn.names.mem_iff.mp hl)).resolve_left ne
  have run := h.run.restrict sub
  rw [ho] at hf
  refine ⟨lt,run.holds,run.wide,h.run.chain.rewrite_ok ha arr ?_ ho,
    h.core.rewrite_sound ss faith',run.result.trans hf⟩
  intro l hl
  exact h.core.sep (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (h.turn.names.mem_iff.mpr (List.mem_cons_of_mem _ hl))))

end KnuthNet
