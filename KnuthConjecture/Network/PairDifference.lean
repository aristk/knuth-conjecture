import KnuthConjecture.Network.PairCollapse

set_option autoImplicit false

/-! # A simultaneous change of the two supplied bits is detectable -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {δ : Bits}

theorem Chain.before_zero (h : Chain U G o) (hb : Before G g T) (hi : ∀ l ∈ U, δ l = false)
    (hs : ∀ a ∈ G, a ≠ g → a ≠ T → a.valid δ) (hc : g.reads c) : δ c = false := by
  obtain ⟨L,R,rfl,ht⟩ := hb
  induction L generalizing U with
  | nil => exact hi _ (hc.mem h.1 h.2.1)
  | cons a L ih =>
    have ne (u) (hu : u ∈ L ++ g::R) : a ≠ u := fun e => h.2.2.2.sep List.mem_cons_self
      (mem_ids.mpr ⟨_,hu,congrArg Box.dst e.symm⟩)
    have ha := hs _ List.mem_cons_self (ne _ (by simp)) (ne _ (by simp [ht]))
    refine ih ?_ h.2.2.2 (fun _ e => hs _ (List.mem_cons_of_mem _ e))
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · simp [ha.1,hi _ h.1,hi _ h.2.1]
    exact hi _ hl

namespace TwoOpen

variable (h : TwoOpen σ n a q i j r p b g T w)
include h

theorem ordered_difference (hb : Before n.G g T) (hi : ∀ l ∈ n.U, δ l = false)
    (ho : δ n.o = false) (hg : δ g.dst = true) (ht : δ T.dst = true)
    (hs : ∀ a ∈ n.G, a ≠ g → a ≠ T → a.valid δ) : False := by
  have nc := nonconstant h.inst (by have := h.big;omega)
  obtain ⟨c,hc,ne⟩ := Box.reads.other h.arg (h.opt.different nc _ h.gate)
  obtain ⟨k,hk,nk⟩ := Box.reads.other h.next (h.opt.different nc _ h.other)
  have dc := h.fit.run.chain.before_zero hb hi hs hc
  obtain ⟨d,hd⟩ := h.fixed
  obtain ⟨e,he⟩ := h.swap.fixed
  obtain ⟨r₁,hr₁⟩ := (h.transmits h.gate h.conj h.arg hc ne).phase
  obtain ⟨r₂,hr₂⟩ := (h.transmits h.other h.and₂ h.next hk nk).phase
  obtain ⟨p,hp⟩ := h.output.phase
  let v := adjust n.v δ id (fun x => xor (n.v x g.dst) d)
  have inputs (l) (hl : l ∈ n.U) : wire v l = n.port l := by
    funext x;simp [wire,v,adjust,hi _ hl,Net.port]
  have out : Same σ.Dom (target σ) (wire v n.o) := by
    rw [show wire v n.o = n.port n.o from by funext x;simp [wire,v,adjust,ho,Net.port]]
    exact h.fit.run.result
  have fix : Fixed σ.Dom (wire v g.dst) := ⟨d,by intro x _;simp [wire,v,adjust,hg]⟩
  have ok (s) (e : s ∈ n.G) (ng : s ≠ g) (nt : s ≠ T) : s.ok σ.Dom v :=
    (hs _ e ng nt).adjusted (h.fit.run.sound _ e) (fun _ hx => hx)
  have qu : q ∈ n.U := List.mem_append_right _ h.turn.aux
  have combine (l : Sig) (u : Nat) (hj : g.reads u ∨ T.reads u)
      (b' : Bool) (hc' : Op σ.Dom b' (wire v u) (wire v k) l)
      (a' : Bool) (heq : ∀ x, σ.Dom x → xor11 (a i) (a j) x = b →
          wire v T.dst x = xor a' (l x)) : False := by
    refine h.opt.collapse_pair nc h.gate h.other h.toTwoReaders.ne hb h.indirect qu hj hk inputs
      out fix ok hc' ⟨xor (!b) p,xor e a',Same.of_phase (b := e) ?_⟩
    intro x hx
    rw [inputs _ qu,hp _ hx]
    by_cases hq : xor11 (a i) (a j) x = b
    · rw [heq _ hx hq,hq]
      simp [Bool.xor_comm,Bool.xor_left_comm]
    have hq' := Bool.eq_not_of_ne hq
    have hu : n.v x T.dst = e := he _ ⟨hx,hq'⟩
    have hv : n.v x g.dst = d := hd _ ⟨hx,hq'⟩
    rw [hq']
    simp [wire,v,adjust,hu,hv,Bool.xor_comm]
  cases ek : δ k with
  | true =>
    refine combine (wire v k) k (.inr hk) true ⟨false,false,Same.of_eq (by intro x _;simp)⟩ r₂ ?_
    intro x hx heq
    have eu : n.v x T.dst = xor r₂ (n.v x k) := hr₂ _ ⟨hx,heq⟩
    simp [wire,v,adjust,ht,ek,eu]
  | false =>
    refine combine (fun x => xor (v x c) (v x k)) c (.inl hc) false (Same.refl _ _)
      (xor r₁ (xor r₂ d)) ?_
    intro x hx heq
    have eu : n.v x T.dst = xor r₂ (n.v x k) := hr₂ _ ⟨hx,heq⟩
    have ev : n.v x g.dst = xor r₁ (n.v x c) := hr₁ _ ⟨hx,heq⟩
    simp [wire,v,adjust,ht,ek,dc,eu,ev,Bool.xor_comm,Bool.xor_left_comm]

theorem no_difference (hi : ∀ l ∈ n.U, δ l = false)
    (ho : δ n.o = false) (hg : δ g.dst = true) (ht : δ T.dst = true)
    (hs : ∀ a ∈ n.G, a ≠ g → a ≠ T → a.valid δ) : False := by
  rcases before_or h.gate h.other h.toTwoReaders.ne with e | e
  · exact h.ordered_difference e hi ho hg ht hs
  exact h.swap.ordered_difference e hi ho ht hg (fun _ e ng nt => hs _ e nt ng)

end TwoOpen

#print axioms TwoOpen.no_difference
end KnuthNet
