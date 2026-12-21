import KnuthConjecture.Network.LiftPlane

set_option autoImplicit false

/-! # Pruning the circuit behind a lifted gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

structure LiftCore (σ τ : State145) (n : Net) (a : Nat → Nat) (m : Net) (d : Nat → Nat)
    (f : Wiring) (u i j : Nat) (x y : Bits) (g : Box) (e c : Nat)
    (ρ : State145) (W : List Nat) (H L : Program) : Prop
    extends LiftPair σ τ n a m d f u i j x y g e c where
  group : σ.Re.Perm (u::a i::a j::W)
  equal : EqualTriple σ ρ W u (a i) (a j)
  perm : n.G.Perm (g::(L++H))
  core : Chain (g.dst::n.U) H n.o
  live : Live H n.o

theorem LiftPair.prune (h : LiftPair σ τ n a m d f u i j x y g e c) :
    ∃ ρ W H L, LiftCore σ τ n a m d f u i j x y g e c ρ W H L := by
  obtain ⟨W,ρ,hw,hs⟩ := h.plane
  obtain ⟨H,L,hp,hc,hl⟩ := (h.fit.run.chain.cut_gate h.gate).live_part
  exact ⟨_,_,_,_,h,hw,hs,(List.perm_cons_erase h.gate).trans (hp.cons _),hc,hl⟩

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

theorem swap : LiftCore σ τ n a m d f u j i y x g c e ρ W H L :=
  ⟨h.toLiftPair.swap,h.group.trans ((List.Perm.swap _ _ _).cons _),h.equal.flip,h.perm,h.core,h.live⟩

theorem old (hl : A ∈ L ++ H) : A ∈ n.G ∧ A ≠ g :=
  ⟨h.perm.mem_iff.mpr (List.mem_cons_of_mem _ hl),h.fit.run.chain.rest h.perm hl⟩

theorem subH : H ⊆ n.G := fun _ he => (h.old (List.mem_append_right _ he)).1

theorem nonzero : ¬Fixed σ.Dom (target σ) := nonconstant h.inst (by have := h.big;omega)

theorem large_after : 16 ≤ phi11 ρ := by have := h.equal.price;have := h.big;omega

theorem direct : ¬g.reads i := by
  intro hi
  apply h.active h.group h.equal
  rcases h.ge.pair h.gc h.sep hi with e | e
  · rw [e]
    exact h.toLiftPair.swap.fixed h.equal.flip
  rw [e]
  exact h.fixed h.equal

theorem fixed_gate : Fixed ρ.Dom (n.port g.dst) := by
  obtain ⟨s,t,b,eq⟩ := Box.and_phases (h.fit.run.sound _ h.gate) h.conj h.ge h.gc h.sep
  obtain ⟨v,hv⟩ := h.toLiftPair.swap.fixed h.equal.flip
  obtain ⟨w,hw⟩ := h.fixed h.equal
  refine ⟨xor b (xor s v && xor t w),fun z hz => ?_⟩
  exact (eq _ (h.equal.sub _ hz)).trans (by rw [← hv _ hz,← hw _ hz];rfl)

theorem absent (hl : q ∈ refs H n.o) : f q ≠ some i :=
  h.one.absent h.subH (fun e => (h.old (List.mem_append_right _ e)).2 rfl) h.core h.live _ hl

theorem unchanged (hq : q ∈ n.U) (hr : q ∈ refs H n.o) : Steady σ n x q := by
  apply Classical.byContradiction
  intro hn
  have he : q ∈ refs n.G n.o := (refs_perm h.perm _).mem_iff.mpr (by
    simp [refs,arguments_refs,hr])
  exact h.absent hr (h.one.start _ (mem_ports.mpr ⟨he,hq⟩) hn)

theorem changed (hz : σ.Dom z) : n.v z i ≠ n.v (xorDir z x) i := by
  intro eq
  have hh := (h.reads _ h.input).2.symm.agree hz (dom_translate hz h.first.shift) eq
  simp [coord,xorDir,h.first.first] at hh

theorem gone : i ∉ refs H n.o := fun he => h.changed (base σ)
  (h.unchanged (List.mem_append_left _ h.input) he _ (base σ))

theorem seen : g.dst ∈ refs H n.o := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨hv,hi,hj⟩ := (h.equal.dom _).mp (base ρ)
  obtain ⟨w,hw,_,_,ne⟩ := h.see₁ _ hv hi hj
  have hv' := dom_translate hv (hw.shift.lift h.sub)
  have he := dom_translate hv' h.first.shift
  apply ne
  apply h.fit.run.result.agree hv' he
  apply h.core.on_ports.agree (fun _ hl => h.fit.run.sound _ (h.subH hl)) hv' he
  intro l hl
  obtain ⟨hr,hu⟩ := mem_ports.mp hl
  exact h.unchanged ((List.mem_cons.mp hu).resolve_left (fun e => hn (e ▸ hr))) hr _ hv'

theorem stays (hz : σ.Dom z) (hq : q ∈ n.X) (ne : q ≠ i) :
    n.v z q = n.v (xorDir z x) q :=
  (h.reads _ hq).2.agree hz (dom_translate hz h.first.shift)
    (by simp [coord,xorDir,h.rest hq ne])

theorem sent (hr : i ∈ refs n.G n.o) : f i = some i :=
  h.one.start _ (mem_ports.mpr ⟨hr,List.mem_append_left _ h.input⟩)
    (fun e => h.changed (base σ) (e _ (base σ)))

theorem send (ha : A ∈ L) (hi : A.reads i) : f A.dst = some i := by
  obtain ⟨hm,ne⟩ := h.old (List.mem_append_left _ ha)
  have ei := h.sent (hi.refs hm _)
  exact h.one.through _ hm ne (by rcases hi with rfl | rfl <;> simp [Box.receives,ei])

end LiftCore
end KnuthNet
