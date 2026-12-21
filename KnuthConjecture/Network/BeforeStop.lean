import KnuthConjecture.Network.GateSetting

set_option autoImplicit false

/-! # The nonlinear partner is constant on each three-sign fibre -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Chain.observe_before (h : Chain X G o) (P : Nat → Prop)
    (hi : ∀ l ∈ X, ¬P l → x l = y l)
    (hg : g ∈ G) (ht : C ∈ G) (cg : C.reads g.dst) (ac : A.reads C.dst)
    (step : ∀ T ∈ G, T ≠ g → T ≠ A → ¬P T.dst →
      (∀ l, T.reads l → ¬P l → x l = y l) → x T.dst = y T.dst)
    (gw : g.reads w) (off : ¬P w) : x w = y w := by
  induction G generalizing X with
  | nil => contradiction
  | cons T G ih =>
    by_cases eq : T = g
    · subst T;exact hi _ (gw.mem h.1 h.2.1) off
    have ne : T ≠ C := fun e => h.sep ((show T.reads g.dst from e.symm ▸ cg).mem h.1 h.2.1)
      (mem_ids.mpr ⟨_,hg,rfl⟩)
    have na : T ≠ A := fun e => h.sep ((show T.reads C.dst from e.symm ▸ ac).mem h.1 h.2.1)
      (mem_ids.mpr ⟨_,ht,rfl⟩)
    refine ih h.2.2.2 ?_ ((List.mem_cons.mp hg).resolve_left (Ne.symm eq))
      ((List.mem_cons.mp ht).resolve_left ne.symm) (fun _ e => step _ (List.mem_cons_of_mem _ e))
    intro l hl hn
    rcases List.mem_cons.mp hl with rfl | hl
    · exact step T List.mem_cons_self eq na hn (fun i ri => hi _ (ri.mem h.1 h.2.1))
    exact hi _ hl hn

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

theorem quiet_partner (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (full : FullStop n g H) (route : Continuation g H f i)
    (ht : C ∈ H) (cg : C.reads g.dst) (ce : C.dst = e)
    (gw : g.reads w) (hu : w ∉ n.U)
    (hf : ThreeFiber σ t u (a i) (a j) x y) : n.v x w = n.v y w := by
  let P l := inside f g.dst i j l ∨ (l ∈ n.U ∧ l ∉ refs H n.o)
  refine h.fit.run.chain.observe_before (x := n.v x) (y := n.v y) P ?_ h.gate (h.subG ht) cg
    (show A.reads C.dst from ce.symm ▸ h.ae) ?_ gw ?_
  · intro l hl hn
    have out := (not_or.mp hn).1
    have hl' : l ∈ refs H n.o := Classical.byContradiction
      (fun he => hn (.inr ⟨hl,he⟩))
    exact h.quiet hf l (mem_ports.mpr ⟨hl',hl⟩) (not_or.mp (not_or.mp out).2).1
      (not_or.mp (not_or.mp out).2).2
  · intro T he ng na nd forward
    have hh := full.rest _ he ng
    have same (l) (hl : T.reads l) : n.v x l = n.v y l := by
      apply forward _ hl
      rintro (off | ⟨_,miss⟩)
      · exact nd (.inl (h.internal k route hh na hl off))
      exact miss (hl.refs hh _)
    obtain ⟨_,eq⟩ := Box.table (h.fit.run.sound _ he)
    exact eq.agree hf.left hf.right (by rw [same _ (.inl rfl),same _ (.inr rfl)])
  obtain ⟨T,he,rfl⟩ := mem_ids.mp ((List.mem_append.mp (h.fit.run.chain.cover _
    (gw.refs h.gate _))).resolve_left hu)
  have no := h.fit.run.chain.no_loop h.gate
  have hh := full.rest _ he (fun e => no (e ▸ gw))
  rintro ((tg | ti | tj) | ⟨tu,_⟩)
  · exact no (tg ▸ gw)
  · exact h.not_partner full hh ti gw
  · exact k.not_partner full hh tj gw
  exact hu tu

end Inlet
end KnuthNet
