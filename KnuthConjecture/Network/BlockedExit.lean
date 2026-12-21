import KnuthConjecture.Network.SingleExit

set_option autoImplicit false

/-! # Blocking an XOR transmission removes all dependence on the pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

namespace RelayPair
variable (h : RelayPair σ ρ n a q i j r p b g T w H L f o d k x z' A B)
include h

theorem quiet_other (hn : ¬T.reads e) :
    ¬T.reads i ∧ ¬T.reads j ∧ ¬T.reads e ∧ ¬T.reads g.dst ∧ ¬T.reads A.dst := by
  refine ⟨fun hit => Bool.false_ne_true ((h.linear_i h.other hit).symm.trans h.and₂),
    fun hit => Bool.false_ne_true ((h.toOpenSum.swap.linear_i h.other hit).symm.trans h.and₂),
    hn,h.indirect,?_⟩
  intro hit
  have ne : A.dst ≠ q := fun eq => h.fit.run.chain.sep (List.mem_append_right _ h.turn.aux)
    (mem_ids.mpr ⟨_,(h.old h.box₁).1,eq⟩)
  exact Bool.false_ne_true (h.quiet_label.symm.trans (h.toOddPair.swap.odd hit ne))

theorem shut (hj : n.d j = 1) (hs : SingleExit σ n i j q H L e) (hn : ¬T.reads e)
    (out : x ≠ k.o)
    (hv : σ.Dom v) (hv' : σ.Dom v') (hq : n.v v q = n.v v' q)
    (old : ∀ l ∈ n.X, l ≠ i → l ≠ j → n.v v l = n.v v' l)
    (agree : ∀ C ∈ H, C.reads A.dst → n.v v C.dst = n.v v' C.dst) :
    target σ v = target σ v' := by
  let P l := l = i ∨ l = j ∨ l = e ∨ l = g.dst ∨ l = A.dst
  have ni := h.separated hj
  have nj := (h.unused_j hj).2
  have key (C) (hc : C ∈ n.G) (np : ¬P C.dst) (l) (hl : C.reads l) (pl : P l) :
      n.v v C.dst = n.v v' C.dst := by
    rcases List.mem_cons.mp (h.perm.mem_iff.mp hc) with rfl | hm
    · exact (np (.inr (.inr (.inr (.inl rfl))))).elim
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨a,b,c,d,e⟩ := h.quiet_other hn
      rcases pl with rfl | rfl | rfl | rfl | rfl <;> contradiction
    rcases List.mem_append.mp hm with he | he
    · exact (np (.inr (.inr (.inl (hs.lost _ he))))).elim
    rcases pl with rfl | rfl | rfl | rfl | rfl
    · exact (ni (hl.refs he _)).elim
    · exact (nj (hl.refs he _)).elim
    · exact (hs.absent (hl.refs he _)).elim
    · have eq := (sole_of_count h.box₁ h.read₁ h.budget.1).only _ he hl
      exact (np (.inr (.inr (.inr (.inr (congrArg Box.dst eq)))))).elim
    exact agree _ he hl
  refine h.fit.run.result.agree hv hv' (h.fit.run.chain.observe P ?_ ?_ ?_)
  · intro l hl np
    simp only [P,not_or] at np
    exact hs.stable _ _ hv hv' hq old l hl np.1 np.2.1 np.2.2.1
  · intro C hc nc inp
    by_cases ea : P C.a
    · exact key _ hc nc _ (.inl rfl) ea
    by_cases eb : P C.b
    · exact key _ hc nc _ (.inr rfl) eb
    obtain ⟨_,hh⟩ := Box.table (h.fit.run.sound _ hc)
    exact hh.agree hv hv' (by rw [inp _ (.inl rfl) ea,inp _ (.inr rfl) eb])
  rintro (eq | eq | eq | eq | eq)
  · exact ni (eq ▸ answer_ref H n.o)
  · exact nj (eq ▸ answer_ref H n.o)
  · exact hs.absent (eq ▸ answer_ref H n.o)
  · exact h.not_answer eq.symm
  exact h.internal out eq.symm

end RelayPair


namespace Switched
variable (h : Switched σ ρ n a q i j r p b g T w H L f o d k x z' A B u y c J K)
include h

theorem blocked (hj : n.d j = 1) :
    ∃ β, ∀ v v', σ.Dom v → σ.Dom v' → n.v v q = n.v v' q →
    (∀ l ∈ n.X, l ≠ i → l ≠ j → n.v v l = n.v v' l) →
    n.v v c = β → n.v v' c = β → target σ v = target σ v' := by
  obtain ⟨e,hs⟩ := h.single_exit hj
  by_cases hg : g.reads e
  · obtain ⟨β,hβ⟩ := h.blocked_at h.sel.gate h.sel.first h.sel.control h.sel.xq h.sel.xj (fun _ => h.routed)
    exact ⟨_,fun v v' hv hv' hq old ev ev' =>
      h.shut hj hs (h.separate hg hs.ne) h.sel.no_out hv hv' hq old
        (fun _ hc hr => (hβ _ hc hr).eq ⟨hv,ev⟩ ⟨hv',ev'⟩)⟩
  obtain ⟨β,hβ⟩ := h.toRelayPair.swap.blocked_at h.sel.other h.sel.second h.sel.test
    h.sel.xj h.sel.xq (fun _ => h.second_route)
  exact ⟨_,fun v v' hv hv' hq old ev ev' =>
    h.toRelayPair.swap.shut hj hs hg h.sel.sole.out hv hv' hq old
      (fun _ hc hr => (hβ _ hc hr).eq ⟨hv,ev⟩ ⟨hv',ev'⟩)⟩

end Switched
end KnuthNet
