import KnuthConjecture.Network.Correction

set_option autoImplicit false

/-! # No ordinary gate can transmit a primary through the comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem Chain.no_transmission (h : Chain U G o) (ha : Action f G) (hx : x ∈ U)
    (step : ∀ C ∈ G, ∀ e, C.reads e → f e = some x → e ∈ V →
      ∀ j, C.reads j → f j = none → False)
    (old : ∀ e ∈ U, f e = some x → e ∈ V) :
    ∀ e ∈ U ++ ids G, f e = some x → e ∈ V := by
  induction G generalizing U with
  | nil => simpa [ids] using old
  | cons C G ih =>
    have head : f C.dst ≠ some x := by
      intro eq
      have hh := ha C List.mem_cons_self
      have ne : C.dst ≠ x := fun e => h.2.2.1 (e ▸ hx)
      cases ea : f C.a <;> cases eb : f C.b <;>
        simp only [Box.step,ea,eb,eq,Option.some.injEq,reduceCtorEq,or_false] at hh
      · have eb' := eb.trans (congrArg some hh.symm)
        exact step _ List.mem_cons_self _ (.inr rfl) eb' (old _ h.2.1 eb') _ (.inl rfl) ea
      · have ea' := ea.trans (congrArg some hh.symm)
        exact step _ List.mem_cons_self _ (.inl rfl) ea' (old _ h.1 ea') _ (.inr rfl) eb
      exact ne hh.symm
    have low (e) (he : e ∈ C.dst :: U) (ef : f e = some x) : e ∈ V := by
      rcases List.mem_cons.mp he with rfl | he
      · exact (head ef).elim
      exact old e he ef
    exact fun e he => ih h.2.2.2 (fun _ hm => ha _ (List.mem_cons_of_mem _ hm))
      (List.mem_cons_of_mem _ hx) (fun _ hm => step _ (List.mem_cons_of_mem _ hm)) low e
      ((List.perm_middle (a := C.dst) (l₁ := U) (l₂ := ids G)).mem_iff.mp he)

def merged (f : Wiring) (i j : Nat) : Wiring := fun l => (f l).map (replaceName i j)

theorem merged.name : merged f i j e = some x ↔ ∃ l, f e = some l ∧ replaceName i j l = x := by
  cases h : f e <;> simp [merged,h]

theorem merged.image (h : A.image f = some C) :
    A.image (merged f i j) = some (replaceBox i j C) := by
  obtain ⟨ea,eb,ed,ec⟩ := Box.of_image h
  simp [Box.image,merged,ea,eb,ed,ec,replaceBox]


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem no_repeat : NoPair n.R :=
  h.opt.no_pair (nonconstant h.inst (by have := h.big;omega)) h.basic.normal

theorem initial (pack : Packed n) (he : e ∈ n.U ++ ids n.G) (hx : x ∈ n.X)
    (ef : f e = some x) : e ∈ n.U := by
  have act : Action f n.G := h.trace.action
  apply h.fit.run.chain.no_transmission act (List.mem_append_left _ hx) _ (fun _ e _ => e) e he ef
  intro C hc l cl el ul y cy ey
  have eq := h.unique_mark (h.fit.run.chain.cover _ (cy.refs hc _)) ey
  subst y
  have ne : l ≠ q := by intro e;rw [e,h.mark] at el;contradiction
  have uq : q ∈ n.U := List.mem_append_right _ h.turn.aux
  have andC : C.conj = true := by
    rcases Box.inputs cl cy ne with ⟨a,b⟩ | ⟨a,b⟩ <;> apply pack C hc <;> simp [a,b,ul,uq]
  by_cases e : l = x
  · exact h.internal hc andC cy cl (e ▸ hx)
  exact (h.row_initial ul hx el e).no_partner h.toBranchRow hc andC cy cl

theorem origin (ha : A ∈ k.G) : ∃ C ∈ n.G, C.image (merged f i j) = some A := by
  obtain ⟨E,he,rfl⟩ := List.mem_map.mp (h.rename.gates ▸ (h.gates ▸ ha))
  obtain ⟨C,hc,im⟩ := List.mem_filterMap.mp (h.trace.prog ▸ he : E ∈ rewrite f n.G)
  exact ⟨_,hc,merged.image im⟩

theorem pre_primary (pack : Packed n) (he : e ∈ n.U ++ ids n.G) (hx : x ∈ k.X)
    (ef : merged f i j e = some x) :
    (e ∈ n.X ∧ (e = x ∨ (x = i ∧ e = j))) ∨ (x ≠ i ∧ Correction n q r x e) := by
  obtain ⟨l,ef,el⟩ := merged.name.mp ef
  have hl : l = x ∨ x = i ∧ l = j := by unfold replaceName at el;split at el <;> grind
  have old : l ∈ n.X := by
    rcases hl with rfl | ⟨_,rfl⟩
    · exact (h.before hx).1
    exact h.right
  by_cases e' : e = l
  · exact .inl ⟨e' ▸ old,e' ▸ hl⟩
  have row := h.row_initial (h.initial pack he old ef) old ef e'
  obtain ⟨li,lj⟩ := row.outside h.toRowPair
  obtain rfl := hl.resolve_right (fun e => lj e.2)
  exact .inr ⟨li,row⟩

end PairTrace
end KnuthNet
