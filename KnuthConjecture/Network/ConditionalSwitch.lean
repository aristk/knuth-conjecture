import KnuthConjecture.Network.ConditionalPort

set_option autoImplicit false

/-! # The only possible new obstruction is a selector at the transmitted input -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

variable {l v w' : Nat} {T J : Box}

namespace ConditionalTrace
variable (h : ConditionalTrace σ ρ n a W u i j q e d g r s K m k f)
include h

local notation "N" => n.condTail i j e d g K

theorem source (hp : Passed n f g T c) : T.reads c := by
  obtain ⟨l,hl,ne⟩ := hp.2.1.other (h.distinct_gate _ hp.1)
  have he : f l = some c := by
    have hh := h.trace.action _ hp.1
    have hd := hp.2.2
    rcases Box.inputs hl hp.2.1 ne with ⟨a,b⟩ | ⟨a,b⟩ <;>
      simp only [Box.step,a,b,h.mark,hd] at hh <;>
      cases eq : f l <;> simp [eq] at hh <;> exact congrArg some hh.symm
  by_cases eq : l = c
  · exact eq ▸ hl
  obtain ⟨J,hJ,hj⟩ := h.relay (hl.refs hp.1 _) he eq
  rw [← (h.unique hp hJ).1] at hj
  exact (h.tail_run.chain.no_self hp.1 (hj ▸ hl)).elim

theorem obstruction (hb : Balanced σ) : Obstructed ρ k a :=
  h.eq.obstructed (h.below.earlier (by have := h.equal.rank;omega)) h.balanced_after (h.no_la hb)

theorem separate (hb : Balanced σ) : SeparateAnd k := by
  intro A ha ac x hx ax y hy ay
  apply Classical.byContradiction
  intro ne
  have sm := h.obstruction hb
  rcases sm.same_degree ha ac hx hy ne ax ay with ⟨dx,dy⟩ | ⟨dx,dy⟩
  · obtain ⟨_,_,_,hp⟩ := sm.block hx ha ac ax
    obtain ⟨u,v,B,hf⟩ := hp.private_four dx hy (Ne.symm ne) ay dy
    have nd := hf.nd
    simp at nd
    have one := h.one_of_pair hb hx hy ne ha ac ax ay
    have two := h.one_of_pair hb hf.mem₃ hf.mem₄ nd.2.2 hf.other hf.second hf.ti hf.tj
    rcases one with ⟨_,e₁⟩ | ⟨_,e₁⟩ <;> rcases two with ⟨_,e₂⟩ | ⟨_,e₂⟩ <;>
      have := (h.unique e₁ e₂).2 <;> grind
  obtain ⟨_,ht⟩ := h.force hb hx dx ha ac ax
  obtain ⟨_,hu⟩ := h.force hb hy dy ha ac ay
  exact ne (h.unique ht hu).2

theorem selector (hb : Balanced σ) : ∃ T v c l w z A B,
    Passed n f g T c ∧ VisibleSelector ρ k a v c l w z A B := by
  have no : ¬AndPorts k := fun he => h.no_la hb (h.eq.labels_all
    (h.below.earlier (by have := h.equal.rank;omega))
    (h.below.symmetry _ h.equal.clean (by have := h.equal.rank;omega)) h.balanced_after he)
  obtain ⟨_,_,_,_,_,_,_,sel⟩ := (h.obstruction hb).visible_selector (h.separate hb) no
  obtain ⟨T,ht⟩ := h.force hb sel.input sel.twice sel.gate sel.first sel.arg
  exact ⟨_,_,_,_,_,_,_,_,ht,sel⟩

theorem passed_arg (hb : Balanced σ) (hp : Passed n f g T c) (hc : c ∈ k.X)
    (ac : A.conj = true) (ar : A.reads c)
    (hj : J ∈ n.G.erase g) (im : J.image f = some A) : J.reads T.dst := by
  obtain ⟨x,hx,he⟩ := Box.reads.preimage im ar
  by_cases eq : x = c
  · subst x
    have hd := (h.ports hb _ (List.mem_of_mem_erase hj) ((Box.of_image im).2.2.2.trans ac)
      _ (h.mem hc).1 hx).1
    have sole := (Net.private_reader (h.mem hc).1 hd (List.mem_of_mem_erase hj) hx).2
    have ht := sole.only _ (List.mem_of_mem_erase hp.1) (h.source hp)
    obtain ⟨ea,eb,_⟩ := Box.of_image im
    have hr := ht ▸ hp.2.1
    rcases (show J.reads g.dst from hr) with e | e
    · rw [← e,h.mark] at ea;contradiction
    rw [← e,h.mark] at eb;contradiction
  obtain ⟨R,hr,ew⟩ := h.relay (hx.refs hj _) he eq
  rw [(h.unique hp hr).1]
  exact ew ▸ hx

end ConditionalTrace
#print axioms ConditionalTrace.selector
end KnuthNet
