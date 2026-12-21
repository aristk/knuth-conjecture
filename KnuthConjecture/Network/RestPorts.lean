import KnuthConjecture.Network.PrivateObstruction

set_option autoImplicit false

/-! # At most two direct AND inputs can reappear -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

namespace QuietCore
variable (h : QuietCore σ n a q i j r p b g T w H L f o)
include h

theorem swap : QuietCore σ n a q i j r p b T g w H L f o := by
  refine ⟨h.toTwoCore.swap,?_,h.action,h.tail,h.head,h.identity,h.survive,h.output,h.quiet,h.length⟩
  exact fun l hl => h.faithful l (by simpa only [List.mem_append,List.mem_cons,or_comm,
    or_left_comm,or_assoc] using hl)

theorem marked (he : e ∈ (g.dst :: T.dst :: n.U) ++ ids H) (ef : f e = none) :
    e = g.dst ∨ e = T.dst := by
  rcases List.mem_append.mp he with hi | hi
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl rfl
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr rfl
    rw [h.identity _ hi] at ef;contradiction
  exact (h.survive _ hi ef).elim

theorem relay (he : e ∈ (g.dst :: T.dst :: n.U) ++ ids H) (ef : f e = some x) (ne : e ≠ x) :
    ∃ A ∈ H, A.dst = e ∧ (A.reads g.dst ∨ A.reads T.dst) := by
  obtain ⟨A,ha,rfl⟩ := mem_ids.mp ((List.mem_append.mp he).resolve_left (fun hm => ne (h.original _ hm ef)))
  have hh := h.action _ ha
  have some : f A.a = none ∨ f A.b = none := by
    cases ea : f A.a <;> cases eb : f A.b <;> simp only [Box.step,ea,eb,ef] at hh ⊢ <;> simp_all only
      [Option.some.injEq,or_true,true_or,Ne.symm ne]
  refine ⟨_,ha,rfl,?_⟩
  rcases some with ea | eb
  · exact (h.marked (h.core.cover _ (box_refs ha _).1) ea).imp (fun e => .inl e.symm) (fun e => .inl e.symm)
  exact (h.marked (h.core.cover _ (box_refs ha _).2) eb).imp (fun e => .inr e.symm) (fun e => .inr e.symm)

end QuietCore


namespace Still
variable (h : Still σ ρ n a q i j r p b g T w H L f o d k)
include h

theorem swap : Still σ ρ n a q i j r p b T g w H L f o d k :=
  ⟨h.toQuietCore.swap,h.chart,h.eq,h.inputs',h.value,h.gates,h.answer,h.both,h.all_rows,h.rows⟩

theorem old_input (hx : x ∈ k.X) : x ∈ n.X ∧ x ≠ i ∧ x ≠ j :=
  (Net.member_pair h.fit.run.lin.inputs).mp (h.inputs' ▸ hx)

theorem valid (ha : A ∈ H) : A.valid w :=
  h.partial'.valid _ (h.old ha).1 (not_or.mpr (h.old ha).2)

theorem zero_arg (ha : A ∈ H) (hc : A.conj = true) (hr : A.reads x) : w x = false := by
  rcases hr with rfl | rfl
  · exact ((h.valid ha).2 hc).1
  exact ((h.valid ha).2 hc).2

theorem needs (hx : x ∈ k.X) (hi : AndInput k x) :
    ∃ A ∈ H, f A.dst = some x ∧ (A.reads g.dst ∨ A.reads T.dst) := by
  obtain ⟨B,hb,bc,bx⟩ := hi
  obtain ⟨A,ha,im⟩ := List.mem_filterMap.mp (h.gates ▸ hb : B ∈ rewrite f H)
  obtain ⟨l,hl,el⟩ := Box.reads.preimage im bx
  have ne : l ≠ x := by
    intro e
    have hz := h.zero_arg ha ((Box.of_image im).2.2.2.trans bc) hl
    rw [e,h.partial'.input _ (h.old_input hx).1] at hz
    contradiction
  obtain ⟨C,hc,ce,hr⟩ := h.relay (h.core.cover _ (hl.refs ha _)) el ne
  exact ⟨_,hc,ce.symm ▸ el,hr⟩

theorem restrict_and (ha : A ∈ H) (ag : A.reads g.dst) (hb : B ∈ H) (bt : B.reads T.dst)
    (hx : x ∈ k.X) (hi : AndInput k x) : f A.dst = some x ∨ f B.dst = some x := by
  obtain ⟨C,hc,ce,hr⟩ := h.needs hx hi
  rcases hr with hg | ht
  · rw [(sole_of_count ha ag h.budget.1).only _ hc hg] at ce
    exact .inl ce
  rw [(sole_of_count hb bt h.swap.budget.1).only _ hc ht] at ce
  exact .inr ce

theorem two_only : ¬ThreeDirect k := by
  rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz,ax,ay,az⟩
  obtain ⟨A,ha,ag,_⟩ := h.reader
  obtain ⟨B,hb,bt,_⟩ := h.swap.reader
  have fx := h.restrict_and ha ag hb bt hx ax
  have fy := h.restrict_and ha ag hb bt hy ay
  have fz := h.restrict_and ha ag hb bt hz az
  grind

theorem selector : HasSelector ρ k a := by
  have rank : ρ.Fp.length < σ.Fp.length := by have := h.chart.rank;omega
  exact h.eq.selector (h.below.earlier rank) (h.below.symmetry _ h.chart.clean rank)
    h.chart.balanced h.impossible h.two_only

end Still
end KnuthNet
