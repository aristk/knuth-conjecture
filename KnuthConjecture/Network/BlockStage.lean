import KnuthConjecture.Network.AfterGate

set_option autoImplicit false

/-! # A pivot and a gate output exposed as two inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure BlockSide (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) : Prop extends AuxFace σ n a q t p where
  pack : Packed n
  cut : τ = cut11 σ t p b
  face : FullFace σ τ t b
  fee : phi11 σ - phi11 τ = 6
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  fixedG : Fixed τ.Dom (n.port g.dst)

structure Stage (σ : State145) (n : Net) (q : Nat) (g : Box) (H : Program) (k : Net) : Prop where
  run : Runs σ.Dom (target σ) k
  value : k.v = n.v
  inputs : [q,g.dst] ⊆ k.X
  rest : omitNames [q,g.dst] k.X ⊆ n.X
  program : k.G = H
  output : k.o = n.o
  rows : k.R ⊆ n.R
  wide : ∀ r ∈ k.R, 2 ≤ (omitNames [q,g.dst] r).length

def Earns (n k : Net) (q d : Nat) : Prop := k.price + d ≤ n.price + 2 + k.d q

def Net.staged (n : Net) (q : Nat) (g : Box) (r : Row) (H : Program) :=
  {(n.dropPivot q r).openAt g with G := H}

namespace AfterGate
variable (h : AfterGate σ n a g H L)
include h

theorem staged (pv : PivotRow n q r) : Stage σ n q g H (n.staged q g r H) := by
  let k := (n.dropPivot q r).openAt g
  have run : Runs σ.Dom (target σ) k := (pv.drop h.fit.run).openAt h.gate
  have sub : H ⊆ k.G := by
    intro l hl
    exact (List.mem_erase_of_ne (show l ≠ g from fun e => h.gone (e ▸ hl))).mpr (h.sub hl)
  have hc : Chain k.U H n.o := by
    apply h.chain.change
    · intro l hr hu
      exact (List.mem_append.mp (run.chain.cover _ (by
        rcases of_ref hr with e | ⟨C,hc,cl⟩
        · exact e.symm ▸ answer_ref _ _
        exact (show C.reads l from cl).refs (sub hc) _))).resolve_right (by
          intro he
          obtain ⟨C,hc,ce⟩ := mem_ids.mp he
          have hg : C ∈ n.G := List.mem_of_mem_erase hc
          rcases List.mem_cons.mp hu with e | hu
          · exact (h.fit.run.chain.gates_nd.mem_erase_iff.mp hc).1
              (h.fit.run.chain.same_box hg h.gate (ce.trans e))
          exact h.fit.run.chain.sep hu (mem_ids.mpr ⟨_,hg,ce⟩))
    intro l hl he
    obtain ⟨C,hh,eq⟩ := mem_ids.mp he
    exact run.chain.sep hl (mem_ids.mpr ⟨_,sub hh,eq⟩)
  refine ⟨⟨run.lin.program_ports _ _,run.holds,run.wide,hc,fun _ e => run.sound _ (sub e),
    run.result⟩,rfl,?_,?_,rfl,rfl,fun _ e => List.mem_of_mem_erase e,?_⟩
  · simp [Net.staged,Net.openAt,Net.dropPivot]
  · intro l hl
    obtain ⟨hl,off⟩ := mem_omit.mp hl
    change l ∈ g.dst::q::omitNames (n.soleInputs r) n.X at hl
    simp at off
    exact (mem_omit.mp ((List.mem_cons.mp ((List.mem_cons.mp hl).resolve_left off.2)).resolve_left off.1)).1
  intro s hs
  have old : s ∈ n.R := List.mem_of_mem_erase hs
  have off : g.dst ∉ s := fun e => h.fit.run.chain.sep
    (h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,old,e⟩)) (mem_ids.mpr ⟨_,h.gate,rfl⟩)
  have hh := length_omit [q,g.dst] s (by
    simp [show q ≠ g.dst from fun e => h.fit.run.chain.sep
      (List.mem_append_right _ pv.aux) (mem_ids.mpr ⟨_,h.gate,e.symm⟩)])
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,off,ite_false,
    Nat.add_zero,(h.basic.normal.distinct _ old).count] at hh
  have := h.basic.normal.wide _ old
  split at hh <;> omega

theorem staged_price (pv : PivotRow n q r) (gq : g.reads q) :
    (n.staged q g r H).price + saving n q r + L.length =
      n.price + 2 + (n.staged q g r H).d q := by
  let k := n.staged q g r H
  have hs := h.staged pv
  have hp := pv.dropped_price h.fit.run h.basic
  have eq : k.price + L.length = (n.dropPivot q r).price := by
    have := h.perm.length_eq
    simp only [List.length_cons,List.length_append] at this
    simp only [k,Net.price,Net.gates,Net.staged,Net.openAt,List.length_cons,Net.dropPivot,Net.turn]
    omega
  have cnt : k.d q + 1 = (n.dropPivot q r).d q := by
    rw [k.degree (List.mem_append_left _ (hs.inputs List.mem_cons_self)),
      (n.dropPivot q r).degree (List.mem_append_left _ List.mem_cons_self)]
    have := h.paid (List.mem_append_right _ pv.aux) gq
    change (n.R.erase r).flatten.count q + (refs H n.o).count q + 1 =
      (n.R.erase r).flatten.count q + (refs n.G n.o).count q
    omega
  change k.price + _ + _ = n.price + 2 + k.d q
  omega

end AfterGate
end KnuthNet
