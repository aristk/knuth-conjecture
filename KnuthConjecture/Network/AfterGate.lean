import KnuthConjecture.Network.DeadPort

set_option autoImplicit false

/-! # The live program obtained by opening an AND gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure AfterGate (σ : State145) (n : Net) (a : Nat → Nat) (g : Box) (H L : Program) : Prop
    extends MainCase σ n a where
  gate : g ∈ n.G
  conj : g.conj = true
  perm : n.G.Perm (g::(L ++ H))
  chain : Chain (g.dst :: n.U) H n.o
  live : Live H n.o

theorem MainCase.after_gate (h : MainCase σ n a) (hg : g ∈ n.G) (hc : g.conj = true) :
    ∃ H L, AfterGate σ n a g H L := by
  obtain ⟨H,L,hp,ch,hl⟩ := (h.fit.run.chain.cut_gate hg).live_part
  exact ⟨_,_,h,hg,hc,(List.perm_cons_erase hg).trans (hp.cons g),ch,hl⟩

namespace AfterGate
variable (h : AfterGate σ n a g H L)
include h

theorem nd : (g::(L ++ H)).Nodup := h.perm.nodup_iff.mp h.fit.run.chain.gates_nd

theorem sub : H ⊆ n.G := fun _ e =>
  h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ e))

theorem gone : g ∉ H := fun e => (List.nodup_cons.mp h.nd).1 (List.mem_append_right _ e)

theorem lost (ha : A ∈ L) : A ∈ n.G ∧ A ≠ g ∧ A ∉ H := by
  have nd := List.nodup_cons.mp h.nd
  exact ⟨h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
    fun e => nd.1 (List.mem_append_left _ (e ▸ ha)),
    fun he => (List.nodup_append.mp nd.2).2.2 _ ha _ he rfl⟩

theorem loss (ha : A ∈ n.G) (ne : A ≠ g) (ho : A ∉ H) : A ∈ L :=
  (List.mem_append.mp ((List.mem_cons.mp (h.perm.mem_iff.mp ha)).resolve_left ne)).resolve_right ho

theorem covers (hi : i ∈ refs H n.o) : i ∈ refs n.G n.o := by
  rcases of_ref hi with e | ⟨B,hb,hr⟩
  · exact e.symm ▸ answer_ref _ _
  exact (show B.reads i from hr).refs (h.sub hb) _

theorem used : g.dst ∈ refs H n.o := by
  apply Classical.byContradiction
  intro off
  have ch : Chain n.U H n.o :=
    h.chain.narrow (List.Sublist.cons _ (List.Sublist.refl _))
      fun _ e => (List.mem_cons.mp (mem_ports.mp e).2).resolve_left
        (fun eq => off (eq ▸ (mem_ports.mp e).1))
  have run : Runs σ.Dom (target σ) {n with G := H} :=
    ⟨h.fit.run.lin.program_ports _ _,h.fit.run.holds,h.fit.run.wide,ch,
      fun _ e => h.fit.run.sound _ (h.sub e),h.fit.run.result⟩
  refine h.opt.no_drop ⟨_,run,rfl,rfl,?_⟩
  simp [Net.gates,h.perm.length_eq]
  omega

theorem paid (hq : q ∈ n.U) (gq : g.reads q) :
    (refs H n.o).count q + 1 = (refs n.G n.o).count q := by
  have off : q ∉ arguments L := by
    intro he
    obtain ⟨C,hc,cq⟩ := mem_arguments.mp he
    obtain ⟨hg,ne,hn⟩ := h.lost hc
    exact hn (h.keep_reader h.gate h.conj hq gq h.sub h.chain hg ne cq)
  have ne := h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ h.gate
  rw [(refs_perm h.perm _).count_eq,refs,arguments_refs,List.count_cons,List.count_cons,
    List.count_append,List.count_eq_zero.mpr off]
  rcases gq with rfl | rfl <;> simp [ne,ne.symm]

theorem earlier (hl : L.length ≤ 1) (ha : A ∈ n.G) (hn : A ∉ H) :
    A = g ∨ g.reads A.dst := by
  by_cases ne : A = g
  · exact .inl ne
  have ha' := h.loss ha ne hn
  have off : A.dst ∉ refs H n.o := by
    intro he
    rcases List.mem_append.mp (h.chain.cover _ he) with e | e
    · rcases List.mem_cons.mp e with eq | hu
      · exact ne (h.fit.run.chain.same_box ha h.gate eq)
      exact h.fit.run.chain.sep hu (mem_ids.mpr ⟨_,ha,rfl⟩)
    obtain ⟨C,hc,ce⟩ := mem_ids.mp e
    exact hn (h.fit.run.chain.same_box (h.sub hc) ha ce ▸ hc)
  have eq : L = [A] := by
    cases L with
    | nil => contradiction
    | cons l L =>
      have : L = [] := by simpa using hl
      subst L
      simp only [List.mem_singleton] at ha'
      rw [ha']
  have hr := (refs_perm h.perm n.o).mem_iff.mp (h.basic.live _ ha)
  rw [eq] at hr
  have loop := h.fit.run.chain.no_loop ha
  simp only [List.cons_append,List.nil_append,refs,List.mem_cons] at hr
  exact .inr (hr.elim Or.inl (fun r => r.elim Or.inr fun r =>
    (loop (r.imp_right (fun k => k.resolve_right off))).elim))

theorem count (hl : L.length ≤ 1) :
    (refs n.G n.o).count g.dst = (refs H n.o).count g.dst := by
  have off : g.dst ∉ arguments L := by
    intro he
    obtain ⟨C,hc,cg⟩ := mem_arguments.mp he
    obtain ⟨hg,ne,hn⟩ := h.lost hc
    exact h.fit.run.chain.no_cycle h.gate hg cg ((h.earlier hl hg hn).resolve_left ne)
  have loop := not_or.mp (h.fit.run.chain.no_loop h.gate)
  rw [(refs_perm h.perm _).count_eq,refs,arguments_refs,List.count_cons,List.count_cons,
    List.count_append,List.count_eq_zero.mpr off]
  simp [Ne.symm loop.1,Ne.symm loop.2]

end AfterGate
end KnuthNet
