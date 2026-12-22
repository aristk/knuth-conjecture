import KnuthConjecture.Network.PrivateSupport

set_option autoImplicit false

/-! # Replacing a private operand after releasing a leaf -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n : Net} {X Z : List Nat} {I J : Rows} {r : Row}
    {q i p : Nat} {t : Sig} {b : Bool} {g : Box} {e : Nat} {U : List Nat} {α : Int}

namespace CycleBlock
variable (h : CycleBlock σ n a q I J)
include h

theorem release (side : AbsorbGate σ τ n a q t p b g e)
    (pe : PrivateEnd n e r) (hi : i ∈ r.erase e) :
    let R := I ++ J.erase r
    let P := (r.erase e).erase i ++ q :: n.leads g
    let Y := n.Y.erase e
    Lin n.X Y R P ∧ Solvent Y R P ∧ R ⊆ n.R ∧
      (∀ l, l ≠ e → l ≠ i → n.d l = (R.flatten ++ P).count l) ∧
      n.d i = (R.flatten ++ P).count i + 1 ∧ cost n.X Y R P + 1 ≤ n.linearCost := by
  let R := I ++ J.erase r
  let V := (r.erase e).erase i
  let P := V ++ q :: n.leads g
  let Y := n.Y.erase e
  have ee : e ∈ n.U := List.mem_append_right _ pe.aux
  have pp := side.ports_eq
  rw [ite_eq_left ee] at pp
  have rr : r.Perm (e::i::V) :=
    (List.perm_cons_erase pe.mem).trans ((List.perm_cons_erase hi).cons _)
  have old := h.rows.without_end pe side.ne
  have nd := h.basic.normal.distinct _ pe.row
  have ie := (nd.mem_erase_iff.mp hi).1
  have sub : R ⊆ n.R := fun _ h => old.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have eq (l) : n.d l = (R.flatten ++ P).count l +
      (if e = l then 2 else 0) + (if i = l then 1 else 0) := by
    rw [Net.d,Net.L,List.count_append,old.flatten.count_eq,pp.count_eq,
      List.flatten_cons,List.count_append,rr.count_eq]
    simp only [P,R,List.count_append,List.count_cons,beq_iff_eq,List.count_nil]
    by_cases zero : e = l <;> simp only [zero,ite_true,ite_false] <;> omega
  have no : (R.flatten ++ P).count e = 0 := by
    have := eq e
    rw [pe.degree,ite_eq_left rfl,ite_eq_right ie] at this
    omega
  have sq : Square Y R := (pe.pivot h.fit.run).minor.perm
    (List.Perm.cons_inv ((List.perm_cons_erase pe.row).symm.trans old))
  have small (l) (hl : l ∈ R.flatten ++ P) : l ∈ n.X ++ Y := by
    have ne : l ≠ e := fun a => List.count_eq_zero.mp no (a ▸ hl)
    have mem : l ∈ n.L := by
      have := List.count_pos_iff.mpr hl
      have hh := eq l
      exact List.count_pos_iff.mp (by change 0 < n.d l;omega)
    rcases List.mem_append.mp (h.fit.run.lin.cover _ mem) with hx|hy
    · exact List.mem_append_left _ hx
    exact List.mem_append_right _ ((List.mem_erase_of_ne ne).mpr hy)
  have lin : Lin n.X Y R P := ⟨h.fit.run.lin.names.sublist (List.erase_sublist.append_left _),
    fun _ e => small _ (List.mem_append_left _ e),fun _ e => small _ (List.mem_append_right _ e),sq⟩
  have keep (l) (le : l ≠ e) (li : l ≠ i) : n.d l = (R.flatten ++ P).count l := by
    simpa [le.symm,li.symm] using eq l
  obtain ⟨iu,deg⟩ := pe.left_over h.toMainCase hi
  have paid : Solvent Y R P := by
    intro l hl
    obtain ⟨ne,hy⟩ := h.fit.run.lin.square.cols.mem_erase_iff.mp hl
    by_cases li : l = i
    · subst l
      have hh := eq i
      rw [ite_eq_right ie.symm,ite_eq_left rfl] at hh
      have := deg hy
      omega
    rw [← keep _ ne li]
    exact h.basic.normal.paid _ hy
  refine ⟨lin,paid,sub,keep,by have h' := eq i;rw [ite_eq_right ie.symm,ite_eq_left rfl,Nat.add_zero] at h';exact h',?_⟩
  change cost n.X Y R P + 1 ≤ cost n.X n.Y n.R n.P
  have fee := h.fit.run.lin.formula h.basic.normal.paid
  rw [old.flatten.length_eq,List.flatten_cons,List.length_append,rr.length_eq,pp.length_eq,
    old.length_eq] at fee
  have newer := lin.formula paid
  simp only [R,P,List.length_cons,List.length_append,List.length_nil] at fee newer ⊢
  omega

theorem unused_leaf (side : AbsorbGate σ τ n a q t p b g e)
    (pe : PrivateEnd n e r) (hm : Minor n.Y I J U Z) (hu : q ∈ U)
    (hi : i ∈ r.erase e) (out : i ∉ U) (off : i ∉ places n.X I) : False := by
  let R := I ++ J.erase r
  let V := (r.erase e).erase i
  let P := V ++ q :: n.leads g
  let Y := n.Y.erase e
  have ee : e ∈ n.U := List.mem_append_right _ pe.aux
  have ie := ((h.basic.normal.distinct _ pe.row).mem_erase_iff.mp hi).1
  obtain ⟨iu,_⟩ := pe.left_over h.toMainCase hi
  obtain ⟨lin,paid,sub,keep,_,fee⟩ := h.release side pe hi
  obtain ⟨minor,bound⟩ := h.rows.minor_end pe side.ne hm
  have oldout := h.rows.private_out pe side.ne
  apply h.assign (V := V) side hu (fun _ e => List.mem_of_mem_erase e) sub lin minor
    (bound.trans (h.precise hm hu).1)
  · apply h.load hm hu
    intro l hl
    exact Nat.le_of_eq (keep _ (fun h => oldout (h ▸ hm.2.2.1 _ hl)) (fun h => out (h ▸ hl)))
  · intro l hl
    exact Nat.le_of_eq ((h.twice _ hl).symm.trans (keep _ (h.fit.run.lin.sep (places.mem.mp hl).2
      pe.aux) (fun h => off (h ▸ hl))))
  · change cost n.X Y R P + _ ≤ cost n.X n.Y n.R n.P
    rw [ite_eq_left ee]
    exact fee
  intro ρ hs _ hf _
  refine ⟨paid,i,iu,?_,fun _ hz => pe.depends h.toMainCase hi hf hs hz⟩
  exact (List.mem_append.mp iu).imp_right (fun iy => lin.square.det.mem ((List.mem_erase_of_ne ie).mpr iy))

end CycleBlock

/-! ## Replacing a private operand on the active side of the first AND -/

/-- The phase difference can depend on the controlling bit. -/
def OnLevel (D : Domain) (s l t : Sig) :=
  ∀ ⦃x y⦄, D x → D y → s x = s y → xor (l x) (l y) = xor (t x) (t y)

structure PrivateGate (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (g : Box)
    (e : Nat) (r : Row) : Prop extends MainCase σ n a where
  gate : FirstAnd n g
  left : g.reads q
  right : g.reads e
  ne : q ≠ e
  exit : PrivateEnd n e r

namespace PrivateGate
variable (h : PrivateGate σ n a q g e r)
include h

theorem op (same : OnLevel σ.Dom (n.port q) (n.port e) t) :
    Op σ.Dom true (n.port q) t (n.port g.dst) := by
  obtain ⟨c,d,u,hh⟩ := Box.and_phases (h.fit.run.sound _ h.gate.gate) h.gate.conj h.left h.right h.ne
  obtain ⟨x,hx,cx⟩ : ∃ x, σ.Dom x ∧ xor c (n.v x q) = true := by
    apply Classical.byContradiction
    intro hn
    apply h.opt.variable_gate (nonconstant h.inst (by have := h.big;omega)) h.gate.gate
    refine ⟨u,fun x hx => ?_⟩
    have eq : xor c (n.v x q) = false := Bool.eq_false_iff.mpr (fun e => hn ⟨_,hx,e⟩)
    simp [Net.port,wire,hh _ hx,eq]
  refine ⟨c,xor d (xor (n.v x e) (t x)),Same.of_phase (b := u) fun y hy => ?_⟩
  change n.v y g.dst = xor u (xor c (n.v y q) && _)
  rw [hh y hy]
  cases cy : xor c (n.v y q) with
  | false => simp
  | true =>
    have eq : n.v x q = n.v y q := Bool.xor_right_inj.mp (cx.trans cy.symm)
    have hl : xor (n.v x e) (n.v y e) = xor (t x) (t y) := same hx hy eq
    simp only [Bool.true_and]
    rw [Bool.xor_assoc d, Bool.xor_assoc (n.v x e), ← hl, ← Bool.xor_assoc (n.v x e),
      Bool.xor_self,Bool.false_xor]

theorem literal (hi : i ∈ n.U) (ne : e ≠ i)
    (ok : Op σ.Dom true (n.port q) (n.port i) (n.port g.dst)) : False := by
  let C : Box := ⟨g.dst,q,i,true⟩
  obtain ⟨G,L,hp,he,hc⟩ := h.fit.run.chain.retarget (r := C) h.gate.gate rfl
    (.inr h.left) (.inl hi)
  let m := {n with G := G}
  have run : Runs σ.Dom (target σ) m := by
    refine ⟨h.fit.run.lin.program_ports _ _,h.fit.run.holds,h.fit.run.wide,hc,?_,h.fit.run.result⟩
    intro B hB
    rcases List.mem_cons.mp (he.mem_iff.mp hB) with rfl | hl
    · exact ok
    exact h.fit.run.sound _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hl))
  have price : m.price = n.price := by simp [m,Net.price,Net.gates,he.length_eq,hp.length_eq]
  have opt : Opt σ.Dom (target σ) (Input σ) m :=
    ⟨run,⟨h.opt.src.input⟩,fun _ e d => price.symm ▸ h.opt.low _ e d⟩
  have ee : e ∈ n.U := List.mem_append_right _ h.exit.aux
  have old := h.exit.port
  rw [Net.P,count_ports ee,(refs_perm hp _).count_eq,refs,List.count_cons,List.count_cons] at old
  have paid := opt.paid e h.exit.aux
  change 2 ≤ (n.R.flatten ++ ports n.U G n.o).count e at paid
  rw [List.count_append,h.exit.single,count_ports ee,(refs_perm he _).count_eq,refs] at paid
  simp only [C,List.count_cons,beq_iff_eq,h.ne,ne.symm,ite_false] at paid
  have read := h.right
  simp only [Box.reads] at read
  simp only [beq_iff_eq] at old
  grind

theorem short (sub : X ⊆ n.U) (off : e ∉ X)
    (same : OnLevel σ.Dom (n.port q) (n.port e) (par n.v X)) : 2 ≤ X.length := by
  have ok := h.op same
  match X with
  | [] =>
    have nc := nonconstant h.inst (by have := h.big;omega)
    rcases ok.swap.fixed_left ⟨false,fun _ _ => rfl⟩ with hv | he
    · exact (h.opt.variable_gate nc h.gate.gate hv).elim
    exact (h.opt.no_copy nc h.gate.gate (h.gate.mem h.left) he).elim
  | [i] =>
    rw [show par n.v [i] = n.port i by funext x;exact Bool.xor_false _] at ok
    exact (h.literal (sub List.mem_cons_self) (by simpa using off) ok).elim
  | _::_::_ => simp

end PrivateGate

end KnuthNet
