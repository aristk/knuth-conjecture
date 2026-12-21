import KnuthConjecture.Network.RestPorts

set_option autoImplicit false

/-! # Matching the two XOR transmissions to the direct AND inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

structure RelayPair (σ ρ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (b : Bool) (g T : Box) (w : Bits) (H L : Program) (f : Wiring) (o : Nat)
    (d : Bool) (k : Net) (x z' : Nat) (A B : Box) : Prop extends
    Still σ ρ n a q i j r p b g T w H L f o d k where
  name₁ : x ∈ k.X
  name₂ : z' ∈ k.X
  diff_name : x ≠ z'
  box₁ : A ∈ H
  box₂ : B ∈ H
  read₁ : A.reads g.dst
  read₂ : B.reads T.dst
  send₁ : f A.dst = some x
  send₂ : f B.dst = some z'

structure Switched (σ ρ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (b : Bool) (g T : Box) (w : Bits) (H L : Program) (f : Wiring) (o : Nat)
    (d : Bool) (k : Net) (x z' : Nat) (A B : Box) (u y c : Nat) (J K : Box) : Prop
    extends RelayPair σ ρ n a q i j r p b g T w H L f o d k x z' A B where
  sel : SelectorForm ρ k a u x y z' c J K

theorem Still.switched (h : Still σ ρ n a q i j r p b g T w H L f o d k) :
    ∃ G R x z' A B u y c J K, Switched σ ρ n a q i j r p b G R w H L f o d k x z' A B u y c J K := by
  obtain ⟨u,x,y,z,c,J,K,sel⟩ := h.selector
  obtain ⟨A,ha,ag,_⟩ := h.reader
  obtain ⟨B,hb,bt,_⟩ := h.swap.reader
  have ea := h.restrict_and ha ag hb bt sel.input ⟨_,sel.gate,sel.first,sel.arg⟩
  have eb := h.restrict_and ha ag hb bt sel.right ⟨_,sel.other,sel.second,sel.partner⟩
  rcases ea with ea | ea <;> rcases eb with eb | eb
  · exact (sel.qj (Option.some.inj (ea.symm.trans eb))).elim
  · exact ⟨_,_,_,_,_,_,_,_,_,_,_,⟨h,sel.input,sel.right,sel.qj,ha,hb,ag,bt,ea,eb⟩,sel⟩
  · exact ⟨_,_,_,_,_,_,_,_,_,_,_,⟨h.swap,sel.input,sel.right,sel.qj,hb,ha,bt,ag,ea,eb⟩,sel⟩
  exact (sel.qj (Option.some.inj (ea.symm.trans eb))).elim


namespace RelayPair
variable (h : RelayPair σ ρ n a q i j r p b g T w H L f o d k x z' A B)
include h

theorem swap : RelayPair σ ρ n a q i j r p b T g w H L f o d k z' x B A :=
  ⟨h.toStill.swap,h.name₂,h.name₁,h.diff_name.symm,h.box₂,h.box₁,h.read₂,h.read₁,h.send₂,h.send₁⟩

theorem unique (he : e ∈ refs H n.o) (ef : f e = some α) (ne : e ≠ α) :
    (e = A.dst ∧ α = x) ∨ (e = B.dst ∧ α = z') := by
  obtain ⟨C,hc,rfl,hr⟩ := h.relay (h.core.cover _ he) ef ne
  rcases hr with cr | cr
  · rw [(sole_of_count h.box₁ h.read₁ h.budget.1).only _ hc cr] at ef ⊢
    exact .inl ⟨rfl,Option.some.inj (ef.symm.trans h.send₁)⟩
  rw [(sole_of_count h.box₂ h.read₂ h.swap.budget.1).only _ hc cr] at ef ⊢
  exact .inr ⟨rfl,Option.some.inj (ef.symm.trans h.send₂)⟩

theorem standalone (he : e ∈ refs H n.o) (ef : f e = some α) (nx : α ≠ x) (ny : α ≠ z') :
    e = α := by
  apply Classical.byContradiction
  intro ne
  exact (h.unique he ef ne).elim (fun p => nx p.2) (fun p => ny p.2)

theorem at_input (he : e ∈ refs H n.o) (ef : f e = some x) : e = x ∨ e = A.dst := by
  apply Classical.or_iff_not_imp_left.mpr
  intro ne
  exact ((h.unique he ef ne).resolve_right (fun p => h.diff_name p.2)).1

theorem takes : A.reads x := by
  obtain ⟨e,he,ne⟩ := Box.reads.other h.read₁ (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (h.old h.box₁).1)
  have ex : f e = some x := by
    have hh := h.action _ h.box₁
    rcases Box.inputs he h.read₁ ne with ⟨a,b⟩ | ⟨a,b⟩ <;>
      cases eq : f e <;> simp only [Box.step,a,b,h.head,eq,h.send₁,Option.some.injEq,or_false,
        reduceCtorEq] at hh
    all_goals exact congrArg some hh.symm
  exact ((h.at_input (he.refs h.box₁ _) ex).resolve_right
    (fun e => h.core.no_self h.box₁ (e ▸ he))) ▸ he

theorem quiet_label : w A.dst = false := by
  have e := h.partial'.input x (h.old_input h.name₁).1
  have ne := h.internal_id x (List.mem_append_left _ (h.old_input h.name₁).1)
  rcases Box.inputs h.takes h.read₁ ne with ⟨a,b⟩ | ⟨a,b⟩ <;>
    simp [h.propagate _ (h.old h.box₁).1,a,b,e,h.first]

theorem retained (hc : C ∈ H) (hr : C.reads A.dst) :
    ∃ E ∈ k.G, C.image f = some E ∧ E.reads x := by
  have ng : ¬C.reads g.dst := fun he => h.core.no_self h.box₁
    (((sole_of_count h.box₁ h.read₁ h.budget.1).only _ hc he) ▸ hr)
  have nt : ¬C.reads T.dst := by
    intro he
    have eq := (sole_of_count h.box₂ h.read₂ h.swap.budget.1).only _ hc he
    subst C
    have tt := h.swap.takes
    have ne := h.toTwoCore.swap.internal_id z' (List.mem_append_left _ (h.old_input h.name₂).1)
    rcases tt.pair h.read₂ ne hr with e | e
    · exact h.core.sep (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (h.old_input h.name₂).1))) (mem_ids.mpr ⟨_,h.box₁,e⟩)
    exact h.core.sep (List.mem_cons_of_mem _ List.mem_cons_self) (mem_ids.mpr ⟨_,h.box₁,e⟩)
  have survives (l) (hl : C.reads l) : ∃ t, f l = some t :=
    Option.ne_none_iff_exists'.mp (fun e => (h.marked (h.core.cover _ (hl.refs hc _)) e).elim
      (fun a => ng (a ▸ hl)) (fun a => nt (a ▸ hl)))
  obtain ⟨l,el⟩ := survives _ (.inl rfl)
  obtain ⟨r,er⟩ := survives _ (.inr rfl)
  have im : C.image f = some {C with a := l,b := r} := by simp [Box.image,el,er]
  refine ⟨_,?_,im,Box.reads.push im hr h.send₁⟩
  rw [h.gates]
  exact List.mem_filterMap.mpr ⟨_,hc,im⟩

end RelayPair
end KnuthNet
