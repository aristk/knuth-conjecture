import KnuthConjecture.Network.RetargetAnd

set_option autoImplicit false

/-! # A primary shifted by the fixed comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

structure Correction (n : Net) (q : Nat) (r : Row) (x e : Nat) : Prop where
  input : x ∈ n.X
  row : ∃ s ∈ n.R.erase r, s.Perm [q,e,x]

namespace Correction
variable (h : Correction n q r x e)
include h

theorem aux (turn : PivotRow n q r) (run : Lin n.X n.Y n.R n.P) :
    e ∈ n.Y ∧ e ≠ q := by
  obtain ⟨s,hs,eq⟩ := h.row
  obtain ⟨l,hl,mem,_⟩ := (turn.minor.perm (List.perm_cons_erase hs)).pick
  obtain ⟨nq,hy⟩ := run.square.cols.mem_erase_iff.mp hl
  have := eq.mem_iff.mp mem
  simp [nq,Ne.symm (run.sep h.input hy)] at this
  exact this ▸ And.intro hy nq

theorem signal {D : Domain} (run : Runs D l n) :
    Same D (n.port e) (fun v => xor (n.v v q) (n.v v x)) := by
  obtain ⟨_,hs,eq⟩ := h.row
  exact run.row_xor (List.mem_of_mem_erase hs) (eq.trans (List.Perm.swap _ _ _))

theorem outside (hr : RowPair σ n a q i j r p) : x ≠ i ∧ x ≠ j := by
  obtain ⟨s,hs,eq⟩ := h.row
  obtain ⟨ne,hs⟩ := hr.fit.run.lin.square.rows.mem_erase_iff.mp hs
  have nqx := hr.fit.run.lin.out hr.turn.aux
  have out : x ∉ r := fun xr => nqx ((hr.opt.no_pair
    (nonconstant hr.inst (by have := hr.big;omega)) hr.basic.normal _ hs _ hr.turn.row ne
    _ (eq.mem_iff.mpr (by simp : q ∈ [q,e,x])) hr.qr _ (eq.mem_iff.mpr (by simp : x ∈ [q,e,x])) xr) ▸ h.input)
  exact ⟨fun e => out (e ▸ hr.ir),fun e => out (e ▸ hr.jr)⟩

theorem no_partner (hr : BranchRow σ n a q i j r p)
    (hg : g ∈ n.G) (ha : g.conj = true) (hq : g.reads q) (he : g.reads e) : False := by
  obtain ⟨hy,ne⟩ := h.aux hr.turn hr.fit.run.lin
  obtain ⟨s,hs,eq⟩ := h.row
  have ok := Box.and_shift (t := n.port x) (hr.fit.run.sound _ hg) ha hq he ne.symm (h.signal hr.fit.run)
  obtain ⟨l,hl,nx,mem⟩ := hr.necessary_row hr.balanced hg (List.mem_append_right _ hr.turn.aux) h.input
    (List.mem_of_mem_erase hs) (eq.mem_iff.mpr (by simp)) ok
  have := eq.mem_iff.mp mem
  simp [nx,hr.fit.run.lin.sep hl hr.turn.aux,hr.fit.run.lin.sep hl hy] at this

theorem sent (hp : PairTrace σ τ n a q i j r p b m k z f) : f e = some x := by
  obtain ⟨s,hs,er⟩ := h.row
  exact hp.trace.on_pair_of_nodup hp.run.lin (hp.basic.normal.distinct _ (List.mem_of_mem_erase hs))
    hs er (hp.old.symm ▸ h.input)

end Correction

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem row_initial (he : e ∈ n.U) (hx : x ∈ n.X) (ef : f e = some x) (ne : e ≠ x) :
    Correction n q r x e := by
  have no := h.opt.no_pair (nonconstant h.inst (by have := h.big;omega)) h.basic.normal
  exact ⟨hx,h.trace.pair_of_width (fun L hl => (single_width h.basic q _ (List.mem_of_mem_erase hl)).2)
    (fun s hs t ht => no s (List.mem_of_mem_erase hs) t (List.mem_of_mem_erase ht))
    (h.turn.names.mem_iff.mp he) ef ne⟩

theorem mark : f q = none := (h.trace.marks q (List.mem_append_left _ List.mem_cons_self)).mpr
  List.mem_cons_self

theorem unique_mark (he : e ∈ n.U ++ ids n.G) (ef : f e = none) : e = q := by
  rcases List.mem_append.mp he with he | he
  · exact List.mem_singleton.mp ((h.trace.marks _ (h.turn.names.mem_iff.mp he)).mp ef)
  exact (h.run.chain.no_internal h.trace.action h.apart
    (fun _ hu => (h.trace.marks _ hu).mp) h.zero _ he ef).elim

end PairTrace
end KnuthNet
