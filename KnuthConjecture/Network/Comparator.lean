import KnuthConjecture.Network.TriadSolo

set_option autoImplicit false

/-! # Replacing a three-way equality test by one new input -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {z w : Nat} {c : Bool}

structure Comparator (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig)
    (p i j k : Nat) (U W : List Nat) : Prop where
  inst : Inst37 σ
  below : Below Lower σ
  run : Runs σ.Dom (target σ) n
  live : Live n.G n.o
  different : ∀ g ∈ n.G, g.a ≠ g.b
  external : p ∉ n.R.flatten ∧ q ∉ n.R.flatten
  used : p ∈ refs n.G n.o ∧ q ∈ refs n.G n.o
  inputs : n.X.Perm (p::q::U)
  real : σ.Re.Perm (i::j::k::W)
  nz : U ≠ []
  read : ∀ t ∈ U, a t ∈ W ∧ Same σ.Dom (n.port t) (coord (a t))
  nd : (U.map a).Nodup
  logic : Same σ.Dom (n.port p) (allThree σ i j k)
  linear : BoolLinearForm l
  paid : Same σ.Dom (n.port q) l
  free : (∃ v, Solo σ i v) ∧ (∃ v, Solo σ j v) ∧ (∃ v, Solo σ k v)
  index : σ.Re.length + 5 ≤ 2 * σ.Fp.length
  budget : 2 * U.length + 17 ≤ phi11 σ
  saving : (n.price : Int) + 14 ≤ phi11 σ

namespace Triad
variable (h : Triad σ n a q l g i j r s K x y z)
include h

theorem contract :
    ∃ m U W, Comparator σ m a q l g.dst (a x) (a y) (a z) U W := by
  let T := omitNames [x,y,z] n.X
  let Y := Duo.names n i j
  have tr := h.ends
  have run := h.opt.run
  obtain ⟨H,perm,hc,_⟩ := run.chain.early tr.gate.gate tr.gate.left tr.gate.right
  let m := {n with X := g.dst :: T,Y := Y,R := K,G := H}
  have ts : T.Sublist n.X := List.filter_sublist
  have ys : Y.Sublist n.Y := List.erase_sublist.trans List.erase_sublist
  have sub : T ++ Y ⊆ n.U := (ts.append ys).subset
  have hj := tr.gate.mem tr.two
  have hi := tr.gate.mem tr.one
  have avail {t} (ht : t ∈ n.U) (nx : t ∉ [x,y,z]) (ni : t ≠ i) (nj : t ≠ j) : t ∈ T ++ Y := by
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (mem_omit.mpr ⟨ht,nx⟩)
    exact List.mem_append_right _ ((List.mem_erase_of_ne nj).mpr ((List.mem_erase_of_ne ni).mpr ht))
  have gd := hc.2.2.1
  have old : K.flatten ⊆ n.R.flatten := by
    intro w hw
    obtain ⟨u,hu,hw⟩ := List.mem_flatten.mp hw
    exact List.mem_flatten.mpr ⟨_,tr.tailsub hu,hw⟩
  have rows (t) (ht : t ∈ K.flatten) : t ∈ m.U :=
    List.mem_cons_of_mem _ (avail (run.lin.rows t (old ht))
      (fun e => h.unused _ e (List.mem_append_left _ ht))
      (fun e => tr.tail.1 (e ▸ ht)) (fun e => tr.tail.2 (e ▸ ht)))
  have names : m.U.Nodup :=
    List.nodup_cons.mpr ⟨fun e => gd (sub e),run.lin.names.sublist (ts.append ys)⟩
  have lin : Lin m.X m.Y m.R m.P :=
    ⟨names,rows,fun _ e => (mem_ports.mp e).2,(tr.lin run).square⟩
  have dis (t) (ht : t ∈ n.U) (hr : g.reads t) (hp : n.P.count t = 1) : t ∉ refs H n.o := by
    rw [Net.P,count_ports ht,(refs_perm perm _).count_eq,refs,List.count_cons,List.count_cons] at hp
    apply List.count_eq_zero.mp
    rcases hr with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at hp <;> omega
  have du (u) (hu : u ∈ n.U) (hn : u ∉ [i,j]) (he : u ∈ refs H n.o) :
      u ∈ Duo.external n i j := by
    simp at hn
    have e : u ∈ n.P := mem_ports.mpr ⟨(refs_perm perm _).mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)),hu⟩
    exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hn.2).mpr e,by simpa using hn.1⟩
  have chain : Chain m.U H n.o := by
    apply hc.2.2.2.change
    · intro t ht hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact List.mem_cons_self
      have ni : t ≠ i := fun e => dis _ hi tr.one tr.left.port (e ▸ ht)
      have nj : t ≠ j := fun e => dis _ hj tr.two tr.right.port (e ▸ ht)
      exact List.mem_cons_of_mem _ (avail hm (fun e => h.unused _ e
        (List.mem_append_right _ (du t hm (by simp [ni,nj]) ht))) ni nj)
    intro t ht
    apply hc.2.2.2.sep
    exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right fun hh => sub hh)
  have oldg : H ⊆ n.G := fun _ e => perm.mem_iff.mpr (List.mem_cons_of_mem _ e)
  have hr : Runs σ.Dom (target σ) m :=
    ⟨lin,run.holds.subset (fun _ e => tr.tailsub e),fun _ e => run.wide _ (tr.tailsub e),
      chain,fun _ e => run.sound _ (oldg e),run.result⟩
  have live (t) (ht : t ∈ n.G) : t.dst ∈ refs H n.o := by
    have hm := (refs_perm perm n.o).mem_iff.mp (h.basic.live _ ht)
    have ne (v) (hv : v ∈ n.U) : t.dst ≠ v :=
      fun e => run.chain.sep hv (mem_ids.mpr ⟨_,ht,e⟩)
    exact (List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left (ne _ tr.gate.left))).resolve_left
      (ne _ tr.gate.right)
  have qn : q ∉ [x,y,z] := by
    intro he
    have hn (u) (hu : u ∈ n.X.erase q) := (run.lin.inputs.mem_erase_iff.mp hu).1
    simp [Ne.symm (hn _ h.cx),Ne.symm (hn _ h.ly),Ne.symm (hn _ h.swap.ly)] at he
  have qx : q ∈ T := mem_omit.mpr ⟨h.input,qn⟩
  let U := T.erase q
  have pp : T.Perm (q::U) := List.perm_cons_erase qx
  have qi := run.lin.sep h.input tr.left.aux
  have qj := run.lin.sep h.input tr.right.aux
  have qr : q ∈ refs H n.o := by
    have he := (mem_ports.mp ((List.mem_append.mp (h.basic.used _ h.input)).resolve_left h.external)).1
    rw [(refs_perm perm _).mem_iff,refs] at he
    rcases Box.ports tr.one tr.two tr.ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simpa [qi,qj] using he
  have un (t) (ht : t ∈ U) : t ≠ q := ((run.lin.inputs.sublist ts).mem_erase_iff.mp ht).1
  have ux (t) (ht : t ∈ U) : t ∈ n.X.erase q :=
    (List.mem_erase_of_ne (un _ ht)).mpr (ts.subset (List.mem_of_mem_erase ht))
  have len : T.length + 3 = n.X.length := length_omit_sub h.sub h.nd run.lin.inputs
  have ulen : T.length = U.length + 1 := pp.length_eq
  obtain ⟨W,hw⟩ := h.remainder
  have hl := h.index_five
  refine ⟨m,U,W,h.inst,h.below,hr,fun _ e => live _ (oldg e),
    fun _ e => h.opt.different h.varies _ (oldg e),
    ⟨fun e => gd (run.lin.rows _ (old e)),fun e => h.external (old e)⟩,
    ⟨live _ tr.gate.gate,qr⟩,pp.cons _,hw,?_,
    fun _ e => h.tail hw (List.mem_of_mem_erase e) (un _ e),?_,
    h.logic,h.linear,h.value,h.solo,hl,?_,?_⟩
  · have := h.length
    have := nodup_length_le145 _ _ h.inst.normal.chart.nodup h.inst.normal.pivotsSub
    have := h.inst.noAux
    unfold aux145 at this
    intro he
    rw [he,List.length_nil] at ulen
    omega
  · exact nodup_map_on_gen145 a U ((run.lin.inputs.sublist ts).erase _)
      (fun _ e _ f => h.injective (ux _ e) (ux _ f))
  · have := run.input_bound h.basic h.center
    have := h.center_used.1
    have := h.budget
    omega
  have he := h.bad
  have pr : n.R.flatten.length = 6 + K.flatten.length := by
    rw [tr.perm.flatten.length_eq,List.flatten_cons,List.flatten_cons,List.length_append,
      List.length_append,h.short,h.swap.short,← Nat.add_assoc]
  have lr := tr.perm.length_eq
  have lg := perm.length_eq
  have hk := hr.price
  simp only [m,Net.gates,Net.price,List.length_cons] at hk lr lg he ⊢
  omega

#print axioms contract
end Triad
end KnuthNet
