import KnuthConjecture.Network.TwinPrice

set_option autoImplicit false

/-! # Invariance under the common flip -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n m k : Net} {z : Bits} {r : Row} {q i j p : Nat}
    {b : Bool} {g : Box} {e : Nat} {D : Domain} {s : Sig} {l : Net} {s₁ : Row} {α : Int}

/-- Only the degree of the pivot column is needed, before any normalization. -/
theorem Runs.free_inside (h : Runs D s n) (ho : ¬Fixed D s)
    (live : Live n.G n.o) (nd : ∀ r ∈ n.R, r.Nodup) (paid : Solvent n.Y n.R n.P)
    (hi : i ∈ n.X) (di : n.d i = 1) (hr : i ∈ n.R.flatten)
    (free : FreeAt D s n.v (n.X.erase i) i) (hp : p ∈ n.X)
    (off : p ∉ n.R.flatten) (pos : 1 ≤ n.d p) (fix : Fixed D (n.port p)) :
    ∃ m, Runs D s m ∧ m.X ⊆ n.X.erase p ∧ (∀ t ∈ m.X, ∀ x, D x → m.v x t = n.v x t) ∧
      m.price + 5 ≤ n.price := by
  obtain ⟨r,rr,ir⟩ := List.mem_flatten.mp hr
  have ne : p ≠ i := fun e => off (e.symm ▸ hr)
  have pe := List.perm_cons_erase rr
  obtain ⟨w,wy,_,run,degree,perm⟩ := h.promote nd hi di pe ir
  let k := {n with X := w :: n.X.erase i, Y := n.Y.erase w, R := n.R.erase r}
  change Runs D s k at run
  change n.d w = k.d w + 1 at degree
  have ef := free.pivot h rr ir (nd _ rr) run perm (b := w) rfl rfl
  let E x := D x ∧ n.v x w = false
  have rep := ef.select false
  have kp : p ∈ k.X := List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr hp)
  have kw : w ∈ k.X := List.mem_cons_self
  have nw := h.lin.sep hp wy
  have avoid {u} (hu : u ∈ k.R) (pu : p ∈ u) :=
    off (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hu,pu⟩)
  have wide (u) (hu : u ∈ k.R) : 2 ≤ (omitNames [p,w] u).length := by
    have old := List.mem_of_mem_erase (show u ∈ n.R.erase r from hu)
    have := h.wide _ old
    have le := length_omit [p,w] u (by simp [nw])
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      (nd _ old).count,ite_eq_right (avoid hu)] at le
    split at le <;> omega
  obtain ⟨t,f,tr⟩ := (run.restrict (E := E) (fun _ hx => hx.1)).trace_inputs live
    (rep.varies ho) (M := [p,w]) (by simp [List.cons_subset,kp,kw]) (by simp [nw])
    (by
      intro q hq; simp at hq; rcases hq with rfl|rfl
      · exact fix.restrict fun _ e => e.1
      exact ⟨false,fun _ e => e.2⟩) wide
  have old {l} (hl : l ∈ t.X) : l ∈ n.X.erase i ∧ l ≠ p := by
    obtain ⟨hx,hn⟩ := mem_omit.mp (tr.inputs ▸ hl)
    simp at hn
    exact ⟨(List.mem_cons.mp hx).resolve_left hn.2,hn.1⟩
  have small : Represents D E s n.v t.X := by
    intro x hx
    obtain ⟨y,hy,hs,eq⟩ := rep _ hx
    exact ⟨_,hy,hs,fun _ e => eq _ (old e).1⟩
  obtain ⟨m,hm,mx,mv,fee⟩ := small.lift tr.run rfl tr.val
  refine ⟨_,hm,fun _ e => (List.mem_erase_of_ne (old (mx ▸ e)).2).mpr
    (List.mem_of_mem_erase (old (mx ▸ e)).1),mv,?_⟩
  have dp : k.d p = n.d p := by
    have hn : p ∉ k.R.flatten := fun e => by
      obtain ⟨_,hu,pu⟩ := List.mem_flatten.mp e;exact avoid hu pu
    rw [k.degree (List.mem_append_left _ kp),n.degree (List.mem_append_left _ hp),
      List.count_eq_zero.mpr hn,List.count_eq_zero.mpr off]
  have drop : k.price + 1 ≤ n.price := by
    have := h.wide _ rr
    have := List.length_pos_of_mem hi
    have hn := h.gates
    have hk : k.gates + 2 * (n.R.erase r).length = (n.R.erase r).flatten.length + n.G.length := run.gates
    rw [pe.flatten.length_eq,pe.length_eq,List.flatten_cons,List.length_append,List.length_cons] at hn
    rw [Net.price,Net.price,show k.X = w::n.X.erase i from rfl,List.length_cons,List.length_erase_of_mem hi]
    omega
  have := show 2 ≤ n.d w from paid _ wy
  have pr := tr.price
  simp at pr
  rw [Net.price,mx,fee,← Net.price]
  omega

/-! ## A longer private operand leaves no row reading the pair -/

theorem Opposite.symm : Opposite σ a i j = Opposite σ a j i := by
  funext x; simp [Opposite,ne_comm]

theorem OppositePrice.symm (h : OppositePrice σ n a i j) : OppositePrice σ n a j i := by
  unfold OppositePrice
  rw [Opposite.symm]
  exact h

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem reverse_tail : PairTail σ n a q j i r p g e s₁ k :=
  ⟨h.reverse,h.run,h.value',h.inputs,h.rows,
    h.partition,h.prog,h.output,h.fee⟩

theorem ki : i ∈ k.X := by rw [h.inputs];exact List.mem_cons_of_mem _ h.left_kept
theorem kj : j ∈ k.X := h.reverse_tail.ki
theorem kg : g.dst ∈ k.X := by rw [h.inputs];simp

theorem aux_paid : Solvent k.Y k.R k.P := by
  intro w wy
  have wk := h.run.lin.square.det.mem wy
  obtain ⟨s,hs,ws⟩ := List.mem_flatten.mp wk
  have wu := h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase (h.rows hs),ws⟩)
  have wq : w ≠ q := fun he => h.exit.outside (List.mem_flatten.mpr ⟨_,h.rows hs,he ▸ ws⟩)
  have we : w ≠ e := by
    rintro rfl
    rcases h.mate with ⟨_,ex,de⟩|⟨pe,_⟩
    · exact (Net.private_reader ex de h.first.gate h.other).1
        (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase (h.rows hs),ws⟩)
    have single := pe.single
    rw [h.partition.count_eq,List.count_append,List.count_append] at single
    have := List.count_pos_iff.mpr wk
    have := List.count_pos_iff.mpr pe.mem
    omega
  have hy : w ∈ n.Y := (List.mem_append.mp wu).resolve_left (fun wx =>
    h.run.lin.out wy (by rw [h.inputs];exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne we).mpr wx)))
  have wr : w ∉ r := by
    simp [h.row.mem_iff,wq,Ne.symm (h.fit.run.lin.sep h.left hy),Ne.symm (h.fit.run.lin.sep h.right hy)]
  have he : n.d w = k.d w + s₁.count w := by
    rw [n.degree wu,k.degree (List.mem_append_right _ wy),h.prog,h.output,h.partition.count_eq,
      List.count_append,List.count_append,List.count_eq_zero.mpr wr,
      (refs_perm (List.perm_cons_erase h.first.gate) n.o).count_eq,refs]
    rcases Box.inputs h.arg h.other h.apart with ⟨a,b⟩|⟨a,b⟩ <;>
      simp [a,b,wq.symm,we.symm] <;> omega
  change 2 ≤ k.d w
  have := show 2 ≤ n.d w from h.basic.normal.paid _ hy
  by_cases mem : w ∈ s₁
  · rcases h.mate with ⟨eq,_⟩|⟨pe,_⟩
    · simp [eq] at mem
    have := pe.branch h.toMainCase hy we.symm mem
    rw [count_once (h.basic.normal.distinct _ pe.row) mem] at he
    omega
  rw [List.count_eq_zero.mpr mem] at he
  omega

theorem wide_inside (bound : OppositePrice σ n a i j) (len : 4 ≤ s₁.length) :
    i ∉ k.R.flatten := by
  intro row
  have hi : 0 < k.d i := List.count_pos_iff.mpr (List.mem_append_left _ row)
  have := h.positive
  have := h.cost_all bound
  have di : k.d i = 1 := by omega
  have unused : j ∉ k.L := List.count_eq_zero.mp (show k.d j = 0 by omega)
  let m := {k with X := k.X.erase j}
  have run : Runs (Opposite σ a i j) (target σ) m :=
    (h.run.erase_input h.kj unused).restrict (fun _ hx => hx.1)
  have nd (s) (hs : s ∈ m.R) := h.basic.normal.distinct _ (List.mem_of_mem_erase (h.rows hs))
  have eq {w} (hw : w ∈ m.U) : m.d w = k.d w := by
    have old : w ∈ k.U := (List.erase_sublist.append_right _).subset hw
    rw [m.degree hw,k.degree old]
  have paid : Solvent m.Y m.R m.P := fun w hw => show 2 ≤ m.d w from
    (eq (List.mem_append_right _ hw)).symm ▸ (show 2 ≤ k.d w from h.aux_paid _ hw)
  have mi : i ∈ m.X := (List.mem_erase_of_ne h.ne).mpr h.ki
  have mg : g.dst ∈ m.X := (List.mem_erase_of_ne
    (h.fresh (List.mem_append_left _ h.right)).symm).mpr h.kg
  have off : g.dst ∉ m.R.flatten := by
    intro hy
    obtain ⟨_,hs,hh⟩ := List.mem_flatten.mp hy
    exact h.row_free hs hh
  have val : m.v = n.v := h.value'
  have fix : Fixed (Opposite σ a i j) (m.port g.dst) := by rw [Net.port,val];exact h.shut
  obtain ⟨z,hf⟩ := h.twins
  have free : FreeAt (Opposite σ a i j) (target σ) m.v (m.X.erase i) i := by
    rw [val]
    intro x hx
    refine ⟨_,(hf.turns _ hx).1,(hf.turns _ hx).2,?_,(hf.moves _ hx.1).1⟩
    intro l hl
    obtain ⟨li,hl⟩ := run.lin.inputs.mem_erase_iff.mp hl
    obtain ⟨lj,hl⟩ := h.run.lin.inputs.mem_erase_iff.mp (show l ∈ k.X.erase j from hl)
    rw [h.inputs] at hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact h.shut.eq hx (hf.turns _ hx).1
    exact hf.other _ (List.mem_of_mem_erase hl) li lj _ hx.1
  obtain ⟨t,rt,sub,mv,fee⟩ := run.free_inside h.opp_varies h.ext_live nd paid mi
    ((eq (List.mem_append_left _ mi)).trans di) row free mg off
    (by rw [eq (List.mem_append_left _ mg)];exact h.positive) fix
  have cost := bound t rt (by
    intro l hl
    obtain ⟨ne,hl⟩ := run.lin.inputs.mem_erase_iff.mp (sub hl)
    have := List.mem_of_mem_erase (show l ∈ k.X.erase j from hl)
    rw [h.inputs] at this
    exact List.mem_of_mem_erase ((List.mem_cons.mp this).resolve_left ne)) (by rw [← val];exact mv)
  have := h.fee
  have := List.length_pos_of_mem h.kj
  simp only [Net.price,m,List.length_erase_of_mem h.kj] at *
  change t.gates + t.X.length + 5 ≤ k.gates + _ at fee
  omega

end PairTail

/-! ## The other input of the AND is invariant under the common flip -/

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem stationary (bound : OppositePrice σ n a i j) (hf : TwinFlip σ n a i j z) :
    Steady σ n z e := by
  rcases h.mate with ⟨_,he,_⟩|⟨pe,sm⟩
  · exact hf.other _ he (h.fit.run.lin.inputs.mem_erase_iff.mp h.left_kept).1.symm
      (h.fit.run.lin.inputs.mem_erase_iff.mp h.reverse_tail.left_kept).1.symm
  have := h.basic.normal.wide _ pe.row
  by_cases len : s₁.length = 3
  · rcases h.mate_pair pe sm len with ⟨u,w,p',c⟩|⟨I,J,cy,hi,hj⟩
    · have off {v} (hs : v ∈ s₁) (hx : v ∈ n.X) : z (a v) = false := by
        have inj {t} := h.reads.injective (j := t) h.opt (nonconstant h.inst (by have := h.big;omega)) hx
        exact hf.rest _ (h.read_real (List.mem_map_of_mem hx))
          (fun eq => h.disjoint (inj h.left eq ▸ hs))
          (fun eq => h.reverse.disjoint (inj h.right eq ▸ hs))
      intro x hx
      apply c.value.agree hx (dom_translate hx hf.shift)
      simp [xor11,xorDir,off c.ir c.left,off c.reverse.ir c.right]
    exact cy.pair_steady hi hj h.ne hf.shift hf.left hf.right hf.rest
  have hw : 4 ≤ s₁.length := by omega
  obtain ⟨I,J,hs⟩ := h.fit.run.support pe.aux
  have perm := ((hs.without_end h.exit h.apart).flatten.symm.trans h.partition)
  have miss {u} (ns : u ∉ s₁) (nk : u ∉ k.R.flatten) : u ∉ I.flatten := by
    have eq := perm.count_eq (a := u)
    simp only [List.flatten_cons,List.flatten_append,List.count_append,
      List.count_eq_zero.mpr ns,List.count_eq_zero.mpr nk] at eq
    exact List.count_eq_zero.mp (by omega)
  have ni := miss h.disjoint (h.wide_inside bound hw)
  have nj := miss h.reverse.disjoint (h.reverse_tail.wide_inside bound.symm hw)
  intro x hx
  apply (h.fit.run.lin.isolate h.fit.run.holds pe.aux hs.perm hs.iso).agree hx
    (dom_translate hx hf.shift)
  apply par_congr
  intro u hu
  obtain ⟨ui,ux⟩ := places.mem.mp hu
  exact hf.other _ ux (fun he => ni (he ▸ ui)) (fun he => nj (he ▸ ui)) _ hx

end PairTail

end KnuthNet
