import KnuthConjecture.Network.SumChoice

set_option autoImplicit false

/-! # A private primary at a conjunction reading a comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {c : Nat} {s : Row} {T : Box}

theorem Runs.pin {D : Domain} {u : Sig} (h : Runs D u n) (hi : c ∈ n.X) (hd : n.d c = 1)
    (hg : g ∈ n.G) (ha : g.conj = true) (hc : g.reads c) (hf : Fixed D (n.port g.dst)) :
    Runs D u (n.freeze c c) := by
  obtain ⟨nr,sole⟩ := Net.private_reader hi hd hg hc
  have eq (t) (ht : t ≠ c) : wire (n.freeze c c).v t = n.port t := n.freeze_eq ht ht
  refine ⟨h.lin,?_,h.wide,h.chain,?_,?_⟩
  · intro s hs
    have same : par (n.freeze c c).v s = par n.v s := funext fun v =>
      par_congr (fun t ht => congrFun (eq _ fun e => nr (List.mem_flatten.mpr ⟨_,hs,e ▸ ht⟩)) v)
    rw [same]
    exact h.holds _ hs
  · intro t ht
    have ne : t.dst ≠ c := fun e => h.chain.sep (List.mem_append_left _ hi) (mem_ids.mpr ⟨_,ht,e⟩)
    rw [Box.ok,eq _ ne]
    by_cases hr : t.reads c
    · have he := sole.only t ht hr
      subst t
      simp only [Op,ha,ite_true]
      refine ⟨false,false,hf.same ⟨false,fun v _ => ?_⟩⟩
      rcases hc with e | e <;> simp [Net.freeze,wire,← e]
    rw [eq _ (Ne.symm (not_or.mp hr).1),eq _ (Ne.symm (not_or.mp hr).2)]
    exact h.sound _ ht
  change Same D u (wire (n.freeze c c).v n.o)
  rw [eq _ sole.out.symm]
  exact h.result

structure SumPartner (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (b : Bool) (g : Box) (c : Nat) : Prop
    extends OpenSum σ n a q i j r p b where
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  input : c ∈ n.X
  partner : g.reads c

namespace SumPartner
variable (h : SumPartner σ n a q i j r p b g c)
include h

theorem flip_pair : SumPartner σ n a q j i r p b g c :=
  ⟨h.swap,h.gate,h.conj,h.arg,h.input,h.partner⟩

theorem once : n.d c = 1 :=
  (h.ports h.balanced g h.gate h.conj c h.input h.partner).1

theorem no_row : c ∉ n.R.flatten :=
  (Net.private_reader h.input h.once h.gate h.partner).1

theorem ci : c ≠ i := fun e => h.no_row (List.mem_flatten.mpr ⟨_,h.turn.row,e.symm ▸ h.ir⟩)
theorem cj : c ≠ j := h.flip_pair.ci
theorem cq : c ≠ q := h.fit.run.lin.sep h.input h.turn.aux

theorem fixed : Fixed (Opp σ (a i) (a j) b) (n.port g.dst) := h.blocks g h.gate h.conj h.arg

theorem budget : n.d i + n.d j = 3 ∧ (refs n.G n.o).count g.dst = 1 := by
  obtain ⟨ρ,hr⟩ := h.rest false
  let m := (n.turn q r).freeze c c
  have sub (v) (e : ρ.Dom v) : Opp σ (a i) (a j) b v := ⟨hr.sub _ e,hr.side _ e⟩
  have run := (h.fit.run.restrict hr.sub).target (Same.of_eq (fun _ e => hr.answer _ (hr.sub _ e) (hr.side _ e)))
  have run' : Runs ρ.Dom (target ρ) m := (show PivotRow (n.freeze c c) q r from
    ⟨h.turn.aux,h.turn.row,h.turn.minor⟩).run (run.pin h.input h.once h.gate h.conj h.partner (h.fixed.restrict sub))
  have nc := nonconstant hr.clean (by have := h.big;have := hr.price;omega)
  have cq := h.cq
  have ci := h.ci
  have cj := h.cj
  have qi := Ne.symm (h.fit.run.lin.sep h.left h.turn.aux)
  have qj := Ne.symm (h.fit.run.lin.sep h.right h.turn.aux)
  have nd : [c,q,i,j].Nodup := by simp [cq,ci,cj,qi,qj,h.ne]
  have hw (s) (e : s ∈ m.R) : 2 ≤ (omitNames [c,q,i,j] s).length := by
    have ne : c ∉ s := fun hm => h.no_row (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase e,hm⟩)
    have he : omitNames [c,q,i,j] s = omitNames [q,i,j] s :=
      List.filter_congr (fun t ht => by simp [show t ≠ c from fun e => ne (e ▸ ht)])
    rw [he]
    exact h.width _ (fun _ e => e) _ e
  have fixed (t) (ht : t ∈ [c,q,i,j]) : Fixed ρ.Dom (m.port t) := by
    have fi : Fixed ρ.Dom (n.port i) :=
      ((h.reads _ h.left).2.restrict hr.sub).fixed ⟨false,fun _ e => ((hr.dom _).mp e).2.2⟩
    have fq := h.fixed_q.restrict sub
    have same : Same ρ.Dom (n.port i) (n.port j) := (h.signal.restrict hr.sub).symm.fixed fq
    have fj := same.symm.fixed fi
    change Fixed ρ.Dom (((n.turn q r).freeze c c).port t)
    simp at ht
    rcases ht with e | e | e | e <;> subst t
    · exact ⟨false,fun _ _ => by simp [Net.port,Net.freeze,wire]⟩
    · rw [Net.freeze_eq _ cq.symm cq.symm];exact fq
    · rw [Net.freeze_eq _ ci.symm ci.symm];exact fi
    rw [Net.freeze_eq _ cj.symm cj.symm];exact fj
  obtain ⟨l,f,tr⟩ := run'.trace_inputs h.basic.live nc
    (by simp [m,Net.freeze,Net.turn,h.left,h.right,h.input]) nd fixed hw
  have fit : Fit ρ l := by
    refine ⟨inst11_of_inst37 hr.clean,tr.run,?_⟩
    intro t ht
    rw [tr.inputs] at ht
    obtain ⟨tx,tn⟩ := mem_omit.mp ht
    simp at tn
    have orig := (List.mem_cons.mp tx).resolve_left tn.2.1
    have inj {s} (hs : s ∈ n.X) := h.reads.injective h.opt
      (nonconstant h.inst (by have := h.big;omega)) orig hs
    have mem : a t ∈ ρ.Re := by
      have := hr.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem orig))
      simpa [mt (inj h.left) tn.2.2.1,mt (inj h.right) tn.2.2.2] using this
    refine atom_iff.mpr (.inr ⟨_,hr.clean.normal.realSub _ mem,?_⟩)
    change Same ρ.Dom (l.port t) _
    rw [Net.port,tr.val]
    change Same ρ.Dom (((n.turn q r).freeze c c).port t) _
    rw [Net.freeze_eq _ tn.1 tn.1]
    exact (h.reads _ orig).2.restrict hr.sub
  have fee := tr.price
  change l.price + 4 + ([c,q,i,j].map (n.turn q r).d).sum + bonus f n.G n.o ≤ (n.turn q r).price at fee
  have dc : (n.turn q r).d c = 1 := by
    have e := h.once
    rwa [h.turn.count (List.mem_append_left _ h.input),List.count_eq_zero.mpr
      (fun he => h.no_row (List.mem_flatten.mpr ⟨_,h.turn.row,he⟩)),Nat.zero_add] at e
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    h.turn_price,h.twice,dc] at fee
  have := (h.cost hr fit).1
  have := h.turn.one h.basic i (List.mem_append_left _ h.left) h.ir
  have := h.turn.one h.basic j (List.mem_append_left _ h.right) h.jr
  have := h.repeat_one
  have := h.degrees h.left
  have := h.degrees h.right
  have hi : g.dst ∈ ids n.G := mem_ids.mpr ⟨_,h.gate,rfl⟩
  have fg : f g.dst = none := by
    apply tr.force g h.gate (h.arg.marked ((tr.marks _ (List.mem_append_left _ List.mem_cons_self)).mpr (by simp)))
    change Fixed ρ.Dom (((n.turn q r).freeze c c).port g.dst)
    have ne : g.dst ≠ c := fun e => h.fit.run.chain.sep (List.mem_append_left _ h.input) (e ▸ hi)
    rw [Net.freeze_eq _ ne ne]
    exact h.fixed.restrict sub
  have hx : (refs n.G n.o).count g.dst ≤ 1 + extra f n.G n.o :=
    excess_at (List.mem_filter.mpr ⟨hi,by simp [fg]⟩)
  have := List.count_pos_iff.mpr (h.basic.live _ h.gate)
  unfold bonus at fee
  omega

end SumPartner

#print axioms SumPartner.budget
end KnuthNet
