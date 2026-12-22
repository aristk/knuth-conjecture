import KnuthConjecture.Network.CollisionBalance

set_option autoImplicit false

/-! # Exact accounting at the blocking phase of an auxiliary port -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}


variable {f : Wiring} {g : Box}

namespace AuxFace
variable (h : AuxFace σ n a q t p)
include h

theorem full_at (hn : ¬Colliding σ n q) (hb : 6 ≤ cost11 σ t p b) :
    cost11 σ t p b = 6 ∧ FullFace σ (cut11 σ t p b) t b := by
  let τ := cut11 σ t p b
  have ht := (h.sub b).inst
  have incl : τ.S ⊆ τ.Re := by
    intro k hk
    apply Classical.byContradiction
    intro ne
    have old := ((mem_nz145 (sect145 σ t p b) _).mp ((mem_reps145 _ _).mp hk).1).1
    have hz := (mem_cancel_iff h.inst h.pivot).mpr ⟨hk,ne⟩
    obtain ⟨_,pr,_⟩ := PairAt.of_cancel h.inst h.odd hz (real_of_mem h.inst old)
      (colEq_refl145 _ _ _)
    exact hn (h.colliding pr)
  have no : aux145 τ = 0 := Nat.sub_eq_zero_of_le (nodup_length_le145 _ _ ht.pre.Snodup incl)
  have sub : τ.Re ⊆ σ.Re := by
    intro k hk
    exact real_of_mem h.inst ((mem_nz145 (sect145 σ t p b) _).mp
      ((mem_reps145 _ _).mp (ht.pre.realSub _ hk)).1).1
  have hc : cost11 σ t p b = 6 := by
    have : τ.Re.length ≤ σ.Re.length := nodup_length_le145 _ _ ht.pre.Renodup sub
    have hd : τ.Fp.length + 1 = σ.Fp.length := h.rank b
    change 6 ≤ phi11 σ - phi11 τ at hb
    change phi11 σ - phi11 τ = 6
    rw [phi11,phi11,h.inst.noAux,no] at hb ⊢
    omega
  have large := h.big
  have clean := inst37_of_inst11 ht (ht.accepts (by unfold cost11 at hc;omega)) no
  exact ⟨hc,FullFace.cut h.inst h.free h.linear h.pivot h.odd clean hc⟩

theorem trace (pv : PivotRow n q r) (hc : cost11 σ t p b ≤ 6) :
    let τ := cut11 σ t p b
    ∃ m f, InputTrace τ.Dom (target τ) (n.dropPivot q r) m [q] f ∧ Fit τ m ∧
      m.X = omitNames (n.soleInputs r) n.X ∧ m.price + saving n q r + bonus f n.G n.o ≤ n.price := by
  intro τ
  have ht := h.fit.sub (h.sub b)
  have := h.big
  unfold cost11 at hc
  obtain ⟨m,f,tr⟩ := (pv.drop ht.run).trace_inputs h.basic.live (varies_large ht.inst (by omega))
    (M := [q]) (by simp [Net.dropPivot]) (by simp) (by simpa [Net.dropPivot,Net.turn,Net.port] using h.fixed b)
    (fun s he => (single_width h.basic q _ (List.mem_of_mem_erase he)).1)
  have hx : m.X = omitNames (n.soleInputs r) n.X := by
    rw [tr.inputs]
    change omitNames [q] (q :: _) = _
    simp only [omitNames,List.filter_cons,List.contains_cons,beq_self_eq_true,
      Bool.true_or,Bool.not_true,ite_false,Bool.false_eq_true]
    exact List.filter_eq_self.mpr fun k hk => by
      simp [show k ≠ q from h.opt.run.lin.sep (List.mem_filter.mp hk).1 h.aux]
  refine ⟨m,f,tr,⟨ht.inst,tr.run,?_⟩,hx,?_⟩
  · rw [hx,tr.val]
    exact ht.atoms.subset (fun _ e => (mem_omit.mp e).1)
  have he := tr.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] at he
  change m.price + 1 + (n.dropPivot q r).d q + bonus f n.G n.o ≤ (n.dropPivot q r).price at he
  have := pv.dropped_price h.opt.run h.basic
  omega

theorem block_price (pv : PivotRow n q r) (hg : g ∈ n.G) (gq : g.reads q)
    (hb : Fixed (cut11 σ t p b).Dom (n.port g.dst)) (hc : cost11 σ t p b ≤ 6) :
    saving n q r < cost11 σ t p b := by
  obtain ⟨m,f,tr,fit,_,fee⟩ := h.trace pv hc
  have hd := h.opt.different (nonconstant h.inst (by have := h.big;omega))
  have ne : bonus f n.G n.o ≠ 0 := fun hz =>
    tr.no_fix (pv.drop h.fit.run).chain (fun k hk ea eb => hd _ hk
      ((List.mem_singleton.mp ea).trans (List.mem_singleton.mp eb).symm)) hz
      (List.mem_append_left _ List.mem_cons_self) hg gq List.mem_cons_self hb
  have := h.price
  have := h.big
  have := h.rank b
  unfold cost11 at hc ⊢
  have := h.lowerIH.large fit (by omega) (by omega)
  omega

theorem blocked (pv : PivotRow n q r) (hw : 4 ≤ saving n q r)
    (hg : g ∈ n.G) (gq : g.reads q) (hb : Fixed (cut11 σ t p b).Dom (n.port g.dst))
    (hn : ¬Colliding σ n q) : cost11 σ t p b = 6 ∧ FullFace σ (cut11 σ t p b) t b := by
  apply h.full_at hn
  apply Int.le_of_not_gt
  intro low
  have := h.block_price pv hg gq hb (by omega)
  have := cost_even11 σ t p b
  omega

end AuxFace
end KnuthNet
