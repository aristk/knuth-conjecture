import KnuthConjecture.Network.PrivateTail

set_option autoImplicit false

/-! # No triangle can come from blocking an AND at a repeated primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {q p i j u : Nat}
  {g t : Box} {f : Wiring} {b : Bool} {W : List Nat}

namespace RepeatedAnd

variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem exterior (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (hw : Quartet σ W u (a i) (a j) (a q))
    {l} (hl : l ∈ n.X) (ni : l ≠ i) (nj : l ≠ j) : a l ∈ W := by
  have hn := h.unread pr hm
  have inj {w} (hw : w ∈ n.X) := h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) hl hw
  have mem := hw.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hl))
  simp only [List.mem_cons] at mem
  exact ((mem.resolve_left (fun e => hn (List.mem_map.mpr ⟨_,hl,e⟩))).resolve_left
    (fun e => ni (inj (old pr hm.left).1 e))).resolve_left (fun e => nj (inj (old pr hm.right).1 e))

theorem sample (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (hw : Quartet σ W u (a i) (a j) (a q)) (hs : NegativeSection σ ρ W (a i) (a j) (a q))
    (ht : t ∈ n.G) (hr : t.reads g.dst) (hj : t.reads j) (dj : n.d j = 1) :
    ∃ v, let l := {n with v := v}
         Runs ρ.Dom (target ρ) l ∧ Fixed ρ.Dom (l.port t.dst) ∧
         Same ρ.Dom (l.port i) (l.port q) ∧
         ∀ r ∈ n.X, r ≠ i → r ≠ j → Same ρ.Dom (l.port r) (coord (a r)) := by
  have mem := (old pr hm.right).1
  have ne : g.dst ≠ j := fun e => h.fit.run.chain.sep (List.mem_append_left _ mem)
    (mem_ids.mpr ⟨_,h.gate,e⟩)
  obtain ⟨c,hc⟩ := h.fit.run.select_gate mem dj ht hj hr ne
  let ok (x y : Bits) := σ.Dom y ∧ target ρ x = target σ y ∧
    (∀ l ∈ W, y l = x l) ∧ signBit σ y (a i) = signBit σ y (a q)
  have ex (x) : ∃ y, ρ.Dom x → ok x y ∧ n.v y t.dst = c := by
    by_cases hx : ρ.Dom x
    · obtain ⟨y,hy,vy,ey,iy,jy⟩ := hs.choose x hx false
      obtain ⟨z,hz,vz,ez,iz,jz⟩ := hs.choose x hx true
      have diff : n.v y j ≠ n.v z j := fun e => Bool.false_ne_true
        (jy.symm.trans (((h.reads j mem).2.symm.agree hy hz e).trans jz))
      have same (r) (hr : r ∈ n.X) (hn : r ≠ j) : n.v y r = n.v z r := by
        apply (h.reads r hr).2.agree hy hz
        by_cases eq : r = i
        · subst r
          apply (signBit_eq σ _).mp
          rw [iy,iz]
          exact (signBit_eq σ _).mpr ((ey _ hw.main).trans (ez _ hw.main).symm)
        have hh := h.exterior pr hm hw hr eq hn
        exact (ey _ hh).trans (ez _ hh).symm
      rcases hc y z hy hz diff same with e | e
      · exact ⟨_,fun _ => ⟨⟨hy,vy,ey,iy⟩,e⟩⟩
      exact ⟨_,fun _ => ⟨⟨hz,vz,ez,iz⟩,e⟩⟩
    exact ⟨x,fun h => (hx h).elim⟩
  let e x := Classical.choose (ex x)
  have he (x) (hx : ρ.Dom x) : ok x (e x) ∧ n.v (e x) t.dst = c := Classical.choose_spec (ex x) hx
  have sub (x) (hx : ρ.Dom x) := (he x hx).1.1
  refine ⟨n.v ∘ e,h.fit.run.sample e sub (fun x hx => (he x hx).1.2.1),
    ⟨c,fun x hx => (he x hx).2⟩,?_,?_⟩
  · apply ((h.reads i (old pr hm.left).1).2.sample sub).trans
    apply Same.trans _ ((h.prim.same.sample sub).symm)
    refine ⟨xor (σ.sign (a i)) (σ.sign (a q)),fun x hx => ?_⟩
    have eq (s t u v : Bool) : xor s u = xor t v → xor u v = xor s t := by decide +revert
    exact eq _ _ _ _ (he x hx).1.2.2.2
  intro r hm' hi hj
  exact ((h.reads r hm').2.sample sub).trans (Same.of_eq (fun x hx =>
    (he x hx).1.2.2.1 _ (h.exterior pr hm hw hm' hi hj)))

theorem triangle (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (packed : Packed n) (hl : PairRow n q i) (hr : Meets n g.dst j) : False := by
  obtain ⟨hi,qi⟩ := old pr hm.left
  obtain ⟨hj,qj⟩ := old pr hm.right
  have ij : i ≠ j := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  have neg := h.exact.negative hm.direct hi (.inl hl)
  obtain ⟨W,hw⟩ := h.face.quartet h.prim.real hm.direct
  have hp := h.big
  obtain ⟨ρ,hs⟩ := hw.cancel (by omega) h.unbalanced neg
  have dj := h.private_second pr hm packed hl
  obtain ⟨t,ht,hr,hj'⟩ := hr
  obtain ⟨v,run,fix,same,read⟩ := h.sample pr hm hw hs ht hr hj' dj
  have := hs.price
  have := hs.rank
  have nc := nonconstant hs.clean (by omega)
  obtain ⟨l,hl',lx,lv,lr,lp⟩ := run.remove_tail h.basic.live nc hj dj h.gate
    (Nat.le_of_eq h.single) ht hj' hr fix
  change l.X = n.X.erase j at lx
  change l.price + 4 ≤ n.price at lp
  change l.R = n.R at lr
  change l.v = v at lv
  have qx : q ∈ l.X := by rw [lx]; exact (List.mem_erase_of_ne qj).mpr h.prim.input
  have ix : i ∈ l.X := by rw [lx]; exact (List.mem_erase_of_ne ij).mpr hi
  obtain ⟨d,hd,dx,dv,dp,no⟩ := hl'.identify qx ix qi (by rw [Net.port,Net.port,lv]; exact same) nc
  have reads : Reads ρ d a := by
    intro w hw'
    rw [dx,lx] at hw'
    obtain ⟨ni,hw'⟩ := (List.Nodup.mem_erase_iff (h.fit.run.lin.inputs.erase j)).mp hw'
    obtain ⟨nj,hw'⟩ := (List.Nodup.mem_erase_iff h.fit.run.lin.inputs).mp hw'
    refine ⟨hs.clean.normal.realSub _ (by rw [hs.real]; exact h.exterior pr hm hw hw' ni nj),?_⟩
    rw [Net.port,dv,lv]
    exact read _ hw' ni nj
  apply no _ ((reads.fit (inst11_of_inst37 hs.clean) hd).opt_of_low nc ?_) (.inl ?_)
  · intro l' hfit
    have := h.below.sharp _ hs.clean (by omega) (by omega) hs.free hs.unbalanced _ hfit
    have := h.price
    omega
  change PairRow l q i
  rwa [PairRow,lr]

theorem free_after (packed : Packed n) : TriangleFree τ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,hr⟩ := exists_triple h.cut.clean hn
  obtain ⟨_,_,_,pr⟩ := h.project
  obtain ⟨_,_,_,hm,_⟩ := h.ports_after pr _ (hr.real _ List.mem_cons_self) hr.not_isolated
  obtain ⟨_,_,hm',hl,hr⟩ := h.ordered pr hm packed
  exact h.triangle pr hm' packed hl hr

theorem balanced_after (packed : Packed n) : Balanced τ :=
  h.aligned.balanced h.cut.clean (h.free_after packed)

end RepeatedAnd

#print axioms RepeatedAnd.balanced_after

end KnuthNet
