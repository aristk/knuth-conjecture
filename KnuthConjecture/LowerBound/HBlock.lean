import KnuthConjecture.LowerBound.Prefer
import KnuthConjecture.LowerBound.Private

set_option autoImplicit false
open X11

theorem Min11.blockShared11 {σ : State145} (h : Min11 σ) {g m y : Nat}
    (hg : LinGate11 σ.c g) (hm : m < σ.c.length) (gy : g < y)
    (hb : 2 ≤ ports145 σ.c (.gate g)) (hy : 2 ≤ ports145 σ.c (.gate y))
    (bb c : Bool)
    (block : (σ.c[m].lhs = .gate g ∧ σ.c[m].rhs = .gate y ∧
        ∀ v, evalGate σ.c[m].fn bb v = c) ∨
      (σ.c[m].rhs = .gate g ∧ σ.c[m].lhs = .gate y ∧
        ∀ v, evalGate σ.c[m].fn v bb = c)) : False := by
  have gl := hg.xor.choose
  have nf : ¬ Fixed σ (gv11 σ.c g) := fun ⟨a,ha⟩ => h.nonconstant gl a ha
  obtain ⟨r,hr,er⟩ : ∃ r, σ.Dom r ∧ gv11 σ.c g r = bb := by
    apply Classical.byContradiction
    intro no
    apply nf
    refine ⟨!bb,fun v hv => ?_⟩
    have ne : gv11 σ.c g v ≠ bb := fun e => no ⟨v,hv,e⟩
    cases bb <;> cases e : gv11 σ.c g v <;> simp_all
  obtain ⟨x,u,E,L,n,m',flow,hs,he,hx,hu,_,_,hl,len,⟨T,D,tail,p,inside⟩,hw⟩ :=
    coneX h hg hb false (by simp)
  obtain ⟨τ,d,⟨ht,hf,j,hj,hc,hd⟩,le,pref⟩ :=
    rootChoice h.inst hr nf (allChoose n) flow.peel hs he hx hu
  have hz := hf _ (.head _)
  have dim : τ.Fp.length < σ.Fp.length := by
    rcases ht.dim with rfl | e
    · exact (nf hz).elim
    · exact e
  have bonus (tight : d = 3) : Bonus σ τ D := by
    by_cases fy : Fixed τ (gv11 σ.c y)
    · have yl := h.not_last11 (g := y) (by omega)
      exact ⟨y,inside y gy (by omega),by omega,fy,.inl hy⟩
    have wf := WFFrom_get 0 σ.c h.inst.pre.wf m hm
    have gm : g < m := by
      rcases block with ⟨e,_,_⟩ | ⟨e,_,_⟩
      · simpa [e,wireRefOk] using wf.1
      · simpa [e,wireRefOk] using wf.2
    refine ⟨m,inside m gm hm,hm,⟨c,?_⟩,.inr ?_⟩
    · intro v hv
      have fix := (pref tight v hv).trans er
      rw [gv_eval11 h.inst.pre.wf hm]
      rcases block with ⟨e,_,a⟩ | ⟨e,_,a⟩ <;> rw [e,wv_gate11,fix,a]
    · rcases block with ⟨_,e,_⟩ | ⟨_,e,_⟩
      · exact .inr (by rw [e]; exact fy)
      · exact .inl (by rw [e]; exact fy)
  have fl : ∀ v ∈ vals L, Fixed τ v := by
    intro v hv
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hv
    exact fixedRP ht hz (hl _ mem)
  rw [List.map_append] at p
  change T.Perm (vals L ++ vals E) at p
  have sp : Supply τ T j := hc.copy (fun v hv =>
    (List.mem_append.mp (p.mem_iff.mp hv)).imp (fl v) (fun e => ⟨v,e,phaseId _ _⟩))
  obtain ⟨k,hk,net⟩ := sp
  apply compileX h ht dim net tail (if d = 3 then 1 else 0) (by split <;> omega)
    (by split
        · exact fun _ => bonus (by assumption)
        · simp)
  have eq : mass τ T = mass τ (vals L) + mass τ (vals E) := by
    unfold mass
    rw [(p.map (wt τ)).sum_nat,List.map_append,List.sum_append]
  rw [eq,massZero fl,p.length_eq,List.length_append,show (vals L).length = L.length from
    List.length_map _]
  split <;> omega

theorem hBlock11 : HBlock11 := by
  constructor
  intro σ h g m y gd bb c hg get gy hy block
  obtain ⟨hm,rfl⟩ := List.getElem?_eq_some_iff.mp get
  by_cases hb : 2 ≤ ports145 σ.c (.gate g)
  · exact (h.blockShared11 hg hm gy hb hy bb c block).elim
  obtain ⟨i,hi,eq⟩ := h.double11
  exact h.paid_input11 hi g 2 (by omega)

/-- Case 8 with either factor supplied. If both qualify, use the earlier one. -/
theorem Min11.case8Closed {σ : State145} (h : Min11 σ) {m g : Nat}
    (hm : m < σ.c.length)
    (first : ∀ j (hj : j < σ.c.length), j < m → ∃ a, σ.c[j].fn = GateFn.xorLike a)
    (a b c : Bool) (fn : σ.c[m].fn = GateFn.andLike a b c)
    (read : σ.c[m].lhs = .gate g ∨ σ.c[m].rhs = .gate g)
    (ports : 2 ≤ ports145 σ.c (.gate g)) : False := by
  obtain ⟨j,⟨hj,hp⟩,minimal⟩ := exists_firstConst145
    (fun j => (σ.c[m].lhs = .gate j ∨ σ.c[m].rhs = .gate j) ∧
      2 ≤ ports145 σ.c (.gate j)) ⟨g,read,ports⟩
  have early (y) (hy : σ.c[m].lhs = .gate y ∨ σ.c[m].rhs = .gate y)
      (py : ports145 σ.c (.gate y) = 2) : j ≤ y :=
    Nat.le_of_not_gt (fun lt => minimal y lt ⟨hy,by omega⟩)
  rcases hj with e | e
  · exact h.case8 hBlock11 hm first a b c fn _ (.inl ⟨e,rfl⟩) hp early
  · exact h.case8 hBlock11 hm first a b c fn _ (.inr ⟨e,rfl⟩) hp early
