import KnuthConjecture.Network.ConditionalChange

set_option autoImplicit false

/-! # Both sides of the relay must branch -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

variable {l v w' : Nat} {T J : Box}

namespace ConditionalTrace
variable (h : ConditionalTrace σ ρ n a W u i j q e d g r s K m k f)
include h

local notation "N" => n.condTail i j e d g K

theorem branch_input (hp : Passed n f g T c) (hc : c ∈ k.X)
    (hx : ρ.Dom x) (hy : ρ.Dom y) (ax : target ρ x = true) (ay : target ρ y = true)
    (diff : n.v x c ≠ n.v y c) (same : ∀ t ∈ k.X, t ≠ c → n.v x t = n.v y t) :
    2 ≤ (N).d c := by
  apply Nat.le_of_not_gt
  intro hsmall
  have one : (N).d c = 1 := by
    rw [(N).degree (List.mem_append_left _ (h.old hc))] at hsmall ⊢
    have := List.count_pos_iff.mpr ((h.source hp).refs hp.1 n.o)
    change 0 < (refs (N).G (N).o).count c at this
    omega
  obtain ⟨nr,sc⟩ := Net.private_reader (h.old hc) one hp.1 (h.source hp)
  have sg := sole_of_count hp.1 hp.2.1 h.count
  obtain ⟨z,hz,nz,rest⟩ := h.change hx ax
  have faith := h.trace.faithful T.dst (List.mem_append_right _ (mem_ids.mpr ⟨_,hp.1,rfl⟩))
  rw [hp.2.2] at faith
  have dt : n.v x T.dst ≠ n.v y T.dst := fun e => diff (faith.symm.agree hx hy e)
  obtain ⟨p,hp',ap,pt,ex⟩ : ∃ p, ρ.Dom p ∧ target ρ p = true ∧ n.v p T.dst = n.v z T.dst ∧
      ∀ l ∈ omitNames [i,j] n.X, l ≠ c → n.v p l = n.v z l := by
    by_cases e : n.v x T.dst = n.v z T.dst
    · exact ⟨x,hx,ax,e,fun l hl _ => rest l hl⟩
    refine ⟨y,hy,ay,?_,fun l hl ne => (same _ (h.inputs.symm ▸ hl) ne).symm.trans (rest _ hl)⟩
    exact (Bool.eq_not_of_ne (Ne.symm dt)).trans (Bool.eq_not_of_ne (Ne.symm e)).symm
  have eq : target σ p = target σ z := by
    apply h.tail_run.observe (fun l => l = g.dst ∨ l = c) _ (h.sub _ hp') hz
    · intro l hl ne
      exact ex _ ((List.mem_cons.mp hl).resolve_left (fun e => ne (.inl e))) (fun e => ne (.inr e))
    · rintro C hh _ l read (rfl | rfl)
      · exact (sg.only C hh read).symm ▸ pt
      exact (sc.only C hh read).symm ▸ pt
    · exact fun he => he.elim (Ne.symm sg.out) (Ne.symm sc.out)
    rintro L hl l he (rfl | rfl)
    · exact (h.outside_rows (List.mem_flatten.mpr ⟨_,hl,he⟩)).elim
    exact (nr (List.mem_flatten.mpr ⟨_,hl,he⟩)).elim
  exact (by decide : true ≠ false) (ap.symm.trans ((h.equal.answer _ hp').trans (eq.trans nz)))

theorem branch_output (hp : Passed n f g T c)
    (hj : J ∈ n.G.erase g) (jt : J.reads T.dst) (hc : J.conj = true)
    (ja : J.reads w') (ef : f w' = some w') (ne : w' ≠ c)
    (hx : ρ.Dom x) (hy : ρ.Dom y) (ax : target ρ x = true) (ay : target ρ y = true)
    (diff : n.v x w' ≠ n.v y w') :
    2 ≤ (refs (n.G.erase g) n.o).count T.dst := by
  apply Nat.le_of_not_gt
  intro low
  have pos := List.count_pos_iff.mpr (jt.refs hj n.o)
  have st := sole_of_count hj jt (by omega : (refs (n.G.erase g) n.o).count T.dst = 1)
  have sg := sole_of_count hp.1 hp.2.1 h.count
  obtain ⟨b,hb⟩ := Box.blocked_value (h.tail_run.sound J hj) hc ja
  obtain ⟨p,hp',ap,ep⟩ : ∃ p, ρ.Dom p ∧ target ρ p = true ∧ n.v p w' = b := by
    by_cases e : n.v x w' = b
    · exact ⟨x,hx,ax,e⟩
    exact ⟨y,hy,ay,(Bool.eq_not_of_ne (Ne.symm diff)).trans (Bool.eq_not_of_ne (Ne.symm e)).symm⟩
  obtain ⟨z,hz,nz,rest⟩ := h.change hp' ap
  have sp := h.sub _ hp'
  let P (v : Nat) := v = g.dst ∨ v = T.dst
  have out : ¬P (N).o := fun ee => ee.elim (Ne.symm sg.out) (Ne.symm st.out)
  have stable := h.tail_run.enclosed (· = g.dst) (by
    rintro L hl l he rfl
    exact (h.outside_rows (List.mem_flatten.mpr ⟨_,hl,he⟩)).elim) sp hz
    (fun l hl ne => rest l ((List.mem_cons.mp hl).resolve_left ne))
  have nw : ¬P w' := by
    rintro (eq | eq)
    · rw [eq,h.mark] at ef;contradiction
    exact ne (Option.some.inj (ef.symm.trans ((congrArg f eq).trans hp.2.2)))
  have eq : target σ p = target σ z := by
    refine h.tail_run.result.agree sp hz (h.tail_run.chain.observe P
      (fun l hl np => stable _ hl (fun e => np (.inl e))) ?_ out)
    intro C hc' nc inp
    by_cases hit : C.reads T.dst
    · have eq := st.only C hc' hit
      subst C
      exact hb.eq ⟨sp,ep⟩ ⟨hz,(inp _ ja nw).symm.trans ep⟩
    have arg (l) (hl : C.reads l) : ¬P l := by
      rintro (rfl | rfl)
      · exact nc (.inr (congrArg Box.dst (sg.only C hc' hl)))
      exact hit hl
    obtain ⟨_,hh⟩ := Box.table (h.tail_run.sound _ hc')
    exact hh.agree sp hz (by rw [inp _ (.inl rfl) (arg _ (.inl rfl)),
      inp _ (.inr rfl) (arg _ (.inr rfl))])
  exact (by decide : true ≠ false) (ap.symm.trans ((h.equal.answer _ hp').trans (eq.trans nz)))

theorem impossible (hb : Balanced σ) : False := by
  obtain ⟨T,v,c,l,w,z',A,B,hp,sel⟩ := h.selector hb
  obtain ⟨x,y,hx,hy,ax,ay,dc,dz,rest⟩ := sel.accepted h.eq
  rw [h.value] at dc dz rest
  obtain ⟨J,hj,im⟩ := h.origin sel.gate
  have jt := h.passed_arg hb hp sel.input sel.first sel.arg hj im
  obtain ⟨t,ja,ef⟩ := Box.reads.preimage im sel.control
  have eq : t = z' := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,hp',_⟩ := h.relay (ja.refs hj _) ef ne
    exact sel.xq (h.unique hp' hp).2
  subst t
  have hc := (Box.of_image im).2.2.2.trans sel.first
  have hi := h.branch_input hp sel.input hx hy ax ay dc rest
  have ho := h.branch_output hp hj jt hc ja ef sel.xq hx hy ax ay dz
  have cost := h.count_pass hp sel.input
  rw [sel.twice] at cost
  omega

end ConditionalTrace

theorem Conditional.impossible (h : Conditional σ ρ n a W u i j q e d g r s K)
    (hb : Balanced σ) : False := by
  obtain ⟨_,_,_,ht⟩ := h.project
  exact ht.impossible hb

#print axioms Conditional.impossible
end KnuthNet
