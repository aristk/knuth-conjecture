import KnuthConjecture.Network.ApplyPlan

set_option autoImplicit false

/-! # No first AND has a branching operand in a paid counterexample -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {A X Y P U T Z Q B L W : List Nat} {S : Rows} {v w : Values} {c : Int}

namespace BranchFace

variable (h : BranchFace σ n a q l g i t p b I J)
include h

theorem enough (gj : g.reads j) (ne : i ≠ j) (sub : ∀ x, τ.Dom x → (cut11 σ t p b).Dom x) :
    Sufficient τ n.v (n.P.erase j) := by
  let χ := cut11 σ t p b
  have hc : phi11 σ - phi11 χ = 6 := h.six b
  have hd : χ.Fp.length + 1 = σ.Fp.length := h.cut.rank b
  have clean : Inst37 χ := h.tight_cut.1
  have ht := h.grant.sub (h.cut.sub b)
  have hk : χ.Re.length + 3 ≤ 2 * χ.Fp.length := by
    have := h.index_five
    rw [phi11,phi11,h.inst.noAux,clean.noAux] at hc
    omega
  obtain ⟨G,chain,sound,_,_,hp⟩ := h.cut.first.replace ht.run h.basic h.cut.reads gj ne h.cut.blocked
  let m := {n with G := G}
  have gr : Grant χ m l := ht.keep
    ⟨ht.run.lin.program_ports _ _,ht.run.holds,ht.run.wide,chain,sound,ht.run.result⟩
    (List.Subset.refl _) (by intros; rfl)
  obtain ⟨u,hl,hu⟩ := gr.sufficient clean hk (τ := τ) sub
  refine ⟨u,hl,fun z hz e he => hu z hz e ?_⟩
  intro t ht
  rcases List.mem_cons.mp (hp.mem_iff.mp ht) with rfl | hm
  · exact (h.cut.fixed b).eq (sub _ (base τ)) (sub _ (dom_translate (base τ) hz))
  exact he t hm

theorem cheaper (gj : g.reads j) (ne : i ≠ j) :
    cost n.X n.Y n.R (n.P.erase j) + 1 = n.linearCost := by
  have hp := h.cut.first.port gj
  have perm := List.perm_cons_erase hp
  have hs : Solvent n.Y n.R (n.P.erase j) := by
    intro t ht
    have eq := perm.count_eq t
    rw [List.count_cons] at eq
    rw [List.count_append]
    by_cases e : j = t
    · subst t
      have hd := h.other_three gj ne
      rw [Net.d,Net.L,List.count_append] at hd
      split at eq <;> omega
    have hd := h.basic.normal.paid _ ht
    rw [List.count_append] at hd
    simp [e] at eq
    omega
  have := (h.opt.run.lin.fewer_ports List.erase_sublist).1.formula hs
  have := h.opt.run.lin.formula h.basic.normal.paid
  unfold Net.linearCost
  have := perm.length_eq
  simp only [List.length_cons] at this
  omega

theorem blocked (gj : g.reads j) (ne : i ≠ j) (sub : ∀ x, τ.Dom x → (cut11 σ t p b).Dom x)
    (lt : τ.Fp.length < σ.Fp.length)
    (step : Step σ τ n.v n.X n.Y n.R (n.P.erase j) T Z S Q 1) : False := by
  have ht := h.grant.sub step.sub
  have cost' := h.cheaper gj ne
  have fee := step.toll.price
  have hp : 10 < phi11 τ := by
    have := step.move.rank_price ht.inst (fun i e => (ht.inputs i e).affine h.linear)
      (h.enough gj ne sub)
    have := h.opt.run.ports_price h.basic
    have := h.bad
    have := phi_le ht.inst
    have := phi_even11 τ
    unfold bill at fee
    omega
  obtain ⟨m,run,hx,hv,le⟩ := h.cut.first.block_move ht.run h.basic (varies_large ht.inst hp)
    h.cut.reads gj ne ((h.cut.fixed b).restrict sub) (h.cut.blocked.restrict sub) step.move
  have := h.limit (ht.keep run (fun _ e => step.move.inputs _ (hx ▸ e))
    (by intro u _;rw [Net.port,hv]; rfl)) hp lt
  omega

theorem impossible : False := by
  obtain ⟨j,gj,ne⟩ : ∃ j, g.reads j ∧ i ≠ j := by
    have ne := h.opt.different h.varies g h.cut.first.gate
    rcases h.cut.reads with rfl | rfl
    · exact ⟨_,.inr rfl,ne⟩
    exact ⟨_,.inl rfl,ne.symm⟩
  have hr := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm h.rows.perm
  obtain ⟨U,Z,hm,hi⟩ := h.rows.iso.minor hr.lin.square h.rows.aux
  obtain ⟨τ,c,_,pl,ass,_,lt,fee⟩ := h.plan hm hi
  rcases fee with low | ⟨low,sub⟩
  · obtain ⟨_,_,_,_,_,hs,step⟩ := h.apply_plan hm hi pl ass (List.Sublist.refl _) (fun _ _ => rfl)
    exact h.no_step (step.mono low) (Nat.lt_of_le_of_lt (sub_rank hs) lt)
  have keep (u) (hu : u ∈ I.flatten) : (n.P.erase j).count u = n.P.count u := by
    have neq : j ≠ u := fun e => h.apart gj ne (e ▸ hu)
    have eq := (List.perm_cons_erase (h.cut.first.port gj)).count_eq u
    simpa [List.count_cons,neq] using eq.symm
  obtain ⟨_,_,_,_,_,hs,step⟩ := h.apply_plan hm hi pl ass List.erase_sublist keep
  exact h.blocked gj ne (fun _ hx => sub _ (hs.dom _ hx)) (Nat.lt_of_le_of_lt (sub_rank hs) lt)
    (step.mono low)

#print axioms impossible

end BranchFace

theorem PaidFront.private_output (h : PaidFront σ n a q l) (hg : FirstAnd n g) (gi : g.reads i) :
    i ∈ n.Y ∧ n.R.flatten.count i = 1 ∧ n.P.count i = 1 := by
  have low (j) (gj : g.reads j) (hj : j ∈ n.Y) : n.d j ≤ 2 := by
    apply Nat.le_of_not_gt
    intro hd
    obtain ⟨t,p,b,hf⟩ := h.face hg gj
    obtain ⟨I,J,hr⟩ := h.opt.run.support hj
    exact (BranchFace.mk h hf hr hd).impossible
  rcases List.mem_append.mp (hg.mem gi) with hx | hy
  · obtain ⟨j,gj,ne⟩ : ∃ j, g.reads j ∧ i ≠ j := by
      have ne := h.opt.different h.varies g hg.gate
      rcases gi with rfl | rfl
      · exact ⟨_,.inr rfl,ne⟩
      exact ⟨_,.inl rfl,ne.symm⟩
    obtain ⟨hy,hd⟩ := h.and_aux hx hg gi gj ne
    have := low j gj hy
    omega
  exact ⟨hy,h.basic.normal.private hy (List.count_pos_iff.mpr (h.opt.run.lin.square.det.mem hy))
    (low i gi hy)⟩

#print axioms PaidFront.private_output

end KnuthNet
