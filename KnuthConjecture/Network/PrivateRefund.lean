import KnuthConjecture.Network.PrivateCollision

set_option autoImplicit false

/-! # Every cancellation at a wide private pair has a read name -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

namespace PaidDuo
variable (h : PaidDuo σ n a q l g i j r s K)
include h

theorem unused (ht : Sub σ τ) (hp : 10 < phi11 τ)
    (fi : Fixed τ.Dom (n.port i)) (fg : Fixed τ.Dom (n.port g.dst)) :
    ∃ m, Grant τ m l ∧ m.X = n.X ∧ m.v = n.v ∧ m.price + r.length + s.length ≤ n.price + 2 := by
  obtain ⟨m,hm,mx,mv,fee⟩ := h.clear (M := []) ht hp fi fg (by simp) (by simp) (by simp) (by simp)
  rw [show omitNames [] n.X = n.X from List.filter_eq_self.mpr (by simp)] at mx
  exact ⟨_,hm,mx,mv,by omega⟩

theorem read_zero (ht : Sub σ τ) (hd : τ.Fp.length < σ.Fp.length)
    (hc : bill σ τ ≤ 8) (hw : 7 ≤ r.length + s.length)
    (fi : Fixed τ.Dom (n.port i)) (fg : Fixed τ.Dom (n.port g.dst))
    (hk : k ∈ τ.S) (hn : k ∉ τ.Re) :
    ∃ x ∈ n.X.erase q, Same τ.Dom (n.port x) (coord k) := by
  apply Classical.byContradiction
  intro no
  have hp := h.big
  have bad := h.bad
  unfold bill at hc
  have gτ := h.grant.sub ht
  have hu (x) (hx : x ∈ n.X) (he : Same τ.Dom (n.port x) (coord k)) :
      Same τ.Dom (n.port x) l := by
    by_cases e : x = q
    · subst x;exact h.value.restrict ht.dom
    exact (no ⟨_,(List.mem_erase_of_ne e).mpr hx,he⟩).elim
  by_cases free : ∃ z, Shift τ z ∧ z k = true ∧ ∀ j ∈ τ.S, j ≠ k → z j = false
  · obtain ⟨z,hz,hk',hf⟩ := free
    have sep : Separates τ.Dom n :=
      fun x hx y hy => h.separates _ (ht.dom _ hx) _ (ht.dom _ hy)
    obtain ⟨f,dom,fit,fix,_⟩ := gτ.sample_zero_map sep hn hu hz hk' hf
    let m := {n with v := n.v ∘ f}
    have duo : Duo m g i j r s K := ⟨⟨h.ends.left.aux,h.ends.left.row,h.ends.left.mem,
      h.ends.left.single,h.ends.left.port⟩,⟨h.ends.right.aux,h.ends.right.row,h.ends.right.mem,
      h.ends.right.single,h.ends.right.port⟩,⟨h.ends.gate.gate,h.ends.gate.conj,
      h.ends.gate.left,h.ends.gate.right⟩,h.ends.one,h.ends.two,h.ends.ne,h.ends.perm⟩
    have basic : Basic m := ⟨h.basic.normal,h.basic.used,h.basic.live⟩
    have fixed (u) (e : Fixed τ.Dom (n.port u)) : Fixed τ.Dom (m.port u) := by
      obtain ⟨b,hb⟩ := e
      exact ⟨b,fun x hx => hb _ (dom _ hx)⟩
    have fq : Fixed τ.Dom (m.port q) := fix q (h.value.restrict ht.dom)
    have wide (u) (he : u ∈ K) : 2 ≤ (omitNames [q] u).length :=
      (single_width h.basic q u (h.ends.tailsub he)).1
    obtain ⟨w,run,hx,hv,fee⟩ := duo.clear fit.run basic (varies_large ht.inst (by omega))
      (fixed _ fi) (fixed _ fg) (M := [q]) (by simp [m,h.input]) (by simp)
      (by simpa using fun _ : q ∈ Duo.rest m i j K => fq) wide
    have wh : Fit τ w := by
      refine ⟨ht.inst,run,?_⟩
      intro u e
      rw [hv]
      exact fit.atoms _ (mem_omit.mp (hx ▸ e)).1
    have := h.below.bound wh (ht.inst.accepts (by omega)) (by omega) hd
    have nq (u) (e : u ∈ n.R) : q ∉ u := fun a => h.external (List.mem_flatten.mpr ⟨_,e,a⟩)
    have cnt := h.ends.count h.opt.run h.input
    rw [List.count_eq_zero.mpr (nq _ h.ends.left.row),List.count_eq_zero.mpr
      (nq _ h.ends.right.row)] at cnt
    have pos : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ h.input)
    change w.price + r.length + s.length + 1 + ((Duo.rest n i j K).count q + 0) ≤ n.price + 2 at fee
    omega
  obtain ⟨m,hm,hx,hv,fee⟩ := h.unused ht (by omega) fi fg
  obtain ⟨ρ,gr,dim,_,_,_,_,price⟩ := hm.refund hk hn
    (by rw [hx];intro t e;rw [Net.port,hv];exact hu t e) free
  have := h.earlier.paid_bound gr (gr.inst.accepts (by omega)) (by omega) (by omega)
  omega

#print axioms read_zero

end PaidDuo
namespace PrivateFace
variable (h : PrivateFace σ n a q l g i j r s K t p b I J)
include h

theorem read_pair (hw : 7 ≤ r.length + s.length) (hc : cost11 σ t p b = 8) :
    ∃ x ∈ n.X.erase q, ∃ u, PairAt σ t (a x) u ∧
      rep145 (sect145 σ t p b) (a x) ∈ pairZ145 (sect145 σ t p b) := by
  have cost := cost_exact11 h.grant.inst t h.cut.pivot b
  dsimp only at cost
  obtain ⟨k,hk⟩ := List.exists_mem_of_length_pos
    (show 0 < (pairZ145 (sect145 σ t p b)).length by omega)
  obtain ⟨hm,hn⟩ := (mem_cancel_iff h.inst h.cut.pivot).mp hk
  have sub := h.cut.sub b
  obtain ⟨x,hx,he⟩ := h.read_zero sub (by have := h.cut.rank b;omega) (Int.le_of_eq hc) hw
    (h.cut.fixed b) h.cut.blocked hm hn
  obtain ⟨e,hs⟩ := h.reads _ hx
  obtain ⟨u,pair,eq⟩ := PairAt.of_cancel h.inst h.cut.odd hk e
    (coord_equal sub.inst ((hs.symm.restrict sub.dom).trans he))
  exact ⟨_,hx,_,pair,eq.symm ▸ hk⟩

theorem wide (hr : r.length = 4) : cost11 σ t p b = 6 ∧ s.length = 3 := by
  have len := h.widths
  rcases h.prices with ⟨hc,_⟩ | ⟨hc,_⟩
  · refine ⟨hc,?_⟩
    have := h.cut.rank b
    have := h.big
    have hd := h.due (M := []) (h.cut.sub b) (by unfold cost11 at hc;omega)
      (by omega) (h.cut.fixed b) h.cut.blocked (by simp) (by simp) (by simp) (by simp)
    unfold bill at hd
    unfold cost11 at hc
    omega
  obtain ⟨x,hx,u,pair,_⟩ := h.read_pair (by omega) hc
  have left := h.ends.left
  have pivot : PivotRow n i r := by
    have pr := List.perm_cons_erase left.row
    refine ⟨left.aux,left.row,(h.opt.run.lin.square.perm pr).drop_private left.aux ?_⟩
    have eq := left.single
    rw [pr.flatten.count_eq,List.flatten_cons,List.count_append] at eq
    have := List.count_pos_iff.mpr left.mem
    exact List.count_eq_zero.mp (by omega)
  have f : Same σ.Dom (n.port i) (fun z => xor (coord u z) (parityOver [x] (n.v z))) := by
    apply h.cut.value.trans
    have eq : Same σ.Dom t (fun z => xor (coord u z) (coord (a x) z)) := by
      apply Same.of_diff
      intro z hz w hw
      rw [xor_exchange,← h.cut.linear.map_xor,← pair.dir h.cut.linear (difference_direction hz hw)]
      exact Bool.xor_comm _ _
    apply eq.trans
    apply (Same.refl _ _).xor
    simpa [parityOver,Net.port] using! (h.reads _ hx).2.symm
  have xx := List.mem_of_mem_erase hx
  obtain ⟨m,j,run,hX,hv,he,_,fee⟩ := (pivot.run h.opt.run).replace_input
    (L := [x]) (t := i) List.mem_cons_self (by simp [Net.turn,xx]) (by simp)
    (coord u) f
  simp only [Net.turn,List.erase_cons_head] at hX
  have gr : Grant σ m l := by
    refine ⟨h.grant.inst,run,h.linear,?_⟩
    intro w e
    rcases List.mem_cons.mp (hX ▸ e) with rfl | e
    · rw [hv]
      exact .inl (atom_iff.mpr (.inr ⟨_,h.inst.normal.realSub _ pair.right,Same.refl _ _⟩))
    rw [he w (List.mem_cons_of_mem _ e)]
    exact h.grant.inputs _ e
  have := pivot.price h.opt.run
  simp only [List.length_cons,List.length_nil] at fee
  have le : m.price ≤ n.price := by omega
  have := h.least m gr le
  rw [Net.price,Net.price,hX,List.length_cons] at le
  omega

#print axioms wide

end PrivateFace
end KnuthNet
