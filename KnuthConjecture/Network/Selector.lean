import KnuthConjecture.Network.QuartetChange

set_option autoImplicit false

/-! # The gate output that controls the effective primary

At equality the conditional triple gives two ways to compute each
point of a smaller problem. They differ just on one private input
and the value of the gate that tested the triple.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m t : Net} {a : Nat → Nat} {q p l r u i j k : Nat}
  {W : List Nat} {b : Bool} {z : Bits} {g : Box}

structure Selector (σ ρ : State145) (n : Net) (a : Nat → Nat) (q k : Nat) : Prop where
  clean : Inst37 ρ
  big : 16 ≤ phi11 ρ
  price : phi11 ρ = phi11 σ - 6
  rank : ρ.Fp.length < σ.Fp.length
  index : ρ.Re.length + 4 ≤ 2 * ρ.Fp.length
  below : Below RankClaims σ
  rankIH : Below FullRank σ
  balanced : Balanced ρ
  solo : ∃ z, Solo ρ (a q) z
  sub : ∀ x, ρ.Dom x → σ.Dom x
  answer : ∀ x, ρ.Dom x → target ρ x = target σ x
  run : Runs σ.Dom (target σ) n
  basic : Basic n
  diff : ∀ g ∈ n.G, g.a ≠ g.b
  cost : phi11 ρ = (n.price : Int) + 4
  mem : q ∈ n.X
  aux : k ∈ n.X
  ne : q ≠ k
  external : k ∉ n.R.flatten
  fixed : Fixed ρ.Dom (n.port k)
  reads : ∀ i ∈ n.X, i ≠ k → a i ∈ ρ.Re ∧ Same ρ.Dom (n.port i) (coord (a i))
  move : ∃ w, Shift σ w ∧ (∀ x, ρ.Dom x → target σ (xorDir x w) = target ρ x) ∧
    ∀ x, ρ.Dom x → ∀ e ∈ n.X, xor (n.v x e) (n.v (xorDir x w) e) = decide (e = q ∨ e = k)
  ports : ∀ g ∈ n.G, g.conj = true → ∀ i ∈ n.X, i ≠ k → g.reads i →
    n.d i = 1 ∧ ∀ j ∈ n.X, j ≠ k → g.reads j → j = i
  resists : ∀ z, Shift ρ z → z ≠ (fun _ => false) →
    (∀ g ∈ n.G, g.conj = true →
      n.v ρ.x0 g.a = n.v (xorDir ρ.x0 z) g.a ∧ n.v ρ.x0 g.b = n.v (xorDir ρ.x0 z) g.b) → False

theorem HighPair.selector (h : HighPair σ τ n m a q p l r u i j b W)
    (hk : σ.Re.length + 5 ≤ 2 * σ.Fp.length) (hn : ¬Symmetry σ n a) (ha : AndPorts n) :
    ∃ ρ t k, Selector σ ρ t a q k := by
  obtain ⟨ρ,he⟩ := h.equalize
  obtain ⟨z,hs⟩ := h.solo he
  obtain ⟨dl,dr,g,hg,_,gl,gr⟩ := h.gate
  have nd := h.dist
  simp at nd
  obtain ⟨t,run,bt,jn⟩ := h.run.join h.tidy h.first h.second nd.2 dl dr hg gl gr
  have qk : q ≠ g.dst := fun e => jn.fresh (e ▸ List.mem_append_left _ h.mem)
  have old {s} (hm : s ∈ t.X) (hn : s ≠ g.dst) :
      s ∈ n.X ∧ a s ∈ ρ.Re ∧ (s ≠ q → t.d s = n.d s) := by
    obtain ⟨ht,hl,hr⟩ := jn.old hm hn
    obtain ⟨ht',_,_,hd⟩ := h.rest _ ht hl hr
    exact ⟨ht',he.real ▸ h.real _ ht hl hr,fun e =>
      (jn.same _ (List.mem_append_left _ ht) hl hr).trans (hd e)⟩
  have sub : t.G ⊆ n.G := by
    rw [← h.gates]
    exact fun _ hh => jn.prog.mem_iff.mpr (List.mem_cons_of_mem _ hh)
  have pair : g.a ∈ [l,r] ∧ g.b ∈ [l,r] := by
    rcases jn.pair with ⟨a',b'⟩ | ⟨a',b'⟩ <;> simp [a',b']
  have := he.price
  have := he.rank
  have := h.big
  have := h.cost
  have := jn.price
  have := h.price
  refine ⟨ρ,t,g.dst,he.clean,by omega,he.price,by omega,?_,h.below,h.rankIH,(h.tight he).2.2,⟨z,hs⟩,
    he.sub,he.answer,run,bt,fun _ e => h.opt.different (nonconstant h.inst (by omega)) _ (sub e),
    by omega,jn.kept h.mem nd.1.1 nd.1.2,by simp [jn.inputs],qk,jn.external,?_,?_,
    h.toggle he hs jn run,?_,?_⟩
  · rw [he.real]
    rw [h.perm.length_eq] at hk
    simp only [List.length_cons] at hk
    omega
  · rw [Net.port,jn.val]
    have fixed := (h.on_section he).2
    obtain ⟨F,op⟩ := Box.table (h.run.sound _ hg)
    apply (op.restrict he.sub).fixed
    apply Fixed.of_eq
    intro x hx y hy
    change F (m.port g.a x) (m.port g.b x) = F (m.port g.a y) (m.port g.b y)
    rw [(fixed _ pair.1).eq hx hy,(fixed _ pair.2).eq hx hy]
  · intro s hm ne
    rw [Net.port,jn.val,h.val]
    exact ⟨(old hm ne).2.1,(h.reads _ (old hm ne).1).2.restrict he.sub⟩
  · intro v hv hc s hm ne hr
    obtain ⟨h0,_,hd⟩ := old hm ne
    have no : s ≠ q := by
      intro eq
      exact Bool.false_ne_true ((h.linear v (sub hv) (eq ▸ hr)).symm.trans hc)
    obtain ⟨hs,only⟩ := ha _ (sub hv) hc _ h0 hr
    exact ⟨(hd no).trans hs,fun _ e en => only _ (old e en).1⟩
  intro z hz ne same
  have hx := he.sub _ (base ρ)
  have hz' := hz.lift he.sub
  have hy := dom_translate (base ρ) hz
  apply hn
  refine ⟨z,hz',ne,_,h.fit.run.labels hx (he.sub _ hy) ?_,h.reads.delta hz' hx⟩
  intro v hv hc
  rw [← h.gates] at hv
  rw [← h.val]
  rcases List.mem_cons.mp (jn.prog.mem_iff.mp hv) with rfl | hv
  · exact ⟨((h.on_section he).2 _ pair.1).eq (base ρ) hy,
      ((h.on_section he).2 _ pair.2).eq (base ρ) hy⟩
  rw [← jn.val]
  exact same v hv hc

theorem Selector.choose (h : Selector σ ρ n a q k) (c : Sig) :
    ∃ e : Bits → Bits, (∀ x, ρ.Dom x → σ.Dom (e x)) ∧
      (∀ x, ρ.Dom x → target ρ x = target σ (e x)) ∧
      ∀ x, ρ.Dom x → ∀ j ∈ n.X, n.v (e x) j =
        if j = q ∨ j = k then xor (c x) (n.v x j) else n.v x j := by
  obtain ⟨w,hw,ans,change⟩ := h.move
  refine ⟨fun x => if c x then xorDir x w else x,?_,?_,?_⟩
  · intro x hx
    dsimp only
    split
    · exact dom_translate (h.sub _ hx) hw
    exact h.sub _ hx
  · intro x hx
    dsimp only
    split
    · exact (ans x hx).symm
    exact h.answer _ hx
  intro x hx j hj
  have he := change _ hx _ hj
  dsimp only
  cases hc : c x
  · simp
  by_cases hn : j = q ∨ j = k
  · simp [hn] at he ⊢
    exact Bool.eq_not_of_ne (Ne.symm he)
  simp [hn] at he ⊢
  exact he.symm

#print axioms HighPair.selector
#print axioms Selector.choose

end KnuthNet
