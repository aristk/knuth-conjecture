import KnuthConjecture.Network.BottomFork

set_option autoImplicit false

/-! # A short expression for a cancelled sign

A projected program with one spare occurrence has no room to
reconstruct a zero group from one new sign and at most three reads.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

theorem Same.name {τ : State145} {i j : Nat} (h : Same τ.Dom (coord i) (coord j))
    (hi : Inst11 τ) (ha : i ∈ τ.S) (hb : j ∈ τ.S) : i = j := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨p,hp,he⟩ := hi.distinct _ ha _ hb hn
  exact he (h.shift (generator τ hp))

structure Narrow (σ τ : State145) (n : Net) (a : Nat → Nat) : Prop where
  ih : Below Lower σ
  dim : τ.Fp.length < σ.Fp.length
  large : 14 ≤ phi11 τ
  price : (n.price : Int) + 4 ≤ phi11 τ
  fit : Fit τ n
  sep : Separates τ.Dom n
  reads : Reads τ n a
  size : n.X.length = τ.Fp.length
  ordinary : n.Y = []

namespace Narrow

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q i j u : Nat} {L : List Nat}

theorem span (h : Narrow σ τ n a) : Spans τ n a := (h.reads.separates_iff h.fit.inst).mp h.sep

theorem unit (h : Narrow σ τ n a) (i : Nat) :
    ∃ z, Shift τ z ∧ ∀ j ∈ n.X, z (a j) = unitDir i j := by
  obtain ⟨x,hx,hx'⟩ := h.span.realize h.size (fun _ => false)
  obtain ⟨y,hy,hy'⟩ := h.span.realize h.size (unitDir i)
  exact ⟨_,difference_direction hx hy, fun j hj => by simp [xorDir,hx' _ hj,hy' _ hj]⟩

theorem distinct (h : Narrow σ τ n a) (hi : i ∈ n.X) (hj : j ∈ n.X)
    (he : Same τ.Dom (coord (a i)) (coord (a j))) : i = j := by
  obtain ⟨z,hz,hz'⟩ := h.unit i
  have hh := he.shift hz
  simp [hz' _ hi,hz' _ hj,unitDir] at hh
  exact hh.symm

theorem read (h : Narrow σ τ n a) (hi : i ∈ τ.S) (hz : i ∉ τ.Re) :
    ∃ q ∈ n.X, a q = i := by
  apply Classical.byContradiction
  intro hn
  have unread (q) (hq : q ∈ n.X) (he : Same τ.Dom (n.port q) (coord i)) : False :=
    hn ⟨q,hq,((h.reads _ hq).2.symm.trans he).name h.fit.inst (h.reads _ hq).1 hi⟩
  obtain ⟨ρ,hm,hd,_,_,_,_,he⟩ := h.fit.refund_separated h.sep hi hz unread
  have := h.dim
  have := h.large
  have := h.price
  have := h.ih.large hm (by omega) (by omega)
  omega

theorem chain (h : Narrow σ τ n a) : Chain n.X n.G n.o := by
  simpa [Net.U,h.ordinary] using h.fit.run.chain

theorem rows (h : Narrow σ τ n a) : n.R = [] :=
  List.eq_nil_of_length_eq_zero (by simpa [h.ordinary] using h.fit.run.lin.square.size)

/-- Replace one of the inputs by the parity of a new sign and
    a list of existing inputs. -/
theorem supply (h : Narrow σ τ n a) (hq : q ∈ n.X) (hu : u ∈ τ.S)
    (hl : L ⊆ n.X.erase q) (hlen : 1 ≤ L.length)
    (he : ∀ z, Shift τ z → z (a q) = xor (z u) (parityOver L (z ∘ a))) :
    ∃ m, Fit τ m ∧ m.price = n.price + L.length ∧
      ∀ j ∈ m.X, Same τ.Dom (m.port j) (coord u) ∨ ∃ i ∈ n.X.erase q, m.port j = n.port i := by
  obtain ⟨s,hs⟩ := fresh_bound (n.X ++ ids n.G)
  have old (i) (hi : i ∈ n.X ++ ids n.G) : i ≠ s := Nat.ne_of_lt (hs i hi)
  have name (i) (hi : i ∈ n.X) := old i (List.mem_append_left _ hi)
  let v : Values := fun x j => if j = s then x u else n.v x j
  have keep (i) (hi : i ∈ n.X ++ ids n.G) : wire v i = n.port i := by
    funext; simp [v,wire,Net.port,old _ hi]
  have hw (i) (hi : i ∈ n.X) := keep i (List.mem_append_left _ hi)
  let U := s :: n.X.erase q
  have sub (i) (hi : i ∈ n.X) : i ∈ q :: U := by
    by_cases e : i = q
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).mpr hi))
  have hc : Chain (q :: U) n.G n.o := by
    apply h.chain.change (fun i _ hi => sub i hi)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.chain.sep hq
    rcases List.mem_cons.mp hi with rfl | hi
    · exact fun e => old _ (List.mem_append_right _ e) rfl
    exact h.chain.sep (List.mem_of_mem_erase hi)
  have sound : Sound τ.Dom v n.G := by
    intro g hg
    obtain ⟨ha,hb⟩ := box_refs hg n.o
    unfold Box.ok
    rw [keep _ (h.chain.cover _ ha),keep _ (h.chain.cover _ hb),
      keep _ (List.mem_append_right _ (mem_ids.mpr ⟨g,hg,rfl⟩))]
    exact h.fit.run.sound _ hg
  have hns : s ∉ n.X.erase q := fun hm => name _ (List.mem_of_mem_erase hm) rfl
  have nd := h.fit.run.lin.inputs
  have hqu : q ∉ U := by simp [U,name _ hq,nd.not_mem_erase]
  have hm : Same τ.Dom (wire v q) (par v (s :: L)) := by
    rw [hw _ hq]
    apply Same.of_diff
    intro x hx y hy
    rw [(h.reads q hq).2.diff hx hy]
    change xor (x (a q)) (y (a q)) =
      xor (parityOver (s :: L) (v x)) (parityOver (s :: L) (v y))
    rw [← parityOver_xor]
    have eq := he _ (difference_direction hx hy)
    refine eq.trans ?_
    change xor (xor (x u) (y u)) _ = xor (xor (v x s) (v y s)) _
    congr 1
    · simp [v]
    apply par_congr
    intro i hi
    have hu := List.mem_of_mem_erase (hl hi)
    simpa [Function.comp_def,coord,v,Net.port,wire,name _ hu,xorDir] using
      ((h.reads i hu).2.diff hx hy).symm
  obtain ⟨H,w,hch,hso,hn,hw',_⟩ := hc.prepend_parity (L := s :: L) sound hqu
    (by intro i hi; exact List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right fun e => hl e))
    (by simp; omega) hm
  let m : Net := ⟨U,[],[],H,n.o,w⟩
  have eq (i) (hi : i ∈ (q :: U) ++ ids n.G) : m.port i = wire v i :=
    funext fun x => hw' _ _ hi
  have arr (i) (hi : i ∈ U) : Same τ.Dom (m.port i) (coord u) ∨
      ∃ j ∈ n.X.erase q, m.port i = n.port j := by
    rw [eq i (List.mem_append_left _ (List.mem_cons_of_mem _ hi))]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl (Same.of_eq (by simp [v,wire,coord]))
    exact .inr ⟨_,hi,hw _ (List.mem_of_mem_erase hi)⟩
  have res : Same τ.Dom (target τ) (m.port n.o) := by
    rw [eq _ hc.answer,keep _ h.chain.answer]
    exact h.fit.run.result
  have run : Runs τ.Dom (target τ) m := plain (List.nodup_cons.mpr ⟨hns,nd.erase _⟩) hch hso res
  refine ⟨m,⟨h.fit.inst,run,?_⟩,?_,arr⟩
  · intro j hj
    rcases arr j hj with h | ⟨i,hi,he⟩
    · exact atom_iff.mpr (.inr ⟨_,hu,h⟩)
    change Atom _ (m.port j)
    rw [he]
    exact h.fit.atoms _ (List.mem_of_mem_erase hi)
  have := List.length_pos_of_mem hq
  simp only [Net.price, Net.gates, h.rows, m, U, List.flatten_nil,
    List.length_erase_of_mem hq,List.length_nil,List.length_cons] at hn ⊢
  omega

theorem no_short (h : Narrow σ τ n a) (hq : q ∈ n.X) (hz : a q ∉ τ.Re)
    (hu : u ∈ τ.S) (hne : u ≠ a q) (hl : L ⊆ n.X.erase q) (hlen : L.length ≤ 3)
    (he : ∀ z, Shift τ z → z (a q) = xor (z u) (parityOver L (z ∘ a))) : False := by
  have ht := (h.reads q hq).1
  have pos : 1 ≤ L.length := by
    by_cases hn : L = []
    · obtain ⟨p,hp,hh⟩ := h.fit.inst.distinct _ hu _ ht hne
      exact (hh (by simpa [hn,parityOver] using (he _ (generator τ hp)).symm)).elim
    exact List.length_pos_iff.mpr hn
  obtain ⟨m,hm,hc,hw⟩ := h.supply hq hu hl pos he
  have diff (i) (hi : i ∈ L) : a i ≠ a q := fun e =>
    (h.fit.run.lin.inputs.mem_erase_iff.mp (hl hi)).1
      (h.distinct (List.mem_of_mem_erase (hl hi)) hq (by rw [e];exact Same.refl _ _))
  have unread (j) (hj : j ∈ m.X) (hs : Same τ.Dom (m.port j) (coord (a q))) : False := by
    rcases hw j hj with h' | ⟨i,hi,he⟩
    · exact hne ((h'.symm.trans hs).name h.fit.inst hu ht)
    rw [he] at hs
    have hu := List.mem_of_mem_erase hi
    exact (h.fit.run.lin.inputs.mem_erase_iff.mp hi).1
      (h.distinct hu hq ((h.reads i hu).2.symm.trans hs))
  obtain ⟨ρ,hm',hd,_,_,_,_,hv⟩ := hm.refund ht hz unread (by
    intro z h1 h2 h3
    have ha := par_congr (x := z ∘ a) (y := fun _ => false) (r := L)
      (fun i hi => h3 _ (h.reads _ (List.mem_of_mem_erase (hl hi))).1 (diff _ hi))
    have hh := he z h1
    rw [h2,h3 _ hu hne,ha,parityOver_zero] at hh
    contradiction)
  have := h.dim
  have := h.large
  have := h.price
  have := h.ih.large hm' (by omega) (by omega)
  omega

#print axioms supply
#print axioms no_short

end Narrow
end KnuthNet
