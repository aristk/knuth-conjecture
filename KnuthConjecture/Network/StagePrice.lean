import KnuthConjecture.Network.StageEnd

set_option autoImplicit false

/-! # A four-unit pivot forces a full blocking face -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem AuxFace.blocking (h : AuxFace σ n a q t p)
    (hg : g ∈ n.G) (hc : g.conj = true) (gq : g.reads q) :
    ∃ b, Fixed (cut11 σ t p b).Dom (n.port g.dst) := by
  obtain ⟨d,hd⟩ := Box.blocked_value (h.fit.run.sound _ hg) hc gq
  obtain ⟨e,he⟩ := h.value.phase
  refine ⟨xor e d,hd.restrict fun x hx => ?_⟩
  obtain ⟨hx',tx⟩ := (cut_dom11 h.fit.inst h.linear h.pivot h.odd _ _).mp hx
  exact ⟨hx',by rw [show n.v x q = xor e (t x) from he _ hx',tx];simp⟩

namespace AfterGate
variable (h : AfterGate σ n a g H L)
include h

theorem block_side (pack : Packed n) (hq : q ∈ n.Y) (gq : g.reads q)
    (no : ¬Colliding σ n q) (st : Stage σ n q g H k) (earn : Earns n k q 4) :
    ∃ τ t p b, BlockSide σ τ n a q t p b g := by
  obtain ⟨t,p,hf⟩ := h.aux_face hq
  obtain ⟨b,hb⟩ := hf.blocking h.gate h.conj gq
  have high : 6 ≤ cost11 σ t p b := by
    apply Int.le_of_not_gt
    intro low
    have := h.big
    have := cost_even11 σ t p b
    have := hf.rank b
    have := List.count_pos_iff.mpr h.used
    unfold cost11 at *
    obtain ⟨_,_,tr⟩ := st.trace (hf.sub b) (by omega) h hq (hf.fixed b) hb
    obtain ⟨he,hl⟩ := h.stage_price (hf.sub b) (by omega) (by omega) st earn tr
    omega
  obtain ⟨price,full⟩ := hf.full_at no high
  exact ⟨_,_,_,_,hf,pack,rfl,full,price,h.gate,h.conj,gq,hb⟩

theorem limit {d : Nat} (pack : Packed n) (hq : q ∈ n.Y) (gq : g.reads q)
    (no : ¬Colliding σ n q) (st : Stage σ n q g H k) (earn : Earns n k q d) : d ≤ 5 := by
  apply Nat.le_of_not_gt
  intro hi
  obtain ⟨_,_,_,_,side⟩ := h.block_side pack hq gq no st (earn.mono (by omega))
  exact Nat.not_lt_of_ge (side.five h st earn) hi

theorem exact {d : Nat} (pack : Packed n) (hq : q ∈ n.Y) (gq : g.reads q)
    (no : ¬Colliding σ n q) (st : Stage σ n q g H k) (earn : Earns n k q d)
    (hd : 5 ≤ d) (hl : 4 + L.length ≤ d) (first : ¬Balanced σ → FirstAnd n g) :
    d = 5 ∧ Resolved σ n a q g := by
  obtain ⟨_,_,_,_,side⟩ := h.block_side pack hq gq no st (earn.mono (by omega))
  have := side.five h st earn
  exact ⟨by omega,side.resolve first h st (earn.mono hl) (earn.mono hd)⟩

theorem internal (ge : g.reads e) (hw : e ∈ ids n.G)
    (once : (refs n.G n.o).count e ≤ 1) : 1 ≤ L.length := by
  obtain ⟨C,hc,rfl⟩ := mem_ids.mp hw
  have ne : C ≠ g := by rintro rfl;exact h.fit.run.chain.no_loop hc ge
  have off : C ∉ H := fun e => h.omit_gate ge once (h.live _ e)
  exact List.length_pos_of_mem (h.loss hc ne off)

end AfterGate

namespace BlockSide
variable (h : BlockSide σ τ n a q t p b g)
include h

theorem limited (first : ¬Balanced σ → FirstAnd n g)
    (hs : SupportRows n q I J) (hr : r ∈ I) (hw : 4 ≤ saving n q r)
    (ge : g.reads e) (ne : e ≠ q) (pe : PrivateWire n e ∨ (e ∈ n.X ∧ (n.d e = 1 ∨ e ∈ r))) :
    Resolved σ n a q g := by
  obtain ⟨H,L,ha⟩ := h.after_gate h.gate h.conj
  have pv := hs.pivot h.fit.run hr
  rcases pe with (⟨s,pe⟩ | ⟨he,one⟩) | ⟨hx,sole⟩
  · obtain ⟨k,st,fee⟩ := ha.omit_end hs hr h.arg ge ne pe
    have := h.basic.normal.wide _ pe.row
    unfold rowWeight at fee
    exact h.resolve first ha st (fee.mono (by omega)) (fee.mono (by omega))
  · have := ha.internal ge he one
    have := ha.staged_price pv h.arg
    exact h.resolve first ha (ha.staged pv) (by unfold Earns;omega) (by unfold Earns;omega)
  obtain ⟨k,st,fee⟩ := ha.omit_primary pv h.arg ge hx sole
  exact h.resolve first ha st (fee.mono (by omega)) (fee.mono (by omega))

theorem private_bound (hs : SupportRows n q I J) (hr : r ∈ I)
    (ge : g.reads e) (ne : e ≠ q) (pe : PrivateEnd n e r₂) :
    saving n q r + rowWeight n r₂ ≤ 7 := by
  obtain ⟨_,_,ha⟩ := h.after_gate h.gate h.conj
  obtain ⟨k,st,fee⟩ := ha.omit_end hs hr h.arg ge ne pe
  have := h.five ha st fee
  omega

end BlockSide
end KnuthNet
