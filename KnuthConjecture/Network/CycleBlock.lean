import KnuthConjecture.Network.TrioEnd

set_option autoImplicit false

/-! # Tight supports with one boundary column -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n : Net} {x : Bits} {Z : List Nat} {I J : Rows}
    {r : Row} {q w e : Nat} {r₂ : Row} {U : List Nat} {α : Int}

/-- The counting argument applies to a private exit of degree two as
well as to a branching exit of degree three. -/
structure CycleBlock (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (I J : Rows) : Prop
    extends MainCase σ n a where
  pack : Packed n
  rows : SupportRows n q I J
  width : I.flatten.length + 2 ≤ 3 * I.length + n.d q
  few : (places n.X I).length + 3 ≤ I.length + n.d q
  twice : ∀ i ∈ places n.X I, n.d i = 2
  many : ∃ X, X ⊆ places n.X I ∧ X.Nodup ∧ 3 ≤ X.length

namespace NarrowSupport
variable (h : NarrowSupport σ n a q I J r)
include h

theorem cycle_or_trio : CycleBlock σ n a q I J ∨ ∃ i j u s, Trio σ n a q i j u s := by
  have hd : 3 ≤ n.d q := by rw [h.three]; decide
  have thin (s) (he : s ∈ I) : rowWeight n s ≤ 3 + s.count q := by
    have := h.rows.count h.basic he
    have := h.equal _ he
    omega
  by_cases small : (places n.X I).length ≤ I.length
  · have := weight_sum n I q thin
    have := h.one
    obtain ⟨X,hx,nd,many,_⟩ := h.support h.rows hd
    exact .inl ⟨h.toMainCase,h.pack,h.rows,by omega,by omega,fun _ e =>
      h.heavy (places.mem.mp e).2 (places.mem.mp e).1,_,hx,nd,many⟩
  obtain ⟨s,hs,i,ir,ix,j,jr,jx,ne⟩ := primary_pair
    (fun _ e => h.basic.normal.distinct _ (h.rows.row e)) (Nat.lt_of_not_ge small)
  obtain ⟨u,ux,perm⟩ := h.quartet h.pack h.rows hd h.one thin hs ir ix jr jx ne
  exact .inr ⟨_,_,_,_,h.toMainCase,h.rows.pivot h.fit.run hs,perm,ix,jx,ux,
    fun _ e hx => h.heavy hx (List.mem_flatten.mpr ⟨_,hs,e⟩)⟩

end NarrowSupport

namespace CycleBlock
variable (h : CycleBlock σ n a q I J)
include h

theorem none : privateInputs n.X n.R n.P I.flatten = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i e
  obtain ⟨hi,hx,hd⟩ := privateInputs.mem.mp e
  change n.d i = 1 at hd
  have := h.twice i (places.mem.mpr ⟨hi,hx⟩)
  omega

theorem positive (hm : Minor n.Y I J U Z) (hu : q ∈ U)
    (low : blockCost n I U Z = 0 → (boundary Z I).length ≤ 2) :
    0 < blockCost n I U Z := by
  apply Int.lt_of_not_ge
  intro le
  obtain ⟨X,hx,nd,hl⟩ := h.many
  have ha := h.fit.atoms.subset (show places n.X I ⊆ n.X from fun _ e => (places.mem.mp e).2)
  obtain ⟨τ,e,_,pl,hf,_⟩ := choose_singles h.fit.inst ha _ (base σ)
  obtain ⟨ρ,T,V,S,Q,hh,hk,_⟩ := h.block h.rows.perm h.rows.iso hm hu pl (.inl hf)
  apply h.no_multi_step h.pack (hk.mono (by split <;> omega) (fun eq => by
    have := low (by split at eq <;> omega)
    omega))
    (fun _ e => (places.mem.mp (hx e)).2) nd hl (fun _ e => (hf _ (hx e)).restrict hh.dom)

theorem precise (hm : Minor n.Y I J U Z) (hu : q ∈ U) :
    (boundary Z I).length = 1 ∧ (places n.X I).length + 3 = I.length + n.d q ∧
    blockCost n I U Z = 1 := by
  have lin := ((Simplifies.refl h.fit.run.lin h.fit.run.holds).perm h.rows.perm).lin
  have hc : (places n.X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count lin h.rows.iso hm hu
  have ha := h.rows.price h.fit.run.lin h.basic hm hu
  rw [h.rows.allowance_eq,h.none,List.length_nil] at ha
  have := h.width
  have := h.few
  have le : 0 < allowance n.X I J n.P Z q 0 := by
    by_cases pos : 0 < allowance n.X I J n.P Z q 0
    · exact pos
    rw [h.rows.allowance_eq,h.none,List.length_nil] at pos ⊢
    have := h.positive hm hu (fun _ => by omega)
    omega
  rw [h.rows.allowance_eq,h.none,List.length_nil] at le
  have := h.positive hm hu (fun _ => by omega)
  omega

end CycleBlock

/-! ## Two private output rows reading the same auxiliary -/

theorem MainCase.double_exit (h : MainCase σ n a) (pack : Packed n)
    (hq : q ∈ n.Y) (he : PrivateEnd n e r) (hw : PrivateEnd n w r₂)
    (ew : e ≠ w) (hr : q ∈ r) (hs : q ∈ r₂) : n.d q ≤ 3 := by
  apply Nat.le_of_not_gt
  intro high
  have eq : n.d q = 4 := by have := h.four_aux pack hq; omega
  have ne : e ≠ q := by rintro rfl; have := he.degree; omega
  have nw : w ≠ q := by rintro rfl; have := hw.degree; omega
  have diff : r₂ ≠ r := fun f =>
    he.separate h.fit.run hw.aux hw.single ew (f ▸ hw.mem)
  obtain ⟨I,J,sup⟩ := h.fit.run.support hq
  have := h.three_rows pack sup eq
  have yr := sup.other he ne
  have ys := (List.mem_erase_of_ne diff).mpr (sup.other hw nw)
  have := List.count_pos_iff.mpr hr
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,ys,hs⟩)
  rw [Net.d,Net.L,List.count_append,sup.perm.flatten.count_eq,List.flatten_append,List.count_append,
    (List.perm_cons_erase yr).flatten.count_eq,List.flatten_cons,List.count_append] at eq
  omega

theorem MainCase.no_conditional (h : MainCase σ n a) (pack : Packed n) :
    NoConditional σ n a := by
  intro ρ W u i j q e w g r s K hc
  obtain ⟨hq,hd,hr,hs⟩ := hc.control
  have := h.double_exit pack hq hc.pair.left hc.pair.right hc.pair.ne hr hs
  omega

/-! ## Exact degrees and phase choices on a tight support -/

namespace CycleBlock
variable (h : CycleBlock σ n a q I J)
include h

theorem minor : ∃ U Z, Minor n.Y I J U Z ∧ q ∈ U :=
  h.rows.iso.minor (h.fit.run.lin.square.perm h.rows.perm) h.rows.aux

theorem internal (hm : Minor n.Y I J U Z) (hu : q ∈ U) (he : e ∈ U) (ne : e ≠ q) :
    n.d e = 3 := by
  obtain ⟨hb,hp,hc⟩ := h.precise hm hu
  rw [blockCost,h.none,List.length_nil] at hc
  have nd := (List.nodup_append.mp (hm.1.nodup_iff.mp h.fit.run.lin.square.cols)).1
  have many (i) (hi : i ∈ U.erase q) : 3 ≤ n.L.count i := by
    obtain ⟨hn,hu⟩ := nd.mem_erase_iff.mp hi
    have hy := hm.1.mem_iff.mpr (List.mem_append_left _ hu)
    apply h.basic.normal.branch i hy
    rw [h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append]
    have := h.rows.iso.two hy (hm.2.2.1 i hu) hn.symm
    omega
  have he' := (List.mem_erase_of_ne ne).mpr he
  have := many _ he'
  have := excess_count n.L (U.erase q) 3 many
  have := excess_count n.L (U.erase q) 2 (fun _ hl => Nat.le_trans (by decide : 2 ≤ 3) (many _ hl))
  have := excess_at (P := n.L) (d := 3) he'
  have := hm.2.1
  have := List.length_erase_of_mem hu
  have pay : 2 ≤ n.d q := h.basic.normal.paid q h.rows.aux
  rw [excess_erase _ _ hu] at hc
  unfold Net.d at *
  omega

theorem no_discount (pl : MeasuredPlan σ τ n.v (places n.X I) α 0)
    (hf : ∀ i ∈ places n.X I, Fixed τ.Dom (n.port i)) : α ≤ 0 := by
  apply Int.le_of_not_gt
  intro pos
  obtain ⟨U,Z,hm,hu⟩ := h.minor
  obtain ⟨hb,_,hc⟩ := h.precise hm hu
  obtain ⟨X,hx,nd,many⟩ := h.many
  obtain ⟨ρ,T,V,S,Q,hh,hk,_⟩ := h.block h.rows.perm h.rows.iso hm hu pl (.inl hf)
  exact h.no_multi_step h.pack (hk.mono (by omega) (by omega)) (fun _ e => (places.mem.mp
    (hx e)).2) nd many (fun _ e => (hf _ (hx e)).restrict hh.dom)

theorem prescribed (hx : σ.Dom x) :
    (places n.X I).Nodup ∧ ∃ τ, Sub σ τ ∧ τ.Dom x ∧
      MeasuredPlan σ τ n.v (places n.X I) 0 0 ∧
      ∀ i ∈ places n.X I, Fixed τ.Dom (n.port i) := by
  have ha := h.fit.atoms.subset (show places n.X I ⊆ n.X from fun _ e => (places.mem.mp e).2)
  obtain ⟨τ,e,hs,pl,hf,keep⟩ := choose_singles h.fit.inst ha x hx
  have cost := h.no_discount pl hf
  split at cost
  · have eq : e = 0 := by omega
    refine ⟨by assumption,_,hs,keep eq,?_,hf⟩
    rw [ite_eq_left (show (places n.X I).Nodup by assumption),eq] at pl
    exact pl
  omega

theorem unique : (places n.X I).Nodup := (h.prescribed (base σ)).1

theorem support : 3 ≤ (places n.X I).length ∧
    Same σ.Dom (n.port q) (par n.v (places n.X I)) := by
  obtain ⟨X,hx,nd,hl⟩ := h.many
  exact ⟨Nat.le_trans hl (nodup_length_le145 _ _ nd hx),
    h.fit.run.lin.isolate h.fit.run.holds h.rows.aux h.rows.perm h.rows.iso⟩

end CycleBlock

end KnuthNet
