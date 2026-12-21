import KnuthConjecture.Network.ThreeFlip

set_option autoImplicit false

/-! # Excluding the last support with one occurrence at degree four -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

variable {c e' : Nat} {W : List Nat}

theorem Family.unguarded {F : Int} (h : Family σ τ (fun _ => false) F)
    (hf : Frozen σ τ W) (hn : phi11 τ = 14 → ¬Relates τ τ.Re) :
    ExactFamily σ τ (fun _ => false) F W := by
  have tight := h.binding hn
  have act (i) := hf.choose (inst11_of_inst37 h.inst) h.sub.inst h.trail.subset (h.phases tight)
    (unitDir i)
  refine ⟨h,hf,tight,⟨?_,?_⟩,hn⟩
  · intro i hi
    obtain ⟨z,hz,hc,he⟩ := act i
    exact ⟨z,⟨hz,rfl,hc⟩,by simp [he _ hi,unitDir]⟩
  intro i hi j hj ne
  obtain ⟨z,hz,hc,he⟩ := act i
  exact ⟨z,⟨hz,rfl,hc⟩,by simp [he _ hi,he _ hj,unitDir,ne.symm]⟩

namespace TripleComparison
variable (h : TripleComparison σ τ ρ n a q i j u r)
include h

theorem protection : Protected σ ρ n.v n.X ((n.X.erase u).erase j) [a i,a j] := by
  intro p hp ne
  have ni : p ≠ a i := fun e => ne (by simp [e])
  have nj : p ≠ a j := fun e => ne (by simp [e])
  refine ⟨fun _ hl => h.one hp ni nj _ (real_of_mem h.inst hl),?_⟩
  intro k hk he
  have ep := (he.symm.trans (h.reads _ hk).2).name h.fit.inst (h.old hp) (h.reads _ hk).1
  have ku : k ≠ u := fun e => h.away hp (e ▸ ep)
  have kj : k ≠ j := fun e => nj (e ▸ ep)
  exact (List.mem_erase_of_ne kj).mpr ((List.mem_erase_of_ne ku).mpr hk)

theorem exterior (hr : Relates ρ [p,c,e']) :
    ∃ l ∈ ρ.Re, l ∉ [p,c,e'] ∧ l ∉ [a i,a j] := by
  have hh := h.family'
  have len : 5 ≤ ρ.Re.length := by
    have := rank_le hh.sub.inst (L := ρ.Re) (fun _ hz => hz.zero_of_real hh.clean)
    have := h.rank
    have := h.six
    apply Nat.le_of_not_gt
    intro small
    exact hr.not_free (independent_free hh.clean (by omega))
  apply Classical.byContradiction
  intro no
  have aux {w : Nat} (he : ∀ l ∈ ρ.Re, l ∈ [a i,a j] → l = w) : False := by
    have := nodup_length_le145 _ [w,p,c,e'] hh.clean.normal.Renodup (by
      intro l hl
      by_cases good : l ∈ [p,c,e']
      · exact List.mem_cons_of_mem _ good
      exact List.mem_cons.mpr (.inl (he _ hl
        (Classical.byContradiction fun e => no ⟨_,hl,good,e⟩))))
    simp at this
    omega
  rcases h.missing with hi | hj
  · apply aux (w := a j)
    intro l hl he
    exact List.mem_singleton.mp ((List.mem_cons.mp he).resolve_left (fun e =>
      hi (e ▸ h.second.trail.subset (hh.clean.normal.realSub _ hl))))
  apply aux (w := a i)
  intro l hl he
  exact (List.mem_cons.mp he).resolve_right (fun e =>
    hj (List.mem_singleton.mp e ▸ h.second.trail.subset (hh.clean.normal.realSub _ hl)))

theorem impossible (pack : Packed n) (hf : phi11 σ = 22 → FlipPair σ (a i) (a j)) : False := by
  have hh := h.family'
  have no := h.ordinary' hf
  obtain ⟨W,hw⟩ := Frozen.exists_list h.fit.inst ρ
  have hu := (hw.mem _ h.rotate.swap.real).mpr h.point
  obtain ⟨p,c,e,hr,he⟩ := (hh.unguarded hw no).match_at hu
  obtain ⟨S,P,step,fee⟩ := h.compare h.first h.match' h.second h.fixed
  obtain ⟨e1,e2⟩ := h.prices
  have diff : phi11 σ - phi11 ρ = 8 := by unfold bill at *;omega
  have := h.big
  obtain ⟨m,d,f,sh,hx,fee',zero,_,clear⟩ := h.shadow step.sub hh.clean (by omega)
    hh.rank no step.move (by unfold bill;omega)
  have protection : Protected σ ρ n.v n.X m.X [a i,a j] := hx ▸ h.protection
  have good : 16 ≤ phi11 ρ ∨ (ρ.Fp.length = 4 ∧ ρ.Re.length = 5 ∧ ¬Relates ρ ρ.Re) := by
    by_cases high : 16 ≤ phi11 ρ
    · exact .inl high
    have := phi_even11 ρ
    have small : phi11 ρ = 14 := by omega
    rcases (hh.residual.small (by omega)).2.1 with h | ⟨_,ha,hb⟩
    · have := h.1;omega
    exact .inr ⟨ha,hb,no small⟩
  obtain ⟨l,x,y,hm,hl⟩ := sh.matched fee' hh.rank good
    (show Matched σ ρ (fun _ => false) (a u) [p,c,e] from ⟨hr,he⟩)
  have safe (w) (hm : w ∈ [l,d x,d y]) : w ∉ [a i,a j] := by
    intro hw
    simp at hw
    rcases hw with rfl | rfl
    · exact h.avoids hl hm
    exact h.flip.avoids hl hm
  obtain ⟨w,hw,ne,hit⟩ := h.exterior hl.rel
  have outside := sh.outside_sign hh.sub (fun _ e => real_of_mem h.inst
    (h.old (hh.clean.normal.realSub _ e))) clear hm.direct hw (sh.single_sign protection hw hit) ne
  have un := sh.unread protection (hl.rel.real _ List.mem_cons_self)
    (safe _ List.mem_cons_self) hm.unread
  exact sh.conflict pack zero hh.sub (fun _ e => real_of_mem h.inst (h.old (hh.clean.normal.realSub _ e)))
    hm un (fun _ e => sh.single_sign protection (hl.rel.real _ e) (safe _ e))
    (fun _ hz => clear _ hz.1) outside (.inr ⟨_,h.rotate.swap.real,h.point,hl⟩)

end TripleComparison
theorem TripleRow.impossible (h : TripleRow σ n a q i j u r) (pack : Packed n) : False := by
  obtain ⟨_,_,_,hr,hf⟩ := h.order
  obtain ⟨_,_,hc⟩ := hr.restrict
  exact hc.impossible pack hf

theorem MainCase.three_rows (h : MainCase σ n a) (pack : Packed n) (hs : SupportRows n q I J)
    (hd : n.d q = 4) : I.flatten.count q = 3 := by
  have he := (hs.iso.odd hs.aux).mpr rfl
  have big : I.flatten.count q ≠ 1 := by
    intro e
    obtain ⟨_,_,_,_,ht⟩ := (show SingleOccurrence σ n a q I J from ⟨h,pack,hs,hd,e⟩).triple
    exact ht.impossible pack
  rw [Net.d,Net.L,List.count_append,hs.perm.flatten.count_eq,
    List.flatten_append,List.count_append] at hd
  omega

theorem MainCase.three_aux (h : MainCase σ n a) (pack : Packed n) (hq : q ∈ n.Y)
    (hp : 2 ≤ n.P.count q) : n.d q ≤ 3 := by
  have := h.four_aux pack hq
  obtain ⟨I,J,hs⟩ := h.fit.run.support hq
  apply Nat.le_of_not_gt
  intro hi
  have he : n.d q = 4 := by omega
  have := h.three_rows pack hs he
  rw [Net.d,Net.L,List.count_append,hs.perm.flatten.count_eq,
    List.flatten_append,List.count_append] at he
  omega

#print axioms MainCase.three_aux

end KnuthNet
