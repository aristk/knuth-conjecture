import KnuthConjecture.Network.ConditionalTrace

set_option autoImplicit false

/-! # A complement labelling of the tail would have at most one defect -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

namespace ConditionalTrace
variable (h : ConditionalTrace σ ρ n a W u i j q e d g r s K m k f)
include h

local notation "N" => n.condTail i j e d g K

theorem apart : KnuthNet.Apart [g.dst] (n.G.erase g) :=
  fun _ ha ea eb => h.distinct_gate _ ha
    ((List.mem_singleton.mp ea).trans (List.mem_singleton.mp eb).symm)

theorem unchecked {w : Bits} (hx : ρ.Dom x) (hy : ρ.Dom y) (hw : Labels k w)
    (diff : ∀ i ∈ k.X, xor (k.v x i) (k.v y i) = w i)
    (ha : A ∈ n.G.erase g) (hc : A.conj = true) (hn : ¬A.reads g.dst) :
    n.v x A.a = n.v y A.a ∧ n.v x A.b = n.v y A.b := by
  obtain ⟨l,t,el,et,hm⟩ := h.trace.image h.tail_run.chain h.distinct_gate h.zero ha hn
  have hk : {A with a := l, b := t} ∈ k.G := by rw [h.glue.gates];exact hm
  obtain ⟨hl,ht⟩ := (hw.gates _ hk).2 hc
  obtain ⟨rl,rt⟩ := box_refs hk k.o
  have eq (s l) (hs : s ∈ refs (n.G.erase g) n.o) (he : f s = some l)
      (hl : l ∈ refs k.G k.o) (hz : w l = false) : n.v x s = n.v y s := by
    have hh := bxor_false145 ((hw.diff h.eq.fit.run hx hy diff _
      (h.eq.fit.run.chain.cover _ hl)).trans hz)
    rw [h.value] at hh
    have hf := h.trace.faithful s (h.tail_run.chain.cover _ hs)
    rw [he] at hf
    exact hf.agree hx hy hh
  exact ⟨eq _ _ (box_refs ha n.o).1 el rl hl,eq _ _ (box_refs ha n.o).2 et rt ht⟩

theorem no_la (hb : Balanced σ) : ¬LA k := by
  rintro ⟨w,hw,input,_⟩
  have hx := base ρ
  have hx' := h.sub _ hx
  obtain ⟨y,hy',eq,flip⟩ := complement h.fit.inst hb hx'
  have hy : ρ.Dom y := by
    obtain ⟨_,hm⟩ := h.mobile
    obtain ⟨_,hi,hj⟩ := (h.equal.dom _).mp hx
    refine (h.equal.dom _).mpr ⟨hy',?_⟩
    simp [signBit,xorDir] at hi hj
    simp [signBit,xorDir,flip _ hm.real.1,flip _ hm.real.2.1,flip _ hm.real.2.2,hi,hj]
  let v := xorDir (n.v ρ.x0) (n.v y)
  have old (l) (hl : l ∈ n.X) : v l = true := by
    apply ((h.reads _ hl).2.diff hx' hy').trans
    simp [coord,flip _ (h.read_real (List.mem_map_of_mem hl))]
  have diff (l) (hl : l ∈ k.X) : xor (k.v ρ.x0 l) (k.v y l) = w l := by
    rw [h.value,input _ hl];exact old _ (h.mem hl).1
  have part : PartialLabels n v (fun A => A.conj = true ∧ A.reads g.dst) := by
    refine ⟨old,(h.fit.run.result.diff hx' hy').symm.trans (by rw [eq,Bool.xor_self]),
      fun _ e => h.fit.run.holds.diff hx' hy' e,?_⟩
    intro A ha hn
    apply Box.valid_of_diff (h.fit.run.sound _ ha) hx' hy'
    intro hc
    by_cases ne : A = g
    · subst A
      have same (l) (hl : g.reads l) : n.v ρ.x0 l = n.v y l := by
        rcases h.pair.one.pair h.pair.two h.pair.ne hl with rfl | rfl
        · exact h.fixed.eq hx hy
        exact h.swap.fixed.eq hx hy
      exact ⟨same _ (.inl rfl),same _ (.inr rfl)⟩
    exact h.unchecked hx hy hw diff ((List.mem_erase_of_ne ne).mpr ha) hc (fun e => hn ⟨hc,e⟩)
  obtain ⟨A,ha,⟨hc,ar⟩,bad⟩ := h.defect hb part
  have ne : A ≠ g := fun eq => h.fresh (ar.mem (eq.symm ▸ h.pair.gate.left) (eq.symm ▸ h.pair.gate.right))
  have hm := (List.mem_erase_of_ne ne).mpr ha
  have sole := sole_of_count hm ar h.count
  have hw' : PartialLabels n v (· = A) := by
    refine {part with valid := ?_}
    intro B hB hn
    apply part.valid _ hB
    rintro ⟨_,br⟩
    have eb : B ≠ g := by
      intro eb;subst B;exact h.fresh (br.mem h.pair.gate.left h.pair.gate.right)
    exact hn (sole.only _ ((List.mem_erase_of_ne eb).mpr hB) br)
  have no := h.trace.no_fix h.tail_run.chain h.apart h.zero
    (List.mem_append_left _ List.mem_cons_self) hm ar List.mem_cons_self
  have op := Op.restrict (h.fit.run.sound _ ha) h.sub
  have even : v g.dst = false := by
    have e : n.v ρ.x0 g.dst = n.v y g.dst := h.result.eq hx hy
    simp [v,xorDir,e]
  rcases ar with ea | eb
  · rw [← ea] at op
    have hp : v A.dst = v A.b := ((op.fixed_left h.result).resolve_left no).diff hx hy
    have odd : v A.b = true := by
      apply Classical.byContradiction
      intro ne
      have e := Bool.eq_false_iff.mpr ne
      exact bad (by simp [Box.valid,← ea,even,hp,e])
    exact h.one_defect hb hw' ha hc (.inl ea) (.inr rfl) even odd (hp.trans odd)
  rw [← eb] at op
  have hp : v A.dst = v A.a := ((op.swap.fixed_left h.result).resolve_left no).diff hx hy
  have odd : v A.a = true := by
    apply Classical.byContradiction
    intro ne
    have e := Bool.eq_false_iff.mpr ne
    exact bad (by simp [Box.valid,← eb,even,hp,e])
  exact h.one_defect hb hw' ha hc (.inr eb) (.inl rfl) even odd (hp.trans odd)

end ConditionalTrace
#print axioms ConditionalTrace.no_la
end KnuthNet
