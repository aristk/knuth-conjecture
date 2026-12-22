import KnuthConjecture.Network.CorrectionCount

set_option autoImplicit false

/-! # Linear changes away from the comparison plane -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem common (he : e ∈ n.U) (ex : merged f i j e = some x) :
    x ∈ z.U ∧ Same τ.Dom (n.port e) (n.port x) := by
  obtain ⟨l,ef,rfl⟩ := merged.name.mp ex
  have he' := h.turn.names.mem_iff.mp he
  have hl := h.trace.arrives _ he' _ ef
  have hs := h.trace.faithful e (List.mem_append_left _ he')
  rw [ef] at hs
  by_cases eq : l = j
  · subst l
    have same : Same τ.Dom (n.port i) (n.port j) := by rw [h.cmp.chart];exact h.clash b
    simp only [replaceName,ite_true]
    exact ⟨List.mem_append_left _ (by rw [h.rename.inputs,h.old];exact (List.mem_erase_of_ne h.ne).mpr h.left),Same.trans hs same.symm⟩
  rw [replaceName,ite_eq_right eq]
  refine ⟨?_,hs⟩
  rw [Net.U,h.rename.inputs,h.rename.aux,List.mem_append,List.mem_erase_of_ne eq]
  exact List.mem_append.mp hl

theorem same_change (hv : σ.Dom v) (hw : σ.Dom v') (he : e ∈ n.U)
    (hu : τ.Dom w) (hz : τ.Dom (xorDir w (xorDir v v'))) :
    xor (n.v v e) (n.v v' e) = xor (n.v w e) (n.v (xorDir w (xorDir v v')) e) := by
  have hu' := h.cmp.sub.dom _ hu
  have hz' := h.cmp.sub.dom _ hz
  refine h.fit.run.lin.unique (x := xorDir (n.v v) (n.v v'))
    (y := xorDir (n.v w) (n.v (xorDir w (xorDir v v')))) ?_ ?_ e he
  · intro l hl
    have hr := (h.reads _ hl).2
    exact (hr.diff hv hw).trans ((by simp [coord,xorDir] :
      xor (coord (a l) v) (coord (a l) v') = xor (coord (a l) w)
        (coord (a l) (xorDir w (xorDir v v')))).trans (hr.diff hu' hz').symm)
  exact fun _ hr => (h.fit.run.holds.diff hv hw hr).trans
    (h.fit.run.holds.diff hu' hz' hr).symm

theorem equal_at (P : Nat → Prop)
    (rows : ∀ L ∈ k.R, ∀ i ∈ L, P i → ∀ j ∈ L, P j)
    (hv : σ.Dom v) (hw : σ.Dom v')
    (hd : xor11 (a i) (a j) v = xor11 (a i) (a j) v')
    (same : ∀ l ∈ k.X, ¬P l → v (a l) = v' (a l))
    (he : e ∈ n.U) (ex : merged f i j e = some x)
    (hx : x ∈ refs k.G k.o) (np : ¬P x) : n.v v e = n.v v' e := by
  obtain ⟨ux,hs⟩ := h.common he ex
  have ux' := (List.mem_append.mp (h.eq.fit.run.chain.cover _ hx)).resolve_right
    (by rw [h.gates];exact h.optimal.run.chain.sep ux)
  have hz := h.cmp.on_plane (difference_direction hv hw) (by
    simp only [xor11,xorDir] at hd ⊢
    rw [xor_exchange,hd,Bool.xor_self])
  have hu := base τ
  have hw' := dom_translate hu hz
  have eq := h.eq.fit.run.enclosed P rows hu hw' (by
    intro l hl pl
    exact bxor_false145 ((h.eq.reads.delta hz hu _ hl).trans
      (by simp [xorDir,same _ hl pl]))) x ux' np
  rw [h.total] at eq
  apply bxor_false145
  rw [h.same_change hv hw he hu hw',show n.v τ.x0 e = _ from hs.agree hu hw' eq,Net.port,wire,Bool.xor_self]


theorem observe (P : Nat → Prop)
    (rows : ∀ L ∈ k.R, ∀ i ∈ L, P i → ∀ j ∈ L, P j)
    (out : ¬P k.o) (hv : σ.Dom v) (hw : σ.Dom v')
    (hd : xor11 (a i) (a j) v = xor11 (a i) (a j) v')
    (same : ∀ l ∈ k.X, ¬P l → v (a l) = v' (a l))
    (step : ∀ A ∈ k.G, ¬P A.dst → ∀ l, A.reads l → P l → n.v v A.dst = n.v v' A.dst) :
    target σ v = target σ v' := by
  classical
  let seen l := l = q ∨ ∃ x, merged f i j l = some x ∧ x ∈ refs k.G k.o ∧ ¬P x
  have eq : n.v v q = n.v v' q := h.toRowPair.output.agree hv hw hd
  refine h.fit.run.result.agree hv hw
    (h.fit.run.chain.observe (fun l => ¬seen l) ?_ ?_ ?_)
  · intro l hl hh
    rcases Classical.byContradiction hh with rfl | ⟨x,ex,hx,px⟩
    · exact eq
    exact h.equal_at P rows hv hw hd same hl ex hx px
  · intro C hc hh ih
    rcases Classical.byContradiction hh with cq | ⟨x,ex,hx,px⟩
    · rw [cq];exact eq
    have act := h.trace.action C hc
    obtain ⟨_,tab⟩ := Box.table (h.fit.run.sound _ hc)
    have use (ha : seen C.a) (hb : seen C.b) : n.v v C.dst = n.v v' C.dst :=
      tab.agree hv hw (by rw [ih _ (.inl rfl) (fun h => h ha),ih _ (.inr rfl) (fun h => h hb)])
    by_cases read : C.reads q
    · have act' : merged f i j C.dst = merged f i j C.a ∨ merged f i j C.dst = merged f i j C.b := by
        have mark := h.mark
        rcases read with e | e <;> unfold Box.step at act <;> unfold merged <;>
          rw [← e,mark] at act ⊢
        · cases el : f C.b <;> rw [el] at act <;> simp only at act <;> grind
        · cases el : f C.a <;> rw [el] at act <;> simp only at act <;> grind
      have ne : merged f i j q ≠ some x := by simp [merged,h.mark]
      rcases read with e | e
      · exact use (.inl e.symm) (.inr ⟨_,(act'.resolve_left (by rw [← e,ex];exact Ne.symm ne)).symm.trans ex,hx,px⟩)
      exact use (.inr ⟨_,(act'.resolve_right (by rw [← e,ex];exact Ne.symm ne)).symm.trans ex,hx,px⟩) (.inl e.symm)
    obtain ⟨u,t,ea,eb,hm⟩ := h.trace.image h.run.chain h.diff h.zero hc read
    have hk : replaceBox i j {C with a := u, b := t} ∈ k.G := by
      rw [h.gates,h.rename.gates]
      exact List.mem_map_of_mem hm
    have ed : f C.dst = some C.dst := by simpa [Box.step,ea,eb] using act
    have ne : C.dst ≠ j := by
      intro e
      exact h.fit.run.chain.sep (List.mem_append_left _ h.right)
        (e ▸ List.mem_map_of_mem (f := Box.dst) hc)
    have pd : ¬P C.dst := by simp [merged,ed,replaceName,ne] at ex; exact ex.symm ▸ px
    by_cases pa : P (replaceName i j u)
    · exact step (replaceBox i j {C with a := u, b := t}) hk pd _ (.inl rfl) pa
    by_cases pb : P (replaceName i j t)
    · exact step (replaceBox i j {C with a := u, b := t}) hk pd _ (.inr rfl) pb
    exact use (.inr ⟨_,merged.name.mpr ⟨_,ea,rfl⟩,(box_refs hk k.o).1,pa⟩)
      (.inr ⟨_,merged.name.mpr ⟨_,eb,rfl⟩,(box_refs hk k.o).2,pb⟩)
  · intro no;apply no
    exact .inr ⟨_,merged.name.mpr ⟨_,h.trace.output,(h.output.trans h.rename.output).symm⟩,
      answer_ref _ _,out⟩

end PairTrace
end KnuthNet
