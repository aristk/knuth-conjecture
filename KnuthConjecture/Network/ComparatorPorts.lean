import KnuthConjecture.Network.ReducedThree

set_option autoImplicit false

/-! # Three different answers cannot pass through a single bit -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}
variable {U W B T : List Nat} {v u w : Bits} {c : Bool}

namespace ReducedThree
variable (h : ReducedThree σ τ n a q l p i j k U W)
include h

theorem names : p ≠ q ∧ (U ++ n.Y).Nodup ∧ p ∉ U ++ n.Y ∧ q ∉ U ++ n.Y := by
  have hn := (h.inputs.append_right n.Y).nodup_iff.mp h.run.lin.names
  simp only [List.cons_append,List.nodup_cons,List.mem_cons,not_or] at hn
  exact ⟨hn.1.1,hn.2.2,hn.1.2,hn.2.1⟩

theorem mem (w) : w ∈ U ++ n.Y ↔ w ∈ n.U ∧ w ∉ [p,q] := by
  have hn := h.names
  rw [Net.U,(h.inputs.append_right n.Y).mem_iff]
  simp only [List.cons_append,List.mem_cons,List.mem_nil_iff,or_false,not_or]
  grind

theorem base_lin : Lin U n.Y n.R [] := by
  refine ⟨h.names.2.1,?_,by simp,h.run.lin.square⟩
  intro t ht
  exact (h.mem _).mpr ⟨h.run.lin.rows _ ht,by
    simp;exact ⟨fun e => h.external.1 (e ▸ ht),fun e => h.external.2 (e ▸ ht)⟩⟩

theorem mixed_zero (hw : target τ w = true) (b) : mixed τ l b w = false := by
  rw [target_iff (inst11_of_inst37 h.clean)] at hw
  unfold mixed
  cases xor (l w) b <;> simp [signZ] <;> omega

theorem mixed_nonzero (hw : target τ w = false) :
    mixed τ l false w ≠ mixed τ l true w := by
  have no := Bool.eq_false_iff.mp hw
  unfold Ne at no
  rw [target_iff (inst11_of_inst37 h.clean)] at no
  cases e : l w <;> simp [mixed,e,signZ] <;> omega

theorem apart (hp : (refs n.G n.o).count p = 1) (hq : (refs n.G n.o).count q = 1) :
    KnuthNet.Apart [p,q] n.G := by
  intro g hg ga gb
  have ne := h.different g hg
  have i : g.reads p ∧ g.reads q := by
    simp at ga gb
    unfold Box.reads
    grind
  have sp := sole_of_count hg i.1 hp
  have sq := sole_of_count hg i.2 hq
  obtain ⟨e,f,choose⟩ := h.choices
  obtain ⟨F,hF⟩ := Box.table (h.run.sound _ hg)
  let r (b c : Bool) := if g.a = p then F (xor e b) (xor f c) else F (xor f c) (xor e b)
  have read (u) (b c : Bool) (a : n.v u p = xor e b) (d : n.v u q = xor f c) :
      F (n.v u g.a) (n.v u g.b) = r b c := by
    rcases Box.inputs i.1 i.2 h.names.1 with ⟨x,y⟩ | ⟨x,y⟩
    · simp [r,x,y,a,d]
    simp [r,x,y,a,d,h.names.1.symm]
  have sep (w) (hw : τ.Dom w) (b c d t : Bool)
      (no : response τ l b c w ≠ response τ l d t w) : r b c ≠ r d t := by
    obtain ⟨x,hx,xp,xq,xu,ex⟩ := choose b c w hw
    obtain ⟨y,hy,yp,yq,yu,ey⟩ := choose d t w hw
    have hu := h.base_lin.agree h.run.holds hx hy (fun i hi => (xu _ hi).trans (yu _ hi).symm)
    have diff : n.v x n.o ≠ n.v y n.o :=
      fun h0 => no (ex.trans ((h.run.result.agree hx hy h0).trans ey.symm))
    intro eq
    refine sp.change sq h.run.chain h.run.sound hx hy ?_ diff (hF.agree hx hy ?_)
    · intro a ha e
      exact Classical.byContradiction (fun n => e (hu a ((h.mem _).mpr ⟨ha,by simpa using n⟩)))
    exact (read _ _ _ xp xq).trans (eq.trans (read _ _ _ yp yq).symm)
  obtain ⟨w,hw,he⟩ := reaches h.varies true
  obtain ⟨u,hu,ho⟩ := reaches h.varies false
  have hn (c) := sep w hw true false false c (by simp [response,he,h.mixed_zero he])
  have hd := sep u hu false false false true (h.mixed_nonzero ho)
  exact hd ((Bool.eq_not_of_ne (hn false).symm).trans (Bool.eq_not_of_ne (hn true).symm).symm)

#print axioms apart
end ReducedThree
end KnuthNet
