import KnuthConjecture.Network.ControlInputs

set_option autoImplicit false

/-! # Affine and blocked control signals on the two comparison sides -/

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

theorem difference_eq : Same σ.Dom (n.port q) (difference a i j b) :=
  h.toRowPair.output.trans (Same.of_phase (b := b) fun v _ => by simp [difference])

theorem signed_input (hx : x ∈ n.X) : Same σ.Dom (n.port x) (fun v => signBit σ v (a x)) := by
  obtain ⟨_,hh⟩ := h.reads.phase_sign hx
  exact Same.of_phase hh

theorem input_phase (pack : Packed n) (hc : C ∈ n.G) (im : C.image (merged f i j) = some A)
    (ha : A ∈ k.G) (ac : A.conj = true) (ce : C.reads e) (hx : x ∈ k.X)
    (ex : merged f i j e = some x) :
    ∃ s : Bool, (k.d x ≠ 1 → s = true) ∧ (s = true → Correction n q r x e) ∧
      Same σ.Dom (n.port e) (fun v => xor (difference a i j b v && s) (signBit σ v (a x))) := by
  have key := h.signed_input (h.before hx).1
  rcases (h.primary_route pack hc im ha ac ce hx ex).2 with ⟨rfl,hd⟩ | he
  · exact ⟨false,fun ne => (ne hd).elim,by simp,by simpa using key⟩
  refine ⟨true,fun _ => rfl,fun _ => he,?_⟩
  simp only [Bool.and_true]
  exact (he.signal h.fit.run).trans (h.difference_eq.xor key)

theorem mixer_phase (hx : x ∈ k.X) (hy : y ∈ k.X) (he : e ∈ n.Y)
    (eq : Same τ.Dom (n.port e) (fun v => xor (n.v v x) (n.v v y))) :
    ∃ s : Bool, Same σ.Dom (n.port e)
      (fun v => xor (difference a i j b v && s) (xor (n.v v x) (n.v v y))) := by
  let t v := xor (n.v v x) (n.v v y)
  have lin := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds
  have ae : Affine σ.Dom (n.port e) := lin _ (List.mem_append_right _ he)
  have at' : Affine σ.Dom t := (lin _ (List.mem_append_left _ (h.before hx).1)).xor
    (lin _ (List.mem_append_left _ (h.before hy).1))
  have fixed : Fixed (cut11 σ (xor11 (a i) (a j)) p b).Dom (fun v => xor (n.port e v) (t v)) :=
    h.cmp.chart ▸ eq
  rcases Affine.on_half h.cmp.linear (ae.xor at') h.fit.inst h.cmp.pivot
    (bne_iff_ne.mpr h.cmp.different) fixed with old | shift
  · refine ⟨false,?_⟩
    simp only [Bool.and_false,Bool.false_xor]
    exact old
  obtain ⟨d,hp⟩ := (shift.trans (h.toRowPair.output.symm.trans h.difference_eq)).phase
  refine ⟨true,Same.of_phase (b := d) fun v hv => ?_⟩
  have eq := hp v hv
  change xor (n.port e v) (xor (n.v v x) (n.v v y)) = _ at eq
  rw [Bool.and_true,← Bool.xor_assoc,← eq]
  simp

theorem control_phase (pack : Packed n) (cr : Corrected n q r x) (hc : c ∈ k.Y)
    (hx : x ∈ k.X) (hy : y ∈ k.X)
    (val : Same τ.Dom (k.port c) (fun v => xor (k.v v x) (k.v v y)))
    (he : e ∈ n.U ++ ids n.G) (ef : merged f i j e = some c) :
    ∃ stop s, (stop = false → e ∈ n.Y) ∧ Same σ.Dom (n.port e)
      (fun v => controlBit stop s (difference a i j b v) (xor (signBit σ v (a x)) (signBit σ v (a y)))) := by
  have eq : Same τ.Dom (n.port e) (fun v => xor (n.v v x) (n.v v y)) := by
    have hu : e ∈ (n.turn q r).U ++ ids (n.turn q r).G :=
      (h.turn.names.append_right (ids n.G)).mem_iff.mp he
    have hs := h.trace.faithful e hu
    rw [h.to_aux hc ef] at hs
    rw [Net.port,h.total] at val
    exact hs.trans val
  have bits := (h.signed_input (h.before hx).1).xor (h.signed_input (h.before hy).1)
  rcases h.control_input pack cr hc he ef with ⟨he,_⟩ | ⟨T,ht,ac,tq,_,rfl⟩
  · obtain ⟨s,hs⟩ := h.mixer_phase hx hy he eq
    refine ⟨false,s,fun _ => he,hs.trans (((Same.refl _ _).xor bits).trans ?_)⟩
    apply Same.of_eq
    intro v _
    cases hd : difference a i j b v <;> simp [controlBit]
  obtain ⟨d,hd⟩ := (eq.trans (bits.restrict h.cmp.sub.dom)).phase
  obtain ⟨l,hl⟩ := h.blocks ht ac tq
  refine ⟨true,xor d l,by simp,Same.of_phase (b := d) fun v hv => ?_⟩
  by_cases ee : xor11 (a i) (a j) v = b
  · simpa [difference,ee,controlBit] using hd _ ((h.cmp.dom _).mpr ⟨hv,ee⟩)
  have ne := Bool.eq_not_of_ne ee
  simp [difference,ne,controlBit,hl _ ⟨hv,ne⟩]

end PairTrace
end KnuthNet
