import KnuthConjecture.Network.TriangleTransmission

set_option autoImplicit false

/-! # Where the surviving input positions at a pivot can originate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

theorem subU : (n.dropPivot q r).U ⊆ n.U := by
  intro i hi
  apply h.row.names.mem_iff.mpr
  rcases List.mem_append.mp hi with hi | hi
  · rcases List.mem_cons.mp hi with eq | hi
    · exact List.mem_append_left _ (List.mem_cons.mpr (.inl eq))
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (mem_omit.mp hi).1)
  exact List.mem_append_right _ hi

theorem no_pair : NoPair n.R :=
  h.opt.no_pair (nonconstant h.inst (by have := h.big;omega)) h.basic.normal

theorem origin (ha : A ∈ k.G) : ∃ g ∈ n.G, g.image f = some A :=
  List.mem_filterMap.mp (h.gates ▸ ha : A ∈ rewrite f n.G)

theorem identity (hi : i ∈ k.X) : f i = some i :=
  h.trace.identity _ (h.glue.inputs ▸ hi)

theorem mark : f q = none := (h.trace.marks q
  (List.mem_append_left _ List.mem_cons_self)).mpr List.mem_cons_self

theorem unique_mark (he : e ∈ (n.dropPivot q r).U ++ ids n.G) (ef : f e = none) : e = q := by
  rcases List.mem_append.mp he with he | he
  · exact List.mem_singleton.mp ((h.trace.marks _ he).mp ef)
  exact (h.run.chain.no_mark h.trace.action h.distinct (fun _ hg =>
    Bool.eq_false_iff.mpr fun e => by have := bonus.block (G := n.G) hg e n.o; have := h.zero; omega)
    (q := q) (fun _ hu he => List.mem_singleton.mp ((h.trace.marks _ hu).mp he)) e he ef).elim

theorem packed_at (pack : Packed n) (hg : g ∈ n.G) (hr : g.reads q) (he : g.reads e)
    (hu : e ∈ n.U) (ne : e ≠ q) : False := by
  have uq : q ∈ n.U := List.mem_append_right _ h.aux
  refine h.no_and ⟨_,hg,pack _ hg ?_ ?_,hr⟩
  all_goals rcases Box.inputs he hr ne with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,hu,uq]

theorem initial (pack : Packed n) (he : e ∈ refs n.G n.o) (hi : i ∈ k.X)
    (ef : f e = some i) : e ∈ (n.dropPivot q r).U := by
  have ui : i ∈ (n.dropPivot q r).U :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (h.inputs ▸ hi))
  apply h.run.chain.no_transmission h.trace.action ui _ (fun _ e _ => e)
    e (h.run.chain.cover _ he) ef
  intro g hg x gx ex ux y gy ey
  have eq := h.unique_mark (h.run.chain.cover _ (gy.refs hg _)) ey
  subst y
  exact h.packed_at pack hg gy gx (h.subU ux) (by intro eq;rw [eq,h.mark] at ex;contradiction)

theorem route (pack : Packed n) (he : e ∈ refs n.G n.o) (hi : i ∈ k.X)
    (ef : f e = some i) (ne : e ≠ i) : Correction n q r i e := by
  refine ⟨(h.mem hi).1,h.trace.pair_of_width (fun L hl =>
    (single_width h.basic q L (List.mem_of_mem_erase hl)).2) ?_ (h.initial pack he hi ef) ef ne⟩
  exact fun _ hl _ hs => h.no_pair _ (List.mem_of_mem_erase hl) _ (List.mem_of_mem_erase hs)

theorem mounted (hm : Mounted (cut11 σ t p false) k a u i j) (b) :
    Mounted (cut11 σ t p b) k a u i j :=
  {hm with direct := (h.full false).transfer_direct (h.full b) hm.direct}

theorem shifted (pack : Packed n) (hm : Mounted (cut11 σ t p false) k a u i j)
    (ha : A ∈ k.G) (aj : A.reads j) (hg : g ∈ n.G) (im : g.image f = some A)
    (hc : g.conj = true) (ge : g.reads e) (ei : f e = some i) : Correction n q r i e := by
  apply h.route pack (ge.refs hg _) hm.left ei
  rintro rfl
  obtain ⟨d,hd⟩ := Box.blocked_value (h.fit.run.sound _ hg) hc ge
  obtain ⟨c,phase⟩ := h.reads.phase_sign (h.mem hm.left).1
  have bad (b) : xor c (triple (cut11 σ t p b) u (a e) (a j)) ≠ d := by
    intro eq
    apply (h.mounted hm b).transmits (h.eq b) ha aj
    rw [Net.port,h.value',← (Box.of_image im).2.2.1]
    apply hd.restrict
    rintro x ⟨hx,he⟩
    have hs := (h.sub b).dom _ hx
    have sign : signBit (cut11 σ t p b) x (a e) = signBit σ x (a e) := by
      unfold signBit xorDir
      rw [(h.full b).signs _ ((h.full b).perm.mem_iff.mp
        (h.read_real (List.mem_map_of_mem (h.mem hm.left).1)))]
    exact ⟨hs,by rw [phase _ hs,← sign,he,eq]⟩
  have ht := bad (!false)
  rw [(h.full false).opposite (h.full (!false)) hm.direct.rel] at ht
  have := bad false
  rw [Bool.xor_not] at ht
  exact ht (by rw [Bool.eq_not_of_ne this,Bool.not_not])

end TwinPivot
#print axioms TwinPivot.shifted
end KnuthNet
