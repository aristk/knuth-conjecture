import KnuthConjecture.Network.TwinPhase

set_option autoImplicit false

/-! # Linear controls on the two faces of a pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

local notation "F" => cut11 σ t p false


theorem row_mixer (pack : Packed n) (hi : i ∈ k.X) (hj : j ∈ k.X) (ne : i ≠ j)
    (hm : Mixer k i j c) (no : ∀ A ∈ k.G, A.dst = c → A.conj = true → A.reads i → A.reads j → False) :
    c ∈ k.Y ∧ ∃ L ∈ k.R, L.Perm [i,c,j] := by
  rcases hm with ⟨A,ha,eq,ai,aj⟩ | ⟨L,hl,el⟩
  · obtain ⟨g,hg,im⟩ := h.origin ha
    obtain ⟨l,gl,ef⟩ := Box.reads.preimage im ai
    obtain ⟨d,gd,df⟩ := Box.reads.preimage im aj
    have ul := h.subU (h.initial pack (gl.refs hg _) hi ef)
    have ud := h.subU (h.initial pack (gd.refs hg _) hj df)
    have lr : l ≠ d := fun e => ne (Option.some.inj (ef.symm.trans (e ▸ df)))
    apply (no A ha eq _ ai aj).elim
    rw [← (Box.of_image im).2.2.2]
    rcases Box.inputs gl gd lr with ⟨a,b⟩ | ⟨a,b⟩ <;> apply pack g hg <;> simp [a,b,ul,ud]
  have run := (h.eq false).fit.run
  obtain ⟨l,hum,mem,_⟩ := (run.lin.square.perm (List.perm_cons_erase hl)).pick
  have := el.mem_iff.mp mem
  simp [run.lin.sep hi hum |>.symm,run.lin.sep hj hum |>.symm] at this
  exact ⟨this ▸ hum,_,hl,el⟩

theorem aux_old (hy : c ∈ k.Y) : c ∈ (n.dropPivot q r).U := by
  obtain ⟨l,hl,cl⟩ := List.mem_flatten.mp (h.trace.run.lin.square.det.mem (h.glue.subset hy))
  obtain ⟨j,hj,_⟩ := h.trace.reduction
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp (hj.shape.mem_iff.mp hl)
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp cl
  have sub (L) (hl : L ∈ (n.dropPivot q r).R.map (omitNames [q])) : L ⊆ (n.dropPivot q r).U := by
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hl
    exact fun _ e => h.run.lin.rows _ (List.mem_flatten.mpr ⟨_,hs,(mem_omit.mp e).1⟩)
  exact hj.closed (fun x => x ∈ (n.dropPivot q r).U) (fun _ h _ _ _ _ => sub _ h)
    _ (sub _ (List.mem_filter.mp hL).1 he)

theorem pre_aux (pack : Packed n) (hc : c ∈ k.Y) (he : e ∈ refs n.G n.o) (ef : f e = some c) :
    e ∈ n.Y ∧ e ≠ q ∧ (e = c ∨ ∃ L ∈ n.R, L.Perm [q,e,c]) := by
  have hu : e ∈ (n.dropPivot q r).U := by
    apply h.run.chain.no_transmission h.trace.action (h.aux_old hc) _ (fun _ e _ => e)
      e (h.run.chain.cover _ he) ef
    intro g hg x gx ex ux y gy ey
    have eq := h.unique_mark (h.run.chain.cover _ (gy.refs hg _)) ey
    subst y
    exact h.packed_at pack hg gy gx (h.subU ux) (by intro eq;rw [eq,h.mark] at ex;contradiction)
  have ne : e ≠ q := by intro eq;rw [eq,h.mark] at ef;contradiction
  refine ⟨?_,ne,?_⟩
  · rcases List.mem_append.mp hu with hm | hm
    · have old := (List.mem_cons.mp hm).resolve_left ne
      have ei := h.trace.identity _ (h.old.symm ▸ old)
      exact (h.trace.run.lin.sep (h.old.symm ▸ old) (h.glue.subset hc)
        (Option.some.inj (ei.symm.trans ef))).elim
    exact List.mem_of_mem_erase hm
  by_cases neq : e = c
  · exact .inl neq
  right
  obtain ⟨L,hL,eq⟩ := h.trace.pair_of_width (fun L hl =>
    (single_width h.basic q L (List.mem_of_mem_erase hl)).2) (fun _ hl _ hs =>
      h.no_pair _ (List.mem_of_mem_erase hl) _ (List.mem_of_mem_erase hs)) hu ef neq
  exact ⟨_,List.mem_of_mem_erase hL,eq⟩

theorem control_phase (pack : Packed n) (hc : c ∈ k.Y) (hi : i ∈ k.X) (hj : j ∈ k.X)
    (val : Same (F).Dom (k.port c) (fun v => xor (k.v v i) (k.v v j)))
    (he : e ∈ refs n.G n.o) (ef : f e = some c) :
    ∃ b : Bool, Same σ.Dom (n.port e)
      (fun v => xor (t v && b) (xor (n.v v i) (n.v v j))) := by
  let l v := xor (n.v v i) (n.v v j)
  have lin := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds
  have ae : Affine σ.Dom (n.port e) := lin _ (List.mem_append_right _ (h.pre_aux pack hc he ef).1)
  have al : Affine σ.Dom l := (lin _ (List.mem_append_left _ (h.mem hi).1)).xor
    (lin _ (List.mem_append_left _ (h.mem hj).1))
  have hs := h.trace.faithful e (h.run.chain.cover _ he)
  rw [ef] at hs
  rw [Net.port,h.value'] at val
  have fix : Fixed (F).Dom (fun v => xor (n.port e v) (l v)) := hs.trans val
  rcases Affine.on_half h.linear (ae.xor al) h.fit.inst h.pivot h.odd fix with old | shift
  · refine ⟨false,?_⟩
    simp only [Bool.and_false,Bool.false_xor]
    exact old
  obtain ⟨d,hp⟩ := shift.phase
  refine ⟨true,Same.of_phase (b := d) fun v hv => ?_⟩
  have eq := hp v hv
  change xor (n.port e v) (xor (n.v v i) (n.v v j)) = _ at eq
  rw [Bool.and_true,← Bool.xor_assoc,← eq]
  simp

end TwinPivot
end KnuthNet
