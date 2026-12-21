import KnuthConjecture.Network.RelayPair

set_option autoImplicit false

/-! # The common control is unchanged before the two transmissions -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem Box.of_read_image (hi : A.image f = some B) (hx : B.reads x) :
    ∃ e, A.reads e ∧ f e = some x := Box.reads.preimage hi hx


namespace RelayPair
variable (h : RelayPair σ ρ n a q i j r p b g T w H L f o d k x z' A B)
include h

theorem outside (hc : C ∈ H) (im : C.image f = some E) (he : E.reads c)
    (cx : c ≠ x) (cz : c ≠ z') : C.reads c := by
  obtain ⟨l,hl,el⟩ := Box.reads.preimage im he
  exact h.standalone (hl.refs hc _) el cx cz ▸ hl

theorem lift_and (he : E ∈ k.G) (ha : E.conj = true) (hr : E.reads c)
    (cx : c ≠ x) (cz : c ≠ z') :
    ∃ C ∈ H, C.dst = E.dst ∧ C.conj = true ∧ C.reads c := by
  obtain ⟨C,hc,im⟩ := List.mem_filterMap.mp (h.gates ▸ he : E ∈ rewrite f H)
  exact ⟨_,hc,(Box.of_image im).2.2.1,(Box.of_image im).2.2.2.trans ha,
    h.outside hc im hr cx cz⟩

theorem blocked_at (he : E ∈ k.G) (ha : E.conj = true) (hr : E.reads c)
    (cx : c ≠ x) (cz : c ≠ z')
    (only : ∀ C ∈ H, C.reads A.dst → C.dst = E.dst) :
    ∃ β, ∀ C ∈ H, C.reads A.dst → Fixed (fun v => σ.Dom v ∧ n.v v c = β) (n.port C.dst) := by
  obtain ⟨C,hc,cd,ca,cr⟩ := h.lift_and he ha hr cx cz
  obtain ⟨β,hβ⟩ := Box.blocked_value (h.fit.run.sound _ (h.old hc).1) ca cr
  exact ⟨β,fun D hd dr => by rw [only D hd dr,← cd]; exact hβ⟩

theorem internal (ne : x ≠ k.o) : A.dst ≠ n.o := by
  intro e
  have eq := h.send₁
  rw [e,h.output] at eq
  exact ne ((Option.some.inj eq).symm.trans h.answer.symm)

end RelayPair


namespace Switched
variable (h : Switched σ ρ n a q i j r p b g T w H L f o d k x z' A B u y c J K)
include h

theorem neutral : w c = false := by
  obtain ⟨_,hc,_,ca,cr⟩ := h.lift_and h.sel.gate h.sel.first h.sel.control h.sel.xq h.sel.xj
  exact h.zero_arg hc ca cr

theorem mixer (_hm : M ∈ k.G) (md : M.dst = c) (mx : M.reads x) (my : M.reads y)
    (hc : C ∈ H) (im : C.image f = some M) :
    C.conj = false ∧ C.reads x ∧ C.reads y := by
  have cy := h.outside hc im my h.sel.qi.symm h.sel.ij
  obtain ⟨e,ce,ex⟩ := Box.reads.preimage im mx
  have wy := h.partial'.input y (h.old_input h.sel.left).1
  have ne : e ≠ y := by
    intro ey
    rw [ey,h.identity _ (List.mem_append_left _ (h.old_input h.sel.left).1)] at ex
    exact h.sel.qi (Option.some.inj ex.symm)
  have hz : w C.dst = false := by rw [(Box.of_image im).2.2.1,md,h.neutral]
  have we : w e = true := by
    rw [(h.valid hc).1] at hz
    rcases Box.inputs ce cy ne with ⟨a,b⟩ | ⟨a,b⟩ <;> simpa [a,b,wy] using hz
  have ee := (h.at_input (ce.refs hc _) ex).resolve_right (fun ee => by
    rw [ee,h.quiet_label] at we; contradiction)
  exact ⟨Bool.eq_false_iff.mpr (fun e => by rw [h.zero_arg hc e cy] at wy;contradiction),ee ▸ ce,cy⟩

theorem control_signal :
    Same σ.Dom (n.port c) (fun v => xor (n.v v x) (n.v v y)) := by
  rcases h.sel.mixer with ⟨M,hm,md,mx,my⟩ | ⟨R,hr,er⟩
  · obtain ⟨C,hc,im⟩ := List.mem_filterMap.mp (h.gates ▸ hm : M ∈ rewrite f H)
    obtain ⟨cl,cx,cy⟩ := h.mixer hm md mx my hc im
    rw [← md,← (Box.of_image im).2.2.1]
    exact Box.xor_same (h.fit.run.sound _ (h.old hc).1) cl cx cy h.sel.qi
  have hx := h.all_rows _ hr
  have perm : R.Perm [c,x,y] := er.trans (List.Perm.swap _ _ _)
  rw [show par n.v R = par n.v [c,x,y] from funext (fun x => par_perm perm (n.v x))] at hx
  change Fixed σ.Dom (fun v => xor (n.v v c) (xor (n.v v x) (xor (n.v v y) false))) at hx
  simp only [Bool.xor_false] at hx
  exact hx

theorem routed (hc : C ∈ H) (cr : C.reads A.dst) : C.dst = J.dst := by
  obtain ⟨E,he,im,ex⟩ := h.retained hc cr
  have ed := (Box.of_image im).2.2.1
  by_cases ej : E = J
  · exact ej ▸ ed
  have eq := h.sel.only E he ex ej
  have e : E.reads y := by
    rcases h.sel.mixer with ⟨M,hm,md,_,my⟩ | ⟨R,hr,er⟩
    · exact h.eq.fit.run.chain.same_box hm he (md.trans eq.symm) ▸ my
    have mem := h.eq.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,hr,er.mem_iff.mpr (by simp : c ∈ [x,c,y])⟩)
    exact (h.eq.fit.run.chain.sep mem (mem_ids.mpr ⟨_,he,eq⟩)).elim
  obtain ⟨_,cx,cy⟩ := h.mixer he eq ex e hc im
  have old := h.partial'.input x (h.old_input h.name₁).1
  have other := h.partial'.input y (h.old_input h.sel.left).1
  rcases cx.pair cy h.sel.qi cr with hl | hl <;>
    (have := h.quiet_label;simp [hl,old,other] at this)

theorem second_route (hc : C ∈ H) (cr : C.reads B.dst) : C.dst = K.dst := by
  obtain ⟨E,he,im,ez⟩ := h.toRelayPair.swap.retained hc cr
  rw [(Box.of_image im).2.2.1,h.sel.sole.only _ he ez]

end Switched
end KnuthNet
