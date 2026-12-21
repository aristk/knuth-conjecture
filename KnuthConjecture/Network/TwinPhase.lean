import KnuthConjecture.Network.TwinCodes

set_option autoImplicit false

/-! # The two possible phases of a primary port -/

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


theorem unique (he : Correction n q r i e) (hd : Correction n q r i d) : e = d := by
  obtain ⟨L,hl,el⟩ := he.row
  obtain ⟨S,hs,es⟩ := hd.row
  have eq : L = S := by
    apply Classical.byContradiction
    intro ne
    exact h.fit.run.lin.sep he.input h.aux
      (h.no_pair _ (List.mem_of_mem_erase hl) _ (List.mem_of_mem_erase hs) ne
        i (el.mem_iff.mpr (by simp)) (es.mem_iff.mpr (by simp))
        q (el.mem_iff.mpr (by simp)) (es.mem_iff.mpr (by simp)))
  subst S
  have hh : [i,e].Perm [i,d] := (List.Perm.swap _ _ []).trans
    ((el.symm.trans es).cons_inv.trans (List.Perm.swap _ _ []))
  exact List.mem_singleton.mp (hh.cons_inv.mem_iff.mp List.mem_cons_self)

theorem single (pack : Packed n) (hg : g ∈ n.G) (hc : g.conj = true)
    (hi : i ∈ k.X) (gi : g.reads i) : k.d i = 1 := by
  have ni := (h.mem hi).1
  have one := (h.ports (h.balanced pack) _ hg hc _ ni gi).1
  obtain ⟨abs,sole⟩ := Net.private_reader ni one hg gi
  have no : ¬Contact (n.dropPivot q r) q i := by
    rintro (⟨s,hs,_,_,si⟩ | ⟨A,hA,hq,ai⟩)
    · exact abs (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,si⟩)
    exact h.no_and ⟨_,hg,hc,(sole.only _ hA ai) ▸ hq⟩
  have le := h.trace.degree_of_width h.run.chain
    (fun s hs => (single_width h.basic q s (List.mem_of_mem_erase hs)).2)
    h.distinct h.zero (h.glue.inputs ▸ hi) no
  have old := h.row.count (List.mem_append_left _ ni)
  have dp : (n.dropPivot q r).d i = (n.turn q r).d i := by
    rw [Net.degree _ (List.mem_append_left _
      (List.mem_cons_of_mem q (h.inputs ▸ hi : i ∈ omitNames (n.soleInputs r) n.X))),
      Net.degree _ (List.mem_append_left _ (List.mem_cons_of_mem _ ni))]
    rfl
  have pos : 0 < k.d i := List.count_pos_iff.mpr ((h.eq false).opt.used _ hi)
  rw [h.glue.degree (List.mem_append_left _ hi)]
  rw [h.glue.degree (List.mem_append_left _ hi)] at pos
  omega

theorem signed (hi : i ∈ k.X) : Same σ.Dom (n.port i) (fun v => signBit σ v (a i)) := by
  obtain ⟨_,hh⟩ := h.reads.phase_sign (h.mem hi).1
  exact Same.of_phase hh

theorem input_phase (pack : Packed n) (hg : g ∈ n.G) (hc : g.conj = true)
    (ge : g.reads e) (hi : i ∈ k.X) (ef : f e = some i) :
    ∃ b : Bool, (k.d i ≠ 1 → b = true) ∧ (b = true → Correction n q r i e) ∧
      (b = false → e = i) ∧
      Same σ.Dom (n.port e) (fun v => xor (t v && b) (signBit σ v (a i))) := by
  by_cases ne : e = i
  · subst e
    exact ⟨false,fun hn => (hn (h.single pack hg hc hi ge)).elim,by simp,
      fun _ => rfl,by simpa using h.signed hi⟩
  have corr := h.route pack (ge.refs hg _) hi ef ne
  exact ⟨true,fun _ => rfl,fun _ => corr,by simp,by
    simpa using (corr.signal h.fit.run).trans (h.value.xor (h.signed hi))⟩

theorem and_code {s s' : Sig} (hg : g ∈ n.G) (im : g.image f = some A) (ac : A.conj = true)
    (ge : g.reads e) (gd : g.reads d) (ef : f e = some i) (df : f d = some j)
    (ne : i ≠ j) (he : Same σ.Dom (n.port e) s) (hd : Same σ.Dom (n.port d) s') :
    ∃ a b : Bool, Same σ.Dom (n.port A.dst) (fun v => xor a (s v) && xor b (s' v)) := by
  obtain ⟨_,_,eq,conj⟩ := Box.of_image im
  rw [← eq]
  exact Box.on_signals (h.fit.run.sound _ hg) (conj.trans ac) ge gd
    (fun e => ne (Option.some.inj (ef.symm.trans (e ▸ df)))) he hd

end TwinPivot
end KnuthNet
