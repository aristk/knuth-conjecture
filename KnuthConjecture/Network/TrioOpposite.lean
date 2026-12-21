import KnuthConjecture.Network.FreeStrict

set_option autoImplicit false

/-! # Flipping two opposite signs and the other phase of the ternary row -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def OppositeSide (τ : State145) (i j u : Nat) : Domain :=
  fun x => τ.Dom x ∧ signBit τ x u ≠ triple τ i j u

theorem _root_.KnuthChart.FlipPair.cancel (hi : Inst37 σ) (ha : i ∈ σ.Re) (hb : j ∈ σ.Re)
    (hne : i ≠ j) (he : signBit σ x i ≠ signBit σ x j)
    (zi : z i = true) (zj : z j = true) (rest : ∀ l ∈ σ.Re, l ≠ i → l ≠ j → z l = false) :
    target σ x = target σ (xorDir x z) := by
  let L := (σ.Re.erase i).erase j
  have perm : σ.Re.Perm (i :: j :: L) := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).mpr hb)).cons _)
  have hm : L.map (term σ (xorDir x z)) = L.map (term σ x) := by
    apply List.map_congr_left
    intro k hk
    obtain ⟨hkj,hk⟩ := (hi.normal.Renodup.erase i).mem_erase_iff.mp hk
    obtain ⟨hki,hk⟩ := hi.normal.Renodup.mem_erase_iff.mp hk
    simp [term,signBit,xorDir,rest _ hk hki hkj]
  have eq (k) (hk : z k = true) : term σ (xorDir x z) k = signZ (!(signBit σ x k)) := by
    simp [term,signBit,xorDir,hk]
  rw [Bool.eq_iff_iff,target_iff (inst11_of_inst37 hi),target_iff (inst11_of_inst37 hi),
    sum_map_perm_int145 (term σ (xorDir x z)) perm,sum_map_perm_int145 (term σ x) perm]
  simp only [List.map_cons,List.sum_cons,hm,eq i zi,eq j zj]
  simp only [term,Bool.eq_not_of_ne he,Bool.not_not]
  rw [Int.add_left_comm (signZ _) (signZ _)]

namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem pair_left : FlipPair τ (a i) (a j) := by
  obtain ⟨z,hz,zi,zj,off⟩ := h.toTrioPlane.flip h.res
  exact ⟨_,(h.cut.shift.mp (h.shift hz (zi.trans zj.symm) (off _ h.rotate.swap.real
    h.rotate.ne.symm h.swap.rotate.ne.symm))).1,zi,zj,fun _ e => off _ (h.face.old _ e)⟩

theorem pair_outer : FlipPair τ (a i) (a u) := by
  obtain ⟨z,hz,zi,zu,off⟩ := h.rotate.flip h.res
  have he := h.dir hz
  rw [zi,zu,off _ h.swap.real h.ne.symm h.swap.rotate.ne] at he
  exact ⟨_,h.face.on_plane hz (by simpa using he.symm),zi,zu,fun _ e => off _ (h.face.old _ e)⟩

theorem other_sign (hx : OppositeSide τ (a i) (a j) (a u) x) :
    signBit τ x (a i) ≠ signBit τ x (a j) := by
  intro eq
  have hp := h.phase hx.1
  rw [← h.sign,← h.swap.sign,← h.rotate.swap.sign,eq,Bool.xor_self] at hp
  exact hx.2 (bxor_false145 hp.symm)

theorem value_all : l.v = n.v := h.merged.values.trans (h.trace.val.trans h.res.value)

theorem named (hv : w ∈ l.X) : w ∈ n.X :=
  h.res.inputs ▸ (h.trace.marked_off (h.before hv).1).1

theorem other_free : FreeAt (OppositeSide τ (a i) (a j) (a u)) (target τ) l.v (l.X.erase i) i := by
  obtain ⟨z,hz,zi,zj,rest⟩ := h.pair_left
  intro x hx
  have hu := rest _ h.rotate.swap.member h.rotate.ne.symm h.swap.rotate.ne.symm
  have hy : OppositeSide τ (a i) (a j) (a u) (xorDir x z) :=
    ⟨dom_translate hx.1 hz,fun e => hx.2 (((signBit_eq τ (a u)).mpr
      (show x (a u) = xorDir x z (a u) by simp [xorDir,hu])).trans e)⟩
  have inj {v w} (hv : v ∈ n.X) (hw : w ∈ n.X) :=
    h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hv hw
  rw [h.value_all]
  refine ⟨_,hy,FlipPair.cancel h.face.clean h.member h.swap.member h.ne
    (h.other_sign hx) zi zj rest,?_,?_⟩
  · intro l hl
    obtain ⟨ni,hl⟩ := h.optimal.run.lin.inputs.mem_erase_iff.mp hl
    have old := h.named hl
    have off := rest _ (h.face.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem old)))
      (fun e => ni (inj old h.left e)) (fun e => (h.before hl).2 (inj old h.right e))
    exact (h.reads _ old).2.agree (h.face.sub.dom _ hx.1) (h.face.sub.dom _ hy.1)
      (by simp [coord,xorDir,off])
  intro same
  have := (h.reads _ h.left).2.symm.agree (h.face.sub.dom _ hx.1) (h.face.sub.dom _ hy.1) same
  simp [coord,xorDir,zi] at this

end TrioProjection
end KnuthNet
