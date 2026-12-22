import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.HighGate

set_option autoImplicit false

/-! # The signs over a threefold primary form a negative direct quartet -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ τ : State145} {u i j : Nat}

theorem Aligned.single (h : Aligned τ) (hi : Inst37 τ) (hd : Direct τ u i j)
    (hl : ∀ t ∈ τ.Re, t ∉ [u,i,j] → Isolated τ t) :
    (bias τ + signZ (triple τ u i j)) % 3 = 0 := by
  obtain ⟨W,hw⟩ := hd.rel.remainder
  have nd := (List.nodup_append.mp
    (show ([u,i,j] ++ W).Nodup from hw.nodup_iff.mp hi.normal.Renodup)).2.2
  obtain ⟨c,hc,bal⟩ := h.balance
  have elt (t) (ht : t ∈ [u,i,j]) : c t = signZ (triple τ u i j) :=
    (hc t (hd.rel.real _ ht)).unique (hd.adjust hi ht) hi (hd.rel.real _ ht)
  have zero (t) (ht : t ∈ W) : c t = 0 := by
    have mem := hw.mem_iff.mpr (by simp [ht] : t ∈ u::i::j::W)
    exact (hc t mem).1 (hl t mem fun e => nd _ e _ ht rfl)
  have sum : (W.map c).sum = 0 := by
    rw [List.map_congr_left zero]
    suffices h : ∀ L : List Nat, (L.map (fun _ => (0 : Int))).sum = 0 from h W
    intro L
    induction L <;> simp_all
  rw [sum_map_perm_int145 _ hw] at bal
  simp only [List.map_cons,List.sum_cons,elt _ (by simp : u ∈ [u,i,j]),
    elt _ (by simp : i ∈ [u,i,j]),elt _ (by simp : j ∈ [u,i,j]),sum] at bal
  omega

end KnuthChart

namespace KnuthNet.HighPair

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q p l r u i j : Nat}
  {W : List Nat} {b : Bool} (h : HighPair σ τ n m a q p l r u i j b W)
include h

theorem aligned : Aligned τ := by
  obtain ⟨_,_,_,_,pr,_,_,_⟩ := h.project
  exact h.below.balance _ h.face.clean (by rw [h.chart]; exact Nat.le_of_eq (cut_dim11 _ h.prim.pivot b))
    _ _ pr.eq

theorem outside {t} (ht : t ∈ W) (ne : t ≠ a q) : t ∈ τ.Re ∧ Isolated τ t := by
  have old := h.perm.mem_iff.mpr (by simp [ht] : t ∈ u::a i::a j::W)
  have he : t ∈ τ.Re := by
    rw [h.chart]
    exact ((isolated_of_free h.free h.prim.real).primary h.inst h.prim.real
      (by have := h.big; omega) h.prim.pivot h.prim.odd b).real _ |>.mpr ⟨old,ne⟩
  have nd := (List.nodup_append.mp
    (show ([u,a i,a j] ++ W).Nodup from h.perm.nodup_iff.mp h.inst.normal.Renodup)).2.2
  exact ⟨he,h.lone t he fun e => nd _ e _ ht rfl⟩

theorem solo (he : EqualTriple σ ρ W u (a i) (a j)) : ∃ z, Solo ρ (a q) z := by
  obtain ⟨v,hv,ef⟩ := h.aligned.even
  obtain ⟨w,hw,eq⟩ := he.extend v (hv.lift h.face.sub.dom)
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 he.clean) (h.tight he).2.2
  have real : a q ∈ ρ.Re := he.real ▸ h.main
  refine ⟨_,real,hw.add hz,?_,?_⟩
  · have ev : v (a q) = false := h.face.zero hv
    simp [xorDir,eq _ h.main,ev,hf _ real]
  intro t ht hn
  have ht' : t ∈ W := he.real ▸ ht
  obtain ⟨mem,iso⟩ := h.outside ht' hn
  simp [xorDir,eq _ ht',hf _ ht,ef _ mem iso]

theorem negative : triple τ u (a i) (a j) = !(xor (σ.sign (a q)) b) := by
  have hs := h.aligned.single h.face.clean h.direct h.lone
  have c0 : bias σ % 3 = 0 := h.balanced.1
  let e := triple τ u (a i) (a j)
  change (bias τ + signZ e) % 3 = 0 at hs
  have hc : bias τ % 3 = (bias σ + wt37 σ.sign (a q) * signZ b) % 3 := by
    rw [h.chart]
    exact primary_coefficient h.fit.inst h.prim.real h.prim.pivot h.prim.odd b
  change e = _
  have coeff : (wt37 σ.sign (a q) * signZ b) % 3 = signZ (xor (σ.sign (a q)) b) % 3 := by
    unfold wt37
    cases σ.sign (a q)
    · simp
    · rw [Bool.true_xor, signZ_not]
      simp only [ite_true]
      omega
  apply Classical.byContradiction
  intro bad
  have same : e = xor (σ.sign (a q)) b := by simpa using Bool.eq_not_of_ne bad
  rw [← same] at coeff
  have := signZ_pm e
  omega

theorem product {x} (hx : σ.Dom x) :
    xor (signBit σ x u) (xor (signBit σ x (a i)) (signBit σ x (a j))) =
      !(signBit σ x (a q)) := by
  have old (t) (ht : t ∈ τ.Re) : signBit τ τ.x0 t = signBit σ τ.x0 t := by
    have eq : τ.sign t = σ.sign t := by
      rw [h.chart] at ht ⊢
      exact primary_sign h.inst h.free h.prim.real h.prim.odd b ht
    simp [signBit,xorDir,eq]
  have init := h.negative
  simp only [triple,parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false,
    old _ (h.direct.rel.real _ List.mem_cons_self),old _ h.direct.rel.pair.left,
    old _ h.direct.rel.pair.right] at init
  have rel := h.direct.rel
  have eq := h.face.frequency (h.face.old _ rel.pair.left) (h.face.old _ rel.pair.right)
    (h.face.old _ (rel.real _ List.mem_cons_self))
    (fun _ hw => rel.pair.dir (coordinateEvaluation_boolLinear _) hw)
    (difference_direction hx (h.face.sub.dom _ (base τ)))
  have eq' : τ.x0 (a q) = b := ((h.face.dom _).mp (base τ)).2
  have step (e f g t d v w y z : Bool)
      (h0 : xor e (xor f g) = !(xor t d))
      (h1 : xor (xor w f) (xor y g) = xor (xor v e) (xor z (xor t d))) :
      xor v (xor w y) = !z := by
    have opposite : xor f g = !(xor e (xor t d)) := by
      rw [← Bool.xor_not,xor_move]
      exact h0
    rw [xor_exchange, xor_exchange v e, opposite, Bool.xor_not,
      ← Bool.not_xor, Bool.xor_left_inj] at h1
    rw [← Bool.not_eq_eq_eq_not, ← Bool.xor_not, h1]
    simp
  apply step _ _ _ _ _ _ _ _ _ init
  have id (s k t : Bool) : xor (xor s k) (xor s t) = xor k t := xor_cancel_phase _ _ _
  rw [← eq']
  unfold signBit xorDir
  simp only [id]
  exact eq

#print axioms solo
#print axioms product

end KnuthNet.HighPair
