import KnuthConjecture.Network.EightParts

set_option autoImplicit false

/-! # The restriction to the three fixed inputs -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

open Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {w x : Bits} {L R U : List Nat}
  {i j k : Nat}

theorem three (len : U.length = 3) : ∃ i j k, U = [i,j,k] := by
  match U with
  | [i,j,k] => exact ⟨_,_,_,rfl⟩
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at len

def slice (σ : State145) (n : Net) (a : Nat → Nat) (w x : Bits) : Domain :=
  fun y => σ.Dom y ∧ ∀ i ∈ n.X.filter w, signBit σ y (a i) = signBit σ x (a i)

namespace Bad

variable (h : Bad σ n a w L R)
include h

theorem read (hi : i ∈ n.X) :
    ∃ p, ∀ y, σ.Dom y → n.v y i = xor p (signBit σ y (a i)) := by
  obtain ⟨p,hp⟩ := (h.reads _ hi).2.phase
  refine ⟨xor p (σ.sign (a i)),fun y hy => ?_⟩
  change n.port i y = _
  rw [hp y hy]
  simp [signBit,coord,xorDir]

theorem same (hi : i ∈ n.X.filter w) (hx : σ.Dom x) {y : Bits}
    (hy : slice σ n a w x y) : n.v y i = n.v x i := by
  obtain ⟨_,e⟩ := h.read (List.mem_filter.mp hi).1
  rw [e y hy.1,e x hx,hy.2 _ hi]

theorem sample (x : Bits) (pm : (n.X.filter (stays w)).Perm [i,j,k]) :
    ∃ row : Trio → Bits, (∀ t, slice σ n a w x (row t)) ∧
      (∀ t, signBit σ (row t) (a i) = X t ∧ signBit σ (row t) (a j) = Y t ∧
        signBit σ (row t) (a k) = Z t) ∧
      ∃ p, ∀ t, target σ (row t) = xor p (apply3 major t) := by
  let V := n.X.filter w
  have perm : (n.X.map a).Perm ([a i,a j,a k] ++ V.map a) := by
    have pr := (List.filter_append_perm w n.X).symm.trans List.perm_append_comm
    have q := (pr.trans (pm.append_right V)).map a
    rwa [List.map_append] at q
  have nd := perm.nodup (h.reads.nd h.opt h.varies)
  have free : FreeOn σ ([a i,a j,a k] ++ V.map a) := by
    intro w
    obtain ⟨y,hy,e⟩ := h.basis w
    exact ⟨_,hy,fun _ m => e _ (perm.mem_iff.mpr m)⟩
  have assign' (t : Trio) : ∃ y, σ.Dom y ∧
      ([a i,a j,a k] ++ V.map a).map (signBit σ y) =
      [X t,Y t,Z t] ++ (V.map a).map (signBit σ x) :=
    assign free nd (by simp)
  let row t := Classical.choose (assign' t)
  have eq (t) : slice σ n a w x (row t) ∧
      (signBit σ (row t) (a i) = X t ∧ signBit σ (row t) (a j) = Y t ∧
       signBit σ (row t) (a k) = Z t) := by
    obtain ⟨v,e⟩ := Classical.choose_spec (assign' t)
    change ([a i,a j,a k] ++ V.map a).map (signBit σ (row t)) = _ at e
    simp only [List.map_cons,List.cons_append,List.nil_append,
      List.cons.injEq] at e
    exact ⟨⟨v,fun _ m => List.map_inj_left.mp e.2.2.2 _ (List.mem_map_of_mem m)⟩,
      e.1,e.2.1,e.2.2.1⟩
  obtain ⟨r,s,l,hv⟩ := three h.move.len
  have pv := List.Perm.of_eq hv
  let p := major (signBit σ x (a r)) (signBit σ x (a s)) (signBit σ x (a l))
  refine ⟨row,fun t => (eq t).1,fun t => (eq t).2,p,fun t => ?_⟩
  obtain ⟨⟨valid,fix⟩,e₁,e₂,e₃⟩ := eq t
  have left : scoreOn σ L (row t) = 2 * signZ p := by
    rw [h.move.eval _ _ _ pv _ valid,fix r (by rw [hv];simp),fix s (by rw [hv];simp),
      fix l (by rw [hv];simp)]
  have right : scoreOn σ R (row t) = 2 * signZ (apply3 major t) := by
    rw [h.stay.eval _ _ _ pm _ valid,e₁,e₂,e₃];rfl
  apply Bool.eq_iff_iff.mpr
  rw [target_iff h.fit.inst,sum_map_perm_int145 _ h.perm,List.map_append,List.sum_append]
  change (bias σ + (scoreOn σ L _ + scoreOn σ R _)) % 3 = 0 ↔ _
  rw [left,right]
  have zero : bias σ % 3 = 0 := h.balanced.1
  cases p <;> cases apply3 major t <;> simp [signZ] <;> omega

end Bad

end KnuthNet.Eight
