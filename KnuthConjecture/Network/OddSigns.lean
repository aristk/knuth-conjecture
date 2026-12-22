import KnuthConjecture.Network.OddFour

set_option autoImplicit false

/-! # The odd parity section of five free signs -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α : Type} {D : Domain} {s : Sig} {v : Values} {U B : List Nat}
  {q u : Nat} {f : α → Bool} {L : List (α → Bool)} {σ : State145}

/-- Adjoin a primary that is constant on the chosen section. -/
theorem Model.constant (m : Model D s v (U.erase q) f L) (nd : U.Nodup) (hq : q ∈ U)
    (fix : Fixed D (wire v q)) :
    Nonempty (Model D s v U f ((fun _ => false) :: L)) := by
  let l i := if i = q then fun _ => false else m.label i
  have eq (i) (hi : i ∈ U.erase q) : l i = m.label i := ite_eq_right (nd.mem_erase_iff.mp hi).1
  refine ⟨⟨m.row,m.valid,l,?_,?_,m.out⟩⟩
  · apply List.Perm.trans _ ((List.perm_cons_erase hq).map l).symm
    rw [List.map_cons,List.map_congr_left eq,show l q = fun _ => false by simp [l]]
    exact m.perm.cons _
  intro i hi
  by_cases e : i = q
  · subst i
    obtain ⟨p,hp⟩ := fix
    exact ⟨p,fun x => by simpa [l,wire] using hp _ (m.valid x)⟩
  have he := (List.mem_erase_of_ne e).mpr hi
  rw [eq i he]
  exact m.read _ he

def sectionOdd (σ : State145) (b : Bool) : Domain :=
  fun x => σ.Dom x ∧ parityOver σ.Re (oriented σ b x) = true

theorem odd_basis (hi : Inst11 σ) (hp : σ.Re.Perm (u :: B)) (hf : FreeOn σ (u :: B))
    (hl : B.length = 4) (b : Bool) : ∃ l : Nat → Quad → Bool,
      (u :: B).map l = signedFive true ∧
      ∀ t, ∃ x, sectionOdd σ b x ∧ ∀ j ∈ σ.Re, oriented σ b x j = l j t := by
  obtain ⟨l,he⟩ := index_list (hp.nodup_iff.mp hi.pre.Renodup)
    (V := signedFive true) (by rw [List.length_cons,hl];rfl)
  refine ⟨l,he,fun t => ?_⟩
  obtain ⟨x,hx,eq⟩ := hf.oriented b (fun j => l j t)
  refine ⟨x, ⟨hx,?_⟩,fun j hj => eq j (hp.mem_iff.mp hj)⟩
  rw [par_perm hp,par_congr eq]
  obtain ⟨hu,hr⟩ := List.cons.inj he
  change xor (l u t) (parityOver B _) = true
  change l u = product true quad at hu
  rw [hu,← show B.map l = quad from hr,product_map]
  simp

end KnuthNet.Restriction
