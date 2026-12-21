import KnuthConjecture.Network.FaceLiteral

set_option autoImplicit false

/-! # A second triangle or exact balance forbids a direct tight block -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def Compelled (τ : State145) (u i j : Nat) : Prop :=
  Aligned τ ∨ ∃ l v w, Relates τ [l,v,w] ∧ ∀ x ∈ [l,v,w], x ∉ [u,i,j]

theorem Compelled.swap (h : Compelled τ u i j) : Compelled τ u j i := by
  rcases h with ha | ⟨l,v,w,hr,off⟩
  · exact .inl ha
  exact .inr ⟨_,_,_,hr,fun x hx he => off x hx (((List.Perm.swap _ _ []).cons u).mem_iff.mp he)⟩

theorem _root_.KnuthChart.BlockingSign.on_face {d : Bool} (h : BlockingSign σ i d)
    (hf : FullFace σ τ t b) (hd : Direct τ u i j) (force : Compelled τ u i j) :
    d = triple τ u i j := by
  obtain ⟨z,hz,zi,other⟩ := h.flip
  have hn := hd.mobile.distinct
  have hr := hd.rel
  have phase := hf.frequency (hf.old _ hr.pair.left) (hf.old _ hr.pair.right)
    (hf.old _ (hr.real _ List.mem_cons_self)) (fun _ hs =>
      hr.pair.dir (coordinateEvaluation_boolLinear _) hs) hz
  rw [zi,other j (hf.old _ hr.pair.right) hn.2.2.symm,
    other u (hf.old _ (hr.real _ List.mem_cons_self)) hn.1.symm] at phase
  have ht := hf.on_plane hz (by cases e : t z <;> simp [e] at phase ⊢)
  have every {v w l} (he : Relates τ [v,w,l]) : i ∈ [v,w,l] := by
    apply Classical.byContradiction
    intro no
    simp at no
    have hu := he.pair.dir (coordinateEvaluation_boolLinear _) ht
    change xor (z w) (z l) = z v at hu
    rw [other v (hf.old _ (he.real _ List.mem_cons_self)) (Ne.symm no.1),
      other w (hf.old _ he.pair.left) (Ne.symm no.2.1),
      other l (hf.old _ he.pair.right) (Ne.symm no.2.2)] at hu
    contradiction
  rcases force with ha | ⟨l,v,w,he,off⟩
  · obtain ⟨L,hl⟩ := hr.remainder
    have iso (x) (hx : x ∈ L) : Isolated τ x := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨v,w,he⟩ := triangle_of_linked hf.clean (hl.mem_iff.mpr (by simp [hx])) hn
      have nd := List.nodup_append.mp
        (show ([u,i,j] ++ L).Nodup from hl.nodup_iff.mp hf.clean.normal.Renodup)
      have perm := hd.overlap hf.clean he (by simp) (every he)
      exact nd.2.2 _ (perm.mem_iff.mp List.mem_cons_self) _ hx rfl
    have ea := ha.one_triangle hf.clean hd hl iso
    have ed := h.bias_eq
    have := hf.constant
    cases e : triple τ u i j <;> cases d <;> simp [e,signZ] at ea ed ⊢ <;> omega
  exact (off _ (every he) (by simp)).elim

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

theorem obstruction (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (force : Compelled τ u (a i) (a j)) (eq : e = i)
    (small : c ∈ n.X ∨ PrivateWire n c) : False := by
  obtain ⟨d,hd,fix⟩ := h.primary_block h.left h.ag h.andA (eq ▸ h.ae)
    (.inr ⟨_,k.ae,eq ▸ k.diff h,small⟩)
  rw [hd.on_face h.face h.mounted.direct force] at fix
  exact h.passes (fix.restrict fun _ hx => ⟨h.face.sub.dom _ hx.1,hx.2⟩)

end Inlet
end KnuthNet
