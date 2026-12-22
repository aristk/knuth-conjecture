import KnuthConjecture.Network.HeavyCount
import KnuthConjecture.Network.HeavyBasis

set_option autoImplicit false

/-! # Reading the two restrictions of a linked triangle -/

namespace KnuthNet.Heavy

open KnuthMatrix KnuthChart KnuthEquality Restriction TableSearch

variable {σ τ ρ : State145} {n : Net} {a : Nat → Nat} {W T R : List Nat}
    {u q s d o : Nat} {v : Values} {G : Program}

theorem slice (H : Unfolded σ n a G v o) (read : q ∈ n.X)
    (price : n.price ≤ 14) {b : Bool} (cut : SignCut σ τ (a q) b)
    (answer : ∀ x, τ.Dom x → target τ x = target σ x) :
    Slice τ.Dom (target τ) v n.X G o q := by
  have act := H.active
  have h : Active τ.Dom (target τ) n.X G v o :=
    ⟨act.chain,act.sound.restrict cut.sub,(Same.of_eq answer).trans (act.result.restrict cut.sub),
      act.live,act.used,act.nd,act.different⟩
  refine ⟨h,read,?_,by rw [H.length]; unfold Net.price at price;omega⟩
  apply ((H.value _ read).restrict cut.sub).fixed
  exact ⟨τ.x0 (a q),fun x hx => (signBit_eq σ (a q)).mp
    (((cut _).mp hx).2.trans ((cut _).mp (base τ)).2.symm)⟩

theorem data_perm (h : ReadTriangle σ n a W u q s)
    (ord : (((n.X.erase q).erase s).map a).Perm R) :
    ((n.X.erase q).map a).Perm (a s :: R) :=
  ((List.perm_cons_erase ((List.mem_erase_of_ne h.ne).mpr h.right)).map a).trans (ord.cons _)

theorem signed_six (H : Unfolded σ n a G v o) (hs : Merged σ τ W u (a q) (a s))
    (hb : Balanced τ) (hd : τ.Fp.length = 5)
    {i : Nat} (perm : τ.Re.Perm (i :: T)) (hr : Relates τ (i :: T))
    (len : T.length = 5) (ord : ((n.X.erase q).map a).Perm R)
    (kind : R = T ∨ R = i :: T) :
    ∃ p, (R = T ∧ Nonempty (Model τ.Dom (target τ) v (n.X.erase q)
        (checkSix p false) quint)) ∨
      (R = i :: T ∧ Nonempty (Model τ.Dom (target τ) v (n.X.erase q)
        (checkSix p false) (six p))) := by
  obtain ⟨l,hl,e,showL⟩ := dependent (L := quint) hs.clean perm hr (len.trans hd.symm)
    ⟨[],(List.append_nil _).symm⟩ (by rw [len];rfl) false
  let p := parityOver (i :: T) (oriented τ false τ.x0)
  have th : (i :: T).map l = six p := by
    rw [List.map_cons,e,hl,len]
    rfl
  have pm : (six p).Perm (τ.Re.map l) := th ▸ (perm.map l).symm
  have read (j) (hj : j ∈ n.X.erase q) : a j ∈ τ.Re ∧ Same τ.Dom (wire v j) (coord (a j)) := by
    refine ⟨perm.symm.subset ?_,(H.value j (List.erase_subset hj)).restrict hs.cut.sub⟩
    have mem := ord.subset (List.mem_map_of_mem hj)
    rcases kind with rfl|rfl
    · exact List.mem_cons_of_mem _ mem
    exact mem
  have lab := signed (D := τ.Dom) (R := R.map l)
    (U := n.X.erase q) (a := a) (v := v) (inst11_of_inst37 hs.clean)
    (show Oriented τ false false from hb.1) l pm
  refine ⟨p,?_⟩
  rcases kind with rfl|rfl
  · exact .inl ⟨rfl,(hl ▸ lab (ord.map l).symm read showL)⟩
  exact .inr ⟨rfl,(th ▸ lab (ord.map l).symm read showL)⟩

end KnuthNet.Heavy
