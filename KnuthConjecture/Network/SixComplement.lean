import KnuthConjecture.Network.SixFrame
import KnuthConjecture.Network.SixCenter
import KnuthConjecture.Network.SixParity

set_option autoImplicit false

/-! # Global complement in the dependent six-sign case -/

namespace KnuthChart

open KnuthMatrix

theorem Relates.full_of_no_solo {σ : State145} {q : Nat} {A B : List Nat}
    (hr : Relates σ (q :: A)) (hi : Inst37 σ)
    (hp : σ.Re.Perm (q :: B)) (hl : B.length = σ.Fp.length)
    (hn : ¬∃ t v, Solo σ t v) : B.length ≤ A.length := by
  apply nodup_length_le145 _ _ (List.nodup_cons.mp (hp.nodup_iff.mp hi.normal.Renodup)).2
  intro t ht
  apply Classical.byContradiction
  intro ht'
  obtain ⟨z,hz,he⟩ := (hr.basis hi hp hl).unit t
  refine hn ⟨t,z,hp.mem_iff.mpr (List.mem_cons_of_mem _ ht),hz,
    by simp [he _ ht,unitDir],?_⟩
  intro j hj ne
  rcases List.mem_cons.mp (hp.mem_iff.mp hj) with rfl | hj'
  · have eq : xor (z j) (parityOver A z) = false := hr.direction hz
    have hh : parityOver A z = false := par_zero fun i hi' => by
      have neq : i ≠ t := fun e => ht' (e ▸ hi')
      simp [he _ (hr.sub hp i hi'),unitDir,neq]
    simpa [hh] using eq
  simp [he _ hj',unitDir,ne]

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat}

/-- With no free sign the only relation uses all six. An odd product
    costs too much. An even product gives the equality test, which
    can attain the price only on five independent inputs. -/
theorem Equality.six_complement (h : Equality σ n a) (hd : σ.Fp.length = 5)
    (hm : σ.Re.length = 6) (hb : Balanced σ) (hs : ¬∃ t v, Solo σ t v)
    (hy : n.Y = []) : LA n := by
  obtain ⟨act,_,hg⟩ := h.ordinary hy
  have pe : phi11 σ = 18 := by rw [phi11,h.inst.noAux,hd,hm];rfl
  have price := h.price
  rw [Net.price,hg] at price
  obtain ⟨q,A,V,frame⟩ := Six.frame h.inst hd hm h.reads h.span
    (h.reads.nd h.opt (nonconstant h.inst (by omega)))
  have size := frame.card
  have full := frame.rel.full_of_no_solo h.inst frame.perm (by rw [List.length_append,size,hd]) hs
  rw [List.length_append] at full
  have read := Six.read h.inst h.reads (v := n.v) (fun _ _ => rfl)
  obtain ⟨p,m⟩ := frame.full read (show Oriented σ false false from hb.1) (by omega)
  rcases m with m|m <;> obtain ⟨m⟩ := m
  · have len : n.X.length = 5 := (List.length_map _).symm.trans m.perm.length_eq.symm
    cases p
    · exact Agreement.labels m.opposite_free h hb hy len
        (m.opposite_count act.chain act.nd act.live act.sound act.result (by omega))
    have := center_free.cost act.chain act.sound act.result act.nd m
    omega
  have len : n.X.length = 6 := (List.length_map _).symm.trans m.perm.length_eq.symm
  have low : Restriction.Lower (checkSix p false) (six p) 7 := by
    cases p
    · exact equal_six
    exact center_full
  have := low.cost act.chain act.sound act.result act.nd m
  omega

#print axioms Equality.six_complement

end KnuthNet
