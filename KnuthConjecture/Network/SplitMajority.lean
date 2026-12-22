import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.MajorityTest

set_option autoImplicit false

/-! # Two transmissions require three direct AND inputs -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

/-- Three distinct primary names used at AND inputs. -/
def ThreeDirect (n : Net) : Prop :=
  ∃ q ∈ n.X, ∃ i ∈ n.X, ∃ j ∈ n.X, q ≠ i ∧ q ≠ j ∧ i ≠ j ∧
    AndInput n q ∧ AndInput n i ∧ AndInput n j

theorem DecidesMajority.diagonal {w : Trial} (h : DecidesMajority n t w) (a : Bool) :
    n.v (w a false a) t.dst = n.v (w a true a) t.dst := by
  have e := h a false a (!a) false (!a)
  have f := h a true a (!a) false (!a)
  have diag (x y : Bool) : major x y x = x := by cases x <;> simp [major]
  have ne : a ≠ !a := by simp
  exact (Bool.eq_not_of_ne (fun h => ne (by simpa only [diag] using e h))).trans
    (Bool.eq_not_of_ne (fun h => ne (by simpa only [diag] using f h))).symm

namespace SplitFeed
variable (h : SplitFeed σ τ n m k a q g p b f u i j t A x y B)
include h

theorem together :
    ∃ C ∈ n.G, C.dst = x ∧ C.conj = true ∧ C.reads q ∧ C.reads i := by
  apply (h.mixer.options h.fit.run h.qi).resolve_right
  intro same
  obtain ⟨w,d,e,s,hw,key⟩ := h.samples h.start
  have test := key (h.finish.absorb i).swap
  obtain ⟨r,l,v,ht⟩ := Box.and_phases (h.fit.run.sound _ h.before) h.original h.tx h.ty h.xy
  obtain ⟨p,hp⟩ := same.phase
  let c := xor (xor p r) (xor d s)
  have xx (a : Bool) : n.v (w a a (xor c a)) x = r := by
    change n.port x _ = r
    rw [hp _ (hw.dom _ _ _),hw.third,hw.left]
    have undo (a d s p r : Bool) : xor p (xor (xor s (xor (xor (xor p r) (xor d s)) a)) (xor d a)) = r := by
      rw [Bool.xor_assoc (xor p r),Bool.xor_left_comm s,← Bool.xor_assoc s,← Bool.xor_assoc s]
      simp [Bool.xor_comm,Bool.xor_left_comm]
    exact undo _ _ _ _ _
  have eq := test false false (xor c false) true true (xor c true) (by
    simp only [ht _ (hw.dom _ _ _),xx,Bool.xor_self,Bool.false_and])
  simp [major] at eq

theorem final_and : B.conj = true := by
  cases eq : B.conj with
  | true => rfl
  | false =>
    obtain ⟨w,d,e,s,hw,key⟩ := h.samples h.start
    have test := key ((h.finish.absorb i).swap)
    obtain ⟨r,l,v,ht⟩ := Box.and_phases (h.fit.run.sound _ h.before) h.original h.tx h.ty h.xy
    obtain ⟨p,hp⟩ := (Box.xor_same (h.fit.run.sound _ h.feeder) eq h.first h.second h.gj).phase
    obtain ⟨C,hc,cx,ha,cq,ci⟩ := h.together
    obtain ⟨L,R,S,hm⟩ := Box.and_phases (h.fit.run.sound _ hc) ha cq ci h.qi
    have yb (a b : Bool) : n.v (w a b a) y =
        xor p (xor (n.v (w a b a) g.dst) (xor e b)) := by
      rw [← h.dst,← hw.right a b a]
      exact hp _ (hw.dom _ _ _)
    have xx (a : Bool) : n.v (w a false a) x = r := by
      have hc : n.v (w a false a) x = n.v (w a true a) x := by
        rw [← cx,hm _ (hw.dom _ _ _),hm _ (hw.dom _ _ _),hw.left,hw.left,hw.third,hw.third]
      have hg := h.private_j.before h.fit.run.chain h.fit.run.sound
        (hw.dom a false a) (hw.dom a true a)
        (h.fit.run.other_wires h.swap.old_left h.absent (hw.dom _ _ _) (hw.dom _ _ _) (by
          intro r hr rj
          by_cases ri : r = i
          · simp only [ri,hw.left]
          by_cases rq : r = q
          · simp only [rq,hw.third]
          exact hw.rest _ _ _ _ _ _ r hr ri rj rq)) h.feeder h.first h.gj
      have same := test.diagonal a
      rw [ht _ (hw.dom _ _ _),ht _ (hw.dom _ _ _),yb,yb,← hc,← hg] at same
      generalize n.v (w a false a) x = d' at *
      generalize n.v (w a false a) g.dst = e' at *
      have undo (v r d' l p e' e : Bool) :
          xor v (xor r d' && xor l (xor p (xor e' (xor e false)))) =
          xor v (xor r d' && xor l (xor p (xor e' (xor e true)))) → d' = r := by
        intro he
        apply Classical.byContradiction
        intro ne
        rw [(xor_diff _ _).mpr (Ne.symm ne)] at he
        simp only [Bool.true_and, Bool.xor_right_inj] at he
        contradiction
      exact undo _ _ _ _ _ _ _ same
    have := test false false false true false true (by
      simp only [ht _ (hw.dom _ _ _),xx,Bool.xor_self,Bool.false_and])
    contradiction

theorem triple : ThreeDirect n := by
  obtain ⟨C,hc,_,andC,_,ci⟩ := h.together
  exact ⟨q,h.prim.input,i,h.old_left,j,h.swap.old_left,h.qi,h.swap.qi,h.ij,
    ⟨_,h.gate,h.conj,h.arg⟩,⟨_,hc,andC,ci⟩,⟨_,h.feeder,h.final_and,h.second⟩⟩

end SplitFeed
end KnuthNet
