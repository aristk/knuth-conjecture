import KnuthConjecture.Network.QuartetWide
import KnuthConjecture.Network.CutReader
import KnuthConjecture.Network.SixOpposite

set_option autoImplicit false

/-! # A private primary cannot affect an earlier signal -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {U : List Nat} {G : Program} {o i j k : Nat} {g t : Box} {D : Domain} {v : Values}

theorem Chain.before_two {x y : Bits} (ch : Chain U G o) (snd : Sound D v G)
    (hx : D x) (hy : D y) (agree : ∀ a ∈ U, a ≠ i → a ≠ j → v x a = v y a)
    (early : Before G g t) (ri : g.reads i) (rj : t.reads j)
    (ci : (refs G o).count i = 1) (cj : (refs G o).count j = 1)
    (rk : g.reads k) (ki : k ≠ i) (kj : k ≠ j) : v x k = v y k := by
  obtain ⟨L,R,rfl,ht⟩ := early
  induction L generalizing U with
  | nil => exact agree _ (rk.mem ch.1 ch.2.1) ki kj
  | cons b L ih =>
    let T := L ++ g :: R
    have skip (q) (inT : q ∈ refs T o) (one : (refs (b :: T) o).count q = 1) :
        b.a ≠ q ∧ b.b ≠ q ∧ (refs T o).count q = 1 := by
      have := List.count_pos_iff.mpr inT
      rw [refs,List.count_cons,List.count_cons] at one
      split at one <;> split at one <;> try omega
      exact ⟨by simpa using ‹¬(b.a == q) = true›,by simpa using ‹¬(b.b == q) = true›,by omega⟩
    obtain ⟨ai,bi,ei⟩ := skip i (ri.ref (List.mem_append_right _ List.mem_cons_self) _) ci
    obtain ⟨aj,bj,ej⟩ := skip j (rj.ref (List.mem_append_right _ (List.mem_cons_of_mem _ ht)) _) cj
    refine ih ?_ ch.2.2.2 snd.tail ei ej
    intro q hqi ne ne'
    rcases List.mem_cons.mp hqi with rfl|hq
    · obtain ⟨_,hh⟩ := Box.table snd.head
      exact hh.agree hx hy (by rw [agree _ ch.1 ai aj,agree _ ch.2.1 bi bj])
    exact agree _ hq ne ne'

theorem Opt.same_out {s f : Sig} {A : Sig → Prop} {n : Net} (h : Opt D s A n)
    (e : Same D f s) : Opt D f A n :=
  ⟨{ h.run with result := e.trans h.run.result },h.src,fun m r =>
    h.low m { r with result := e.symm.trans r.result }⟩

namespace Restriction

theorem Model.fill {s : Sig} {f : Quint → Bool} (m : Model D s v U f quint) (x : Bits) :
    ∃ t, ∀ i ∈ U, v x i = v (m.row t) i := by
  classical
  let z : Bits := fun i => xor (v x i) (if hi : i ∈ U then (m.read _ hi).choose else false)
  obtain ⟨t,ht⟩ := assign m.perm z (fun T _ => quint_assign T)
  refine ⟨t,fun i hi => ?_⟩
  rw [(m.read i hi).choose_spec,ht i hi]
  unfold z
  rw [dite_eq_left hi,Bool.xor_comm (v x i),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

end Restriction

end KnuthNet
