import KnuthConjecture.Network.PortBudget
import KnuthConjecture.Network.MovingCount
import KnuthConjecture.Network.HeavyFive

set_option autoImplicit false

/-! # The gates that survive a fixed primary -/

namespace KnuthNet.Heavy

open KnuthMatrix KnuthChart KnuthEquality Restriction TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o q : Nat} {p : Bool} {L : List (Quint → Bool)}
variable {E : Domain} {t : Sig} {g : Box}

structure Slice (D : Domain) (s : Sig) (v : Values) (U : List Nat) (G : Program) (o q : Nat)
    extends Active D s U G v o where
  mem : q ∈ U
  fixed : Fixed D (wire v q)
  price : G.length + U.length ≤ 14

def off (q : Nat) (g : Box) : Bool := !(g.a == q || g.b == q)

def both (q : Nat) (g : Box) := off q g && g.conj

def compares (q : Nat) (g : Box) := off q g && !g.conj

theorem partition (G : Program) (q : Nat) :
    (G.filter (both q)).length + (G.filter (compares q)).length = (G.filter (off q)).length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    cases t : off q g <;> cases b : g.conj <;> simp [both,compares,t,b] <;> omega

namespace Slice

variable (h : Slice D s v U G o q)
include h

theorem spend (chg : ¬Fixed D s) : (G.filter (off q)).length < G.length := by
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro he
  rcases of_ref (h.used _ h.mem) with rfl|⟨g,m,r⟩
  · exact chg (h.result.fixed h.fixed)
  have := List.length_filter_eq_length_iff.mp he _ m
  rcases r with rfl|rfl <;> simp [off] at this

theorem charge {α : Type} {L : List (α → Bool)} {f : α → Bool} {d : Nat}
    (m : Model D s v (U.erase q) f L) (low : Restriction.Lower f L d) :
    d + U.length + 1 ≤ 14 := by
  obtain ⟨H,r,ch,snd,ans,le,_⟩ := h.chain.mark_many (M := [q]) (V := U.erase q) (L := [])
    h.live h.sound (fun e => m.varies low.changes (h.result.fixed e)) (by simp [h.mem])
    (by simp) (by intro i; simp [h.nd.mem_erase_iff,and_comm]) (by simp) (by simp)
    (by simpa using h.fixed) (by simp)
  have := low.cost ch snd (h.result.trans ans) (h.nd.erase _) m
  have := List.count_pos_iff.mpr (h.used _ h.mem)
  simp only [List.map_singleton,List.sum_singleton] at le
  have := h.price
  omega

open Agreement

theorem compare (m : Model D s v (U.erase q) (checkSix false false) quint) :
    4 ≤ (G.filter (compares q)).length := by
  let x := m.row (pure false)
  let y := m.row (pure true)
  have co := m.opposite_free
  have len := m.perm.length_eq
  rw [List.length_map,List.length_erase_of_mem h.mem,show quint.length = 5 from rfl] at len
  have f : moves x y v q = false := by
    obtain ⟨p,hp⟩ := h.fixed
    change xor (wire v q x) (wire v q y) = false
    rw [hp x co.left,hp y co.right,Bool.xor_self]
  have count : (U.filter (moves x y v)).length = 5 := by
    rw [((List.perm_cons_erase h.mem).filter _).length_eq,List.filter_cons,
      f,List.filter_eq_self.mpr co.change]
    simpa [List.length_erase_of_mem h.mem] using len.symm
  have := h.price
  have le := comparisons_on_face h.toActive (by omega) co.left co.right co.accepts count
    (fun z => by
      obtain ⟨u,hu,inp,e⟩ := co.inputs z rfl
      refine ⟨u,hu,?_,e⟩
      intro i hi
      by_cases d : i = q
      · subst i
        obtain ⟨p,hp⟩ := h.fixed
        unfold Follow
        cases b : z q
        · exact (hp u hu).trans (hp x co.left).symm
        exact (hp u hu).trans (hp y co.right).symm
      exact inp _ (h.nd.mem_erase_iff.mpr ⟨d,hi⟩))
  have sub : (G.filter (crossing x y v)).length ≤ (G.filter (compares q)).length := by
    apply sub_count
    intro g hg
    simp only [crossing,Bool.and_eq_true] at hg
    have ne (i) (m : moves x y v i = true) : i ≠ q := by rintro rfl; rw [f] at m; contradiction
    simp [compares,off,ne _ hg.1.2,ne _ hg.2,hg.1.1]
  change 5 ≤ (G.filter (crossing x y v)).length + 1 at le
  omega

end Slice

end KnuthNet.Heavy
