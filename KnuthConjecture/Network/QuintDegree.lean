import KnuthConjecture.Network.CostlyFaces
import KnuthConjecture.Network.ControlDegree

set_option autoImplicit false

/-! # Combining a top-degree monomial with a three-bit equality restriction -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open Degree TableSearch Agreement

variable {α : Type} {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j k : Nat} {g : Box} {L : List (α → Bool)} {f : α → Bool}

def FullDegree (f : α → Bool) (L : List (α → Bool)) :=
  ∃ (ρ : Bits → α) (Z : List Bits), Z.length = L.length ∧ Z ≠ [] ∧
    (∀ a ∈ L, ∀ z ∈ Z, ∀ x, a (ρ (xorDir x z)) = xor (a (ρ x)) (a (ρ z))) ∧
    test (fun _ => false) Z (f ∘ ρ) = true

theorem FullDegree.ands (h : FullDegree f L) (m : Model D s v U f L)
    (ch : Chain U G o) (snd : Sound D v G) (ans : Same D s (wire v o)) :
    L.length ≤ (G.filter Box.conj).length + 1 := by
  obtain ⟨ρ,T,l,ne,lin,odd⟩ := h
  have par : Parity D (sample (m.row ∘ ρ) (fun _ => false) T) := sample_parity (fun _ => m.valid _)
  have blind : Blind (sample (m.row ∘ ρ) (fun _ => false) T) v U T.length := by
    apply sample_blind
    intro z mz i hi
    obtain ⟨p,hp⟩ := m.read i hi
    refine ⟨m.label i (ρ z),fun y => ?_⟩
    have mem := m.perm.mem_iff.mpr (List.mem_map_of_mem hi)
    simp only [Function.comp_apply,hp,lin _ mem z mz,← Bool.xor_assoc,
      Bool.xor_comm (m.label i (ρ z))]
  apply Nat.le_of_not_gt
  intro sm
  have e := blind.program par ch snd ans (by omega)
  obtain ⟨p,hp⟩ := m.out
  rw [sample_eval (ρ := m.row ∘ ρ) (f := f ∘ ρ) (b := p) (fun _ => hp _) ne,odd] at e
  contradiction

theorem Edge.lower {u w : α} (e : Edge f L u w)
    (deg : FullDegree f L) (ess : Essential f L) (pos : 0 < L.length) :
    Lower f L (L.length + 1) := by
  have chg := ess.changes pos
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨H,r,h,le⟩ := m.active chg ess ch snd ans nd
  have l := m.perm.length_eq
  rw [List.length_map] at l
  have a := deg.ands m h.chain h.sound h.result
  apply Nat.le_of_not_gt
  intro lt
  have cross := e.paired m h (by omega)
  have bound := cross_le (x := m.row u) (y := m.row w) (v := v) (G := H)
  have eq := (List.filter_append_perm Box.conj H).length_eq
  rw [List.length_append] at eq
  omega

theorem Edge.fixed {u w : α} (e : Edge f L u w)
    (deg : FullDegree f L) (m : Model D s v U f L)
    (h : Active D s U G v o) (sm : G.length ≤ L.length + 1)
    (hg : g ∈ G) (hc : g.conj = false) (hr : g.reads i)
    (hi : i ∈ U) (same : m.label i u = m.label i w) : False := by
  let p := fun g : Box => !g.conj
  let q := crossing (m.row u) (m.row w) v
  have incl : (G.filter p).filter q = G.filter q := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro t _
    unfold q crossing p
    cases t.conj <;> simp
  have l := m.perm.length_eq
  rw [List.length_map] at l
  have a := deg.ands m h.chain h.sound h.result
  have cross := e.paired m h (by omega)
  have eq := (List.filter_append_perm Box.conj G).length_eq
  rw [List.length_append] at eq
  have le := List.length_filter_le q (G.filter p)
  rw [incl] at le
  have len : ((G.filter p).filter q).length = (G.filter p).length := by
    rw [incl];unfold q p at *; omega
  have both := List.length_filter_eq_length_iff.mp len _ (List.mem_filter.mpr ⟨hg,by simp [p,hc]⟩)
  have no : moves (m.row u) (m.row w) v i = false := by rw [m.moves _ _ hi,same,Bool.xor_self]
  simp only [q,crossing,Bool.and_eq_true] at both
  rcases hr with rfl|rfl
  · exact Bool.false_ne_true (no.symm.trans both.1.2)
  exact Bool.false_ne_true (no.symm.trans both.2)

#print axioms Edge.lower
#print axioms Edge.fixed

end KnuthNet.Restriction
