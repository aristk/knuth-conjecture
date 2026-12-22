import KnuthConjecture.Network.ControlDegree
import KnuthConjecture.Network.UsefulAnd
import KnuthConjecture.Network.GateFacts

set_option autoImplicit false

/-! # Every control read costs one of the three necessary ANDs -/

namespace KnuthNet.Restriction.Control

open KnuthMatrix KnuthChart

open Agreement TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {g : Box}

open Degree

structure Tight (m : Panel D s v U) (G : Program) (o i : Nat) extends Active D s U G v o where
  mem : i ∈ U
  ctrl : m.label i = W
  small : G.length ≤ 5

variable {m : Panel D s v U}

theorem Tight.count (h : Tight m G o i) :
    (G.filter Box.conj).length = 3 ∧ ∀ g ∈ G, g.conj = false → paired m g = true := by
  let p := fun g : Box => !g.conj
  have a := ands m h.toActive
  have l := pair_count m h.toActive h.small
  have len := (List.filter_append_perm Box.conj G).length_eq
  rw [List.length_append] at len
  have incl : (G.filter p).filter (paired m) = G.filter (paired m) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro g _
    unfold paired crossing p
    cases g.conj <;> simp
  have sub := List.length_filter_le (paired m) (G.filter p)
  rw [incl] at sub
  have sm := h.small
  unfold p at *
  refine ⟨by omega,fun g hg hc => ?_⟩
  have eq : ((G.filter (fun g => !g.conj)).filter (paired m)).length =
      (G.filter (fun g => !g.conj)).length := by rw [incl];omega
  apply List.length_filter_eq_length_iff.mp eq g
  exact List.mem_filter.mpr ⟨hg,by simp [hc]⟩

theorem Tight.effective (h : Tight m G o i) (hg : g ∈ G) (hc : g.conj = true) :
    ¬Static (inside m) v g := by
  intro off
  classical
  let p := fun a : Box => decide (a ≠ g) && a.conj
  have short : (G.filter p).length < (G.filter Box.conj).length := by
    unfold p
    rw [← List.filter_filter]
    apply Nat.lt_of_not_ge
    intro le
    have := List.length_filter_eq_length_iff.mp
      (Nat.le_antisymm (List.length_filter_le _ _) le) _ (List.mem_filter.mpr ⟨hg,hc⟩)
    simp at this
  have e := (whole_test m).useful (whole_parity m) h.chain (h.sound.restrict (sub m))
    (h.result.restrict (sub m)) p (by
      intro a _ ha eq
      have : a = g := by simpa [p,ha] using eq
      exact this.symm ▸ off) (by rw [h.count.1] at short;omega)
  exact Bool.false_ne_true (e.symm.trans (top m))

theorem Tight.read_and (h : Tight m G o i) (hg : g ∈ G) (hr : g.reads i) : g.conj = true := by
  apply Classical.byContradiction
  intro hf
  have eq := h.count.2 g hg (by simpa using hf)
  have inv : moves (corner m false) (corner m true) v i = false := by
    rw [switched m h.mem h.ctrl h.mem];simp
  simp only [paired,crossing,Bool.and_eq_true] at eq
  rcases hr with rfl|rfl
  · exact Bool.false_ne_true (inv.symm.trans eq.1.2)
  exact Bool.false_ne_true (inv.symm.trans eq.2)

theorem Tight.private_control (h : Tight m G o i) :
    ∃ g ∈ G, g.reads i ∧ Sole G o i g := by
  have ne : i ≠ o := by
    rintro rfl
    have e := (whole_test m).output (whole_parity m) h.mem (h.result.restrict (sub m)) (by decide)
    exact Bool.false_ne_true (e.symm.trans (top m))
  obtain ⟨g,hg,hr⟩ := (of_ref (h.used _ h.mem)).resolve_left ne
  let p (g : Box) := i == g.a || i == g.b
  have read (g : Box) : p g = true ↔ g.reads i := by simp [p,Box.reads]
  let q (g : Box) := !p g && g.conj
  have two : 2 ≤ (G.filter q).length := by
    apply Nat.le_of_not_gt
    intro l
    have fix : Fixed (base m) (wire v i) := by
      obtain ⟨a,ha⟩ := m.read i h.mem
      refine ⟨a,?_⟩
      rintro _ ⟨t,rfl⟩
      simp [wire,ha,h.ctrl,W]
    have e := (face_test m).useful (base_parity m) h.chain (h.sound.restrict (base_sub m))
      (h.result.restrict (base_sub m)) q (by
        intro a _ ha eq
        have := (read a).mp (by simpa [q,ha] using eq)
        rcases this with e|e
        · exact .inl (e ▸ fix)
        exact .inr (e ▸ fix)) (by omega)
    exact Bool.false_ne_true (e.symm.trans (bottom m))
  let L := (G.filter Box.conj).filter p
  have len : L.length ≤ 1 := by
    have d := (List.filter_append_perm p (G.filter Box.conj)).length_eq
    rw [List.length_append,h.count.1,List.filter_filter,List.filter_filter] at d
    unfold L
    rw [List.filter_filter]
    unfold q at two
    omega
  have incl {b} (hb : b ∈ G) (r : b.reads i) : b ∈ L :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hb,h.read_and hb r⟩,(read b).mpr r⟩
  refine ⟨g,hg,hr,ne,fun b hb r => ?_⟩
  have small {T : List Box} (le : T.length ≤ 1) (a c) (ma : a ∈ T) (mc : c ∈ T) : a = c := by
    match T with
    | [] => contradiction
    | [_] => exact (List.eq_of_mem_singleton ma).trans (List.eq_of_mem_singleton mc).symm
    | _ :: _ :: _ => simp at le
  exact small len _ _ (incl hb r) (incl hg hr)

#print axioms Tight.private_control

end KnuthNet.Restriction.Control
