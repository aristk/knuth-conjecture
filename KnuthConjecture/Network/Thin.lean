import KnuthConjecture.Network.ReadTree
import KnuthConjecture.Network.HardFace

set_option autoImplicit false

/-! # One extra occurrence

A live program with as many gates as inputs has just one signal
with two readers. If it is a primary, the program is a formula with
that leaf repeated. Otherwise contract a private input pair. Only
the new input can then be the distinguished leaf.
-/

namespace KnuthNet.Restriction
open KnuthMatrix TableSearch

variable {α β : Type} {L R T P : List (α → Bool)} {a b c f : α → Bool}

inductive Thin (f : α → Bool) : List (α → Bool) → List (α → Bool) → Prop
  | twice {L P R : List (α → Bool)} {a : α → Bool}
      (allowed : a ∈ P) (perm : L.Perm (a :: R)) (tree : Tree a R 2 f) : Thin f L P
  | join {L P R : List (α → Bool)} {a b : α → Bool} {q : Bool → Bool → Bool}
      (perm : L.Perm (a :: b :: R)) (op : Binary q) (det : Determines f (pair q a b :: R))
      (price : ¬Lower f (pair q a b :: R) (R.length + 2))
      (next : Thin f (pair q a b :: R) [pair q a b]) : Thin f L P

theorem Thin.perm (h : Thin f L P) (hp : L.Perm T) : Thin f T P := by
  cases h with
  | twice u p t => exact .twice u (hp.symm.trans p) t
  | join p b d l n => exact .join (hp.symm.trans p) b d l n

theorem Thin.sample (h : Thin f L P) (t : β → α) :
    Thin (f ∘ t) (pull t L) (pull t P) := by
  induction h with
  | twice u p k =>
    exact .twice (List.mem_map_of_mem u) (p.map _) (k.pull t)
  | @join L P R a b q p op d l _ ih =>
    refine .join (p.map _) op (d.pull t) ?_ ih
    intro low
    apply l
    apply Lower.of_pull t
    rw [List.length_map] at low
    exact low

namespace Thin

private theorem extra {U V : List Nat} (nd : U.Nodup) (sub : U ⊆ V)
    (len : V.length = U.length + 1) : ∃ i, (i :: U).Perm V := by
  induction U generalizing V with
  | nil =>
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨_,.rfl⟩
  | cons j U ih =>
    have hp := List.perm_cons_erase (sub List.mem_cons_self)
    rw [hp.length_eq,List.length_cons] at len
    obtain ⟨i,hi⟩ := ih (List.nodup_cons.mp nd).2 (V := V.erase j) (by
      intro k hk
      have ne : k ≠ j := fun e => (List.nodup_cons.mp nd).1 (e ▸ hk)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hk))) (by simpa using len)
    exact ⟨i,(List.Perm.swap _ _ _).trans ((hi.cons _).trans hp.symm)⟩

private theorem unfold_program {D : Domain} {s : Sig} {v : Values} {U : List Nat}
    {G : Program} {o i : Nat} (h : Active D s U G v o) (m : Model D s v U f L)
    (perm : (i :: (U ++ ids G)).Perm (refs G o)) (allowed : i ∈ U → m.label i ∈ P) :
    Thin f L P := by
  induction G generalizing L P U with
  | nil =>
    have e := perm.length_eq
    simp [refs,ids] at e
    have := h.chain
    simp [Chain,e] at this
  | cons g G ih =>
    by_cases hi : i ∈ U
    · exact .twice (allowed hi) (m.perm.trans ((List.perm_cons_erase hi).map _))
        (Tree.repeated m h hi perm)
    have ne := h.different g List.mem_cons_self
    let V := (U.erase g.a).erase g.b
    have hb := List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr h.chain.2.1)
    have p : U.Perm (g.a :: g.b :: V) := (List.perm_cons_erase h.chain.1).trans (hb.cons _)
    have sub : V ⊆ U := fun _ hm => List.erase_subset (List.erase_subset hm)
    have step : (i :: ((g.dst :: V) ++ ids G)).Perm (refs G o) := by
      have eq := (((p.append_right _).cons i).symm.trans perm)
      have mov : (g.a :: g.b :: i :: (V ++ ids (g :: G))).Perm
          (i :: g.a :: g.b :: (V ++ ids (g :: G))) :=
        ((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)
      exact (List.perm_middle.symm.cons _).trans ((mov.trans eq).cons_inv.cons_inv)
    have chain := residual (T := V) h sub (by
      intro j hj hu
      rcases List.mem_cons.mp (step.mem_iff.mpr hu) with rfl | hm
      · exact (hi hj).elim
      rcases List.mem_append.mp hm with hm | hm
      · exact (List.mem_cons.mp hm).resolve_left (fun e => h.chain.2.2.1 (e ▸ hj))
      exact (h.chain.2.2.2.sep (List.mem_cons_of_mem _ hj) hm).elim)
    have act : Active D s (g.dst :: V) G v o := by
      refine ⟨chain,h.sound.tail,h.result,h.live.tail h.chain,?_,?_,
        fun u hu => h.different u (List.mem_cons_of_mem _ hu)⟩
      · exact fun _ hm => step.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
      exact List.nodup_cons.mpr ⟨fun e => h.chain.2.2.1 (sub e),(h.nd.erase _).erase _⟩
    obtain ⟨q,hq,d,hd⟩ := m.gate h
    let z := pair q (m.label g.a) (m.label g.b)
    let n := m.next (g := g) (a := z) sub h.chain.2.2.1 ⟨d,hd⟩
    refine .join (m.perm.trans (p.map _)) hq ?_ ?_ (ih act n step ?_)
    · exact fun x y e => n.inputs chain act.sound act.result (fun _ hm => hm) x y
        (fun _ hm => e _ (n.perm.mem_iff.mpr hm))
    · intro low
      have hh := low.cost chain act.sound act.result act.nd n
      have k := step.length_eq
      simp only [length_refs,ids,List.length_append,List.length_cons,List.length_map] at k hh
      omega
    intro hm
    have he := (List.mem_cons.mp hm).resolve_right (fun t => hi (sub t))
    simp [n, Model.next, he, z]

theorem of_active {D : Domain} {s : Sig} {v : Values} {U : List Nat}
    {G : Program} {o : Nat} (h : Active D s U G v o) (m : Model D s v U f L)
    (eq : G.length = U.length) : Thin f L L := by
  obtain ⟨i,p⟩ := extra (h.chain.names h.nd) (V := refs G o) (by
    intro i hi
    rcases List.mem_append.mp hi with hm | hm
    · exact h.used _ hm
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp hm
    exact h.live _ hg) (by simp [length_refs,ids,eq];omega)
  exact unfold_program h m p (fun e => m.perm.mem_iff.mpr (List.mem_map_of_mem e))

end Thin

theorem by_thin (size : 2 ≤ L.length) (miss : Missing f L (L.length+1))
    (low : Lower f L L.length) (no : ¬ Thin f L L) : Lower f L (L.length+1) := by
  refine ⟨low.changes,?_⟩
  intro D s v U G o hc hs hr nd m
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨g,H,r,h,le⟩ := m.start low.changes miss hc hs hr nd lt size
  have := low.cost h.chain h.sound h.result nd m
  have len := m.perm.length_eq
  rw [List.length_map] at len
  exact no (.of_active h m (by rw [List.length_cons] at *; omega))

end KnuthNet.Restriction
