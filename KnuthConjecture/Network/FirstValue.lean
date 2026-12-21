import KnuthConjecture.Network.FixXor

set_option autoImplicit false

/-! # Either remove three gates or commute a private XOR -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


theorem Chain.first_free (h : Chain U (g::G) o) (hs : Sound D v (g::G))
    (hl : Live (g::G) o) (ho : ¬Fixed D (wire v o)) (hq : q ∈ U)
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ≠ q) (hf : FreeAt D (wire v o) v V q)
    (hg : g.conj = false) (hr : g.reads q) (two : (refs (g::G) o).count q = 2)
    (hit : ReachesAnd D v U (g::G) q) :
    SavesThree D v V (g::G) o ∨
      ∃ H w, Later D v w U (g::G) H o q g.dst ∧ g.dst ≠ o ∧
        ∀ A ∈ g::G, A.conj = true → ¬A.reads g.dst := by
  obtain ⟨diff,once⟩ := hit.distinct h hs hq hg hr two
  obtain ⟨i,hi,ni⟩ := hr.other diff
  have free := hf.first_xor hs hg hr hi ni.symm ((hv i).mpr ⟨hi.mem h.1 h.2.1,ni⟩)
  have tail := h.2.2.2
  have choice (b) := free.select b
  have fixed (b) : Fixed (fun x => D x ∧ v x g.dst = b) (wire v g.dst) :=
    ⟨b,fun _ e => e.2⟩
  have no : g.dst ≠ o := fun e => (choice false).varies ho (e ▸ fixed false)
  by_cases many : 2 ≤ (refs G o).count g.dst
  · have cutoff (l) : l ∈ U ↔ l ∈ g.dst :: U ∧ l ∉ [g.dst] := by
      by_cases eq : l = g.dst <;> simp [eq,h.2.2.1]
    have sub : ∀ x, (D x ∧ v x g.dst = false) → D x := fun _ e => e.1
    obtain ⟨_,_,ch,ss,eq,len,_⟩ := tail.mark_many (hl.tail h) (hs.tail.restrict sub)
      ((choice false).varies ho) (by simp) (by simp) cutoff (L := []) (by simp) (by simp)
      (by simp [fixed false]) (by simp)
    simp at len
    exact .inl (h.first_value hs hv hg hr hi ni.symm (choice false) sub (fixed false)
      ch ss eq (by omega))
  have mem := hl.first h
  have := List.count_pos_iff.mpr mem
  have one : (refs G o).count g.dst = 1 := by omega
  obtain ⟨A,ha,hc⟩ := (of_ref mem).resolve_left no
  cases hx : A.conj with
  | true =>
    obtain ⟨b,hb⟩ := Box.blocked_value (hs.tail _ ha) hx hc
    have sub : ∀ x, (D x ∧ v x g.dst = b) → D x := fun _ e => e.1
    obtain ⟨_,_,ch,ss,eq,len,off⟩ := tail.drop_lone (hs.tail.restrict sub)
      (hl.tail h) ((choice b).varies ho) ha hb
    have none := (off _ hc (by omega)).1
    have ok := ch.change (V := U) (fun u he hu => (List.mem_cons.mp hu).resolve_left
      (fun e => none (e ▸ he))) (fun _ hm => ch.sep (List.mem_cons_of_mem _ hm))
    exact .inl (h.first_value hs hv hg hr hi ni.symm (choice b) sub (fixed b)
      ok ss eq len)
  | false =>
    have nq := hit.off h hs hq hg hr hi ni.symm once one ha hx hc
    obtain ⟨H,w,hp⟩ := h.postpone hs hg hr hi ni.symm one (Nat.le_of_eq once) ha hc hx nq
    refine .inr ⟨_,_,hp,no,?_⟩
    intro B hb hh he
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [hg] at hh
    rw [(sole_of_count ha hc one).only _ hb he,hx] at hh
    contradiction

end KnuthNet
