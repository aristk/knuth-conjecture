import KnuthConjecture.Network.OpenBypass

set_option autoImplicit false

/-! # Cutting two ordinary outputs and pruning the remaining program -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

theorem Chain.cut_gate (h : Chain U G o) (hg : g ∈ G) :
    Chain (g.dst :: U) (G.erase g) o := by
  induction G generalizing U with
  | nil => contradiction
  | cons t G ih =>
    by_cases e : t = g
    · subst t
      rw [List.erase_cons_head]
      exact h.2.2.2
    have mem := (List.mem_cons.mp hg).resolve_left (Ne.symm e)
    have ne : t.dst ≠ g.dst := fun eq => h.2.2.2.sep List.mem_cons_self (mem_ids.mpr ⟨_,mem,eq.symm⟩)
    have hh := ih h.2.2.2 mem
    rw [List.erase_cons_tail (by simpa using e)]
    have ep : (g.dst :: t.dst :: U).Perm (t.dst :: g.dst :: U) := .swap _ _ _
    exact ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2.1,by simp [ne,h.2.2.1],
      hh.change (fun _ _ => ep.mem_iff.mp) (fun _ e => hh.sep (ep.mem_iff.mpr e))⟩

theorem Chain.live_part (h : Chain U G o) :
    ∃ H L, G.Perm (L ++ H) ∧ Chain U H o ∧ Live H o := by
  induction len : G.length using Nat.strongRecOn generalizing G with
  | ind len ih =>
    by_cases hd : Live G o
    · exact ⟨G,[],.refl _,h,hd⟩
    obtain ⟨J,sub,hh,hj⟩ := h.dead hd
    obtain ⟨H,L,perm,hc,hl⟩ := ih J.length (by omega) hj rfl
    obtain ⟨K,hk⟩ := sub.exists_perm_append
    exact ⟨H,K ++ L,hk.trans (List.perm_append_comm.trans (by
      rw [List.append_assoc];exact perm.append_left K)),hc,hl⟩

theorem Chain.rest {A : Box} (h : Chain U G o) (hp : G.Perm (g :: H)) (ha : A ∈ H) :
    A ≠ g := fun e => (List.nodup_cons.mp ((hp.map Box.dst).nodup_iff.mp h.nd)).1
      (List.mem_map.mpr ⟨_,ha,congrArg Box.dst e⟩)

structure TwoCore (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p : Nat) (b : Bool) (g T : Box) (w : Bits) (H L : Program) : Prop
    extends TwoOpen σ n a q i j r p b g T w where
  perm : n.G.Perm (g :: T :: (L ++ H))
  core : Chain (g.dst :: T.dst :: n.U) H n.o
  live : Live H n.o

theorem TwoOpen.prune (h : TwoOpen σ n a q i j r p b g T w) :
    ∃ H L, TwoCore σ n a q i j r p b g T w H L := by
  have t := h.fit.run.chain.cut_gate h.other
  have mem := (List.mem_erase_of_ne h.toTwoReaders.ne).mpr h.gate
  obtain ⟨H,L,hp,hc,hl⟩ := (t.cut_gate mem).live_part
  exact ⟨_,_,h,(List.perm_cons_erase h.other).trans
    (((List.perm_cons_erase mem).trans (hp.cons _)).cons _ |>.trans (.swap _ _ _)),hc,hl⟩

namespace TwoCore

variable (h : TwoCore σ n a q i j r p b g T w H L)
include h

theorem swap : TwoCore σ n a q i j r p b T g w H L := by
  have ep : (g.dst :: T.dst :: n.U).Perm (T.dst :: g.dst :: n.U) := .swap _ _ _
  exact ⟨h.toTwoOpen.swap,h.perm.trans (.swap _ _ _),
    h.core.change (fun _ _ => ep.mem_iff.mp) (fun _ e => h.core.sep (ep.mem_iff.mpr e)),h.live⟩

theorem flip_pair : TwoCore σ n a q j i r p b g T w H L :=
  ⟨h.toTwoOpen.flip_pair,h.perm,h.core,h.live⟩

theorem excludes (hl : A ∈ L ++ H) : A ≠ g :=
  h.fit.run.chain.rest h.perm (List.mem_cons_of_mem _ hl)

theorem old (hl : A ∈ H) : A ∈ n.G ∧ A ≠ g ∧ A ≠ T := by
  have hh := List.mem_append_right L hl
  exact ⟨h.perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)),
    h.excludes hh,h.swap.excludes hh⟩

theorem seen : g.dst ∈ refs H n.o := h.visible h.core fun _ => h.old

theorem count :
    q ∉ (n.turn q r).R.flatten ∧ q ≠ n.o ∧ ∀ l ∈ n.G, l.reads q → l = g ∨ l = T :=
  (show TwoReaders (n.turn q r) q g T from ⟨h.gate,h.conj,h.arg,h.other,h.and₂,h.next,h.toTwoReaders.ne⟩).count
    (List.mem_append_left _ List.mem_cons_self) (by simp [h.twice])

theorem gone : q ∉ refs H n.o := by
  intro e
  rcases of_ref e with eq | ⟨l,hl,lq⟩
  · exact h.count.2.1 eq
  exact (not_or.mpr (h.old hl).2) (h.count.2.2 _ (h.old hl).1 lq)

end TwoCore

#print axioms TwoOpen.prune
end KnuthNet
