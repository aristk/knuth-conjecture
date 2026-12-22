import KnuthConjecture.Network.MajorityRun

set_option autoImplicit false

/-! # The signals reaching the penultimate and final ANDs -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

open Block TableSearch

variable {D : Domain} {s : Sig} {n : Net} {i j k : Nat} {N M T g : Box}
    {r : Model D s n.v n.X (Block.neg false) quint}

theorem Below.plus {a b f} (l : Below a b) (lin : Lin f) : Below a (add b f) := by
  rcases l with l|l
  · exact .inl (l.add lin)
  right
  rw [show add (add b f) a = add (add b a) f from funext fun _ =>
    by simp [add,Bool.xor_left_comm,Bool.xor_comm]]
  exact l.add lin

theorem Above.plus {a b c f} (l : Above a b c) (lin : Lin f) : Above a b (add c f) := by
  rcases l with l|l
  · exact .inl (l.plus lin)
  right
  rw [show add (add c f) b = add (add c b) f from funext fun _ =>
    by simp [add,Bool.xor_left_comm,Bool.xor_comm]]
  exact l.add lin

theorem self_lin (f) : Lin (add f f) :=
  Const.lin ⟨false,fun _ => Bool.xor_self _⟩

variable (h : Setup n r i N)
include h

theorem Setup.flow {P : Fn → Prop}
    (plus : ∀ {a b}, P a → Lin b → P (add a b))
    {U L o} (ch : Chain U L o) (sub : L ⊆ n.G)
    (base : ∀ j ∈ U, j ≠ i → P (value r j))
    (fresh : ∀ t ∈ L, t.conj = true → P (value r t.dst)) (ne : o ≠ i) : P (value r o) := by
  induction L generalizing U with
  | nil => exact base _ ch ne
  | cons g L ih =>
    have inc : L ⊆ g :: L := fun _ => List.mem_cons_of_mem _
    apply ih ch.2.2.2 (List.Subset.trans inc sub) _ (fun t ht => fresh _ (inc ht))
    intro j hj nj
    rcases List.mem_cons.mp hj with rfl|hj
    · by_cases and : g.conj = true
      · exact fresh _ List.mem_cons_self and
      obtain ⟨k,read,diff,_,f,lit,e⟩ := h.step (sub List.mem_cons_self) (Bool.eq_false_iff.mpr and)
      rw [e]
      exact plus (base _ (read.mem ch.1 ch.2.1) diff) lit.lin
    exact base _ hj nj

theorem Setup.distinct : n.G.Nodup :=
  (List.pairwise_map.mp h.act.chain.nd).imp (fun ne e => ne (congrArg Box.dst e))

theorem Setup.inputs {L R : Program} (eq : n.G = L ++ g :: R)
    (ne : g ≠ N) (rd : g.reads j)
    {P : Fn → Prop} (start : ∀ {f}, Lin f → P f)
    (plus : ∀ {a b}, P a → Lin b → P (add a b))
    (fresh : ∀ t ∈ L, t.conj = true → P (value r t.dst)) : P (value r j) := by
  have ch := h.act.chain
  rw [eq] at ch
  exact h.flow plus (Control.initial ch (Control.incoming ch rd))
    (by rw [eq];exact List.subset_append_left _ _)
    (fun _ m e => start (h.primary m e).lin) fresh
    (h.other (eq ▸ List.mem_append_right _ List.mem_cons_self) ne rd)

theorem Setup.below {L : Program} (eq : n.G = L ++ [T])
    (ands : ∀ t ∈ L, t.conj = true → t = N ∨ t = M)
    (mem : M ∈ L) (ne : M ≠ N) (rd : M.reads j) : Below (value r N.dst) (value r j) := by
  obtain ⟨P,S,e⟩ := List.append_of_mem mem
  have nd := h.distinct
  rw [e,List.append_assoc] at eq
  rw [eq] at nd
  apply h.inputs (L := P) (R := S ++ [T]) eq ne rd (fun a => .inl a) Below.plus
  intro t ht hand
  have mt : t ∈ L := by rw [e];exact List.mem_append_left _ ht
  have ne' : t ≠ M := (List.nodup_append.mp nd).2.2 _ ht _ List.mem_cons_self
  rw [(ands _ mt hand).resolve_right ne']
  exact .inr (self_lin _)

theorem Setup.above {L : Program} (eq : n.G = L ++ [T])
    (ands : ∀ t ∈ L, t.conj = true → t = N ∨ t = M)
    (ne : T ≠ N) (rd : T.reads j) : Above (value r N.dst) (value r M.dst) (value r j) := by
  apply h.inputs eq ne rd (fun a => .inl (.inl a)) Above.plus
  intro t ht hand
  rcases ands _ ht hand with rfl|rfl
  · exact .inl (.inr (self_lin _))
  exact .inr (self_lin _)

end KnuthNet.Restriction.Majority
