import KnuthConjecture.Network.Net

set_option autoImplicit false

/-!
# Rebuilding the full computation after a linear restriction

The multiplicities of the new physical ports need not agree with
those of the routed ports. The exact gate balance uses the latter
only until the suffix has been reconstructed.
-/

namespace KnuthNet

open KnuthMatrix

def Net.rebuilt (n : Net) (T Z : List Nat) (S : Rows) (f : Wiring) (r : Nat) : Net :=
  ⟨T, Z, S, rewrite f n.G, r, n.v⟩

variable {n : Net} {D : Domain} {s : Sig} {T Z Q : List Nat} {S : Rows}
    {f : Wiring} {r : Nat}

theorem Runs.rebuild (h : Runs D s n) (hl : Live n.G n.o)
    (hp : Solvent n.Y n.R n.P) (ho : ¬Fixed D s)
    (ht : Lin T Z S Q) (hv : Holds D n.v S) (hn : Normal Z S Q)
    (hr : Routes D n.v n.v n.P Q) (hd : ∀ i ∈ T ++ Z, i ∉ ids n.G) :
    ∃ f r, Trace D n.v n.U n.G n.o (T ++ Z) Q f r ∧
      Runs D s (n.rebuilt T Z S f r) ∧
      (n.rebuilt T Z S f r).price + bonus f n.G n.o + n.linearCost =
        n.price + cost T Z S Q := by
  obtain ⟨f, r, hf⟩ := h.chain.trace h.sound (fun hn => ho (h.result.fixed hn)) hr ht.ports hd
  have hm : Runs D s (n.rebuilt T Z S f r) := by
    refine ⟨⟨ht.names, ht.rows, ?_, ht.square⟩, hv, hn.wide, hf.chain, hf.sound,
      h.result.trans hf.result⟩
    exact fun _ hi => (mem_ports.mp hi).2
  refine ⟨f, r, hf, hm, ?_⟩
  have he := h.chain.fee hl hf.action (by rw [hf.output]; simp)
  rw [hf.input] at he
  have hold := h.linear hp
  have hnew := hm.price
  have hh := ht.formula hn.paid
  change (n.rebuilt T Z S f r).price + 2 * S.length =
    T.length + S.flatten.length + (rewrite f n.G).length at hnew
  change (rewrite f n.G).length + n.P.length + bonus f n.G n.o = n.G.length + Q.length at he
  omega

#print axioms Runs.rebuild

theorem Runs.rebuild_move (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (ht : Move D n.v n.X n.Y n.R n.P T Z S Q) (hn : Normal Z S Q) :
    ∃ f r, Trace D n.v n.U n.G n.o (T ++ Z) Q f r ∧
      Runs D s (n.rebuilt T Z S f r) ∧
      (n.rebuilt T Z S f r).price + bonus f n.G n.o + n.linearCost =
        n.price + cost T Z S Q := by
  apply h.rebuild hb.live hb.normal.paid ho ht.lin ht.holds hn ht.route
  intro i hi
  apply h.chain.sep
  rcases List.mem_append.mp hi with hi | hi
  · exact List.mem_append_left _ (ht.inputs i hi)
  exact List.mem_append_right _ (ht.names i hi)

#print axioms Runs.rebuild_move

structure Rebuilt (D : Domain) (s : Sig) (n m : Net) (f : Wiring) : Prop where
  run : Runs D s m
  inputs : ∀ i ∈ m.X, i ∈ n.X
  aux : ∀ i ∈ m.Y, i ∈ n.Y
  val : m.v = n.v
  prog : m.G = rewrite f n.G
  out : f n.o = some m.o
  action : Action f n.G
  faithful : Faithful D n.v f (n.P ++ ids n.G)
  marks : ∀ i ∈ n.P, f i = none ↔ Fixed D (n.port i)

theorem Runs.move (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (ht : Move D n.v n.X n.Y n.R n.P T Z S Q) :
    ∃ m f, Rebuilt D s n m f ∧ m.X = T ∧
      m.price + bonus f n.G n.o + n.linearCost ≤ n.price + cost T Z S Q := by
  obtain ⟨W, J, L, hm, hn, hc, he⟩ := ht.finalize
  obtain ⟨f, r, hf, hrun, hcost⟩ := h.rebuild_move hb ho hm hn
  refine ⟨n.rebuilt T W J f r, f, ⟨hrun, hm.inputs, hm.names, rfl, rfl, hf.output,
    hf.action, hf.faithful, fun _ hi => hf.marked hc hi⟩, rfl, ?_⟩
  exact Nat.le_trans (Nat.le_of_eq hcost) (Nat.add_le_add_left he _)

#print axioms Runs.move

theorem Rebuilt.sources {A : Sig → Prop} {m : Net} (h : Rebuilt D s n m f)
    (ha : Sources D A n) : Sources D A m := by
  constructor
  intro i hi
  unfold Net.port
  rw [h.val]
  exact ha.input i (h.inputs i hi)

#print axioms Rebuilt.sources

theorem Rebuilt.kept {m : Net} (h : Rebuilt D s n m f) (hr : Runs D s n)
    (hl : Live n.G n.o) (he : bonus f n.G n.o = 0)
    {i j : Nat} (hi : i ∈ n.P) (hf : f i = some j) : j ∈ refs m.G m.o := by
  rw [h.prog]
  obtain ⟨ha, hu⟩ := mem_ports.mp hi
  apply hr.chain.keep hl h.action _ h.out ha hu hf
  intro g hg
  cases hb : blocked f g with
  | false => rfl
  | true =>
    have := bonus.block hg hb n.o
    omega

#print axioms Rebuilt.kept

theorem Runs.fix_input (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    {q : Nat} (hq : q ∈ n.X) (hc : Fixed D (n.port q)) :
    ∃ m f, Rebuilt D s n m f ∧ m.X = n.X.erase q ∧
      m.price + bonus f n.G n.o + 1 + n.d q ≤ n.price := by
  obtain ⟨S, Q, hm, he⟩ := h.lin.fix h.holds hq hc
  obtain ⟨m, f, hf, ht, hk⟩ := h.move hb ho hm
  refine ⟨m, f, hf, ht, ?_⟩
  unfold Net.linearCost at hk
  unfold Net.d Net.L
  omega

#print axioms Runs.fix_input

theorem Runs.pivot (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    {q : Nat} {a : Row} {I J : Rows} (hq : q ∈ n.Y) (hc : Fixed D (n.port q))
    (hp : n.R.Perm (I ++ J)) (hi : Isolates n.Y I q) (ha : a ∈ I) :
    ∃ m f, Rebuilt D s n m f ∧
      m.price + bonus f n.G n.o + directPrice n.X n.R n.P q a ≤ n.price := by
  obtain ⟨T, S, Q, hm, he⟩ := h.lin.pivot_move hb.normal h.holds hq hc hp hi ha
  obtain ⟨m, f, hf, _, hk⟩ := h.move hb ho hm
  refine ⟨m, f, hf, ?_⟩
  unfold Net.linearCost at hk
  omega

#print axioms Runs.pivot

end KnuthNet
