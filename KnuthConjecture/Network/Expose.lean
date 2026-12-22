import KnuthConjecture.Network.ColumnTree

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

/-- Unfolding changes neither the AND gates nor their input signals. -/
structure SameAnd (n m : Net) : Prop where
  gates : m.G.filter Box.conj = n.G.filter Box.conj
  signals : ∀ g ∈ n.G, g.conj = true →
    m.port g.a = n.port g.a ∧ m.port g.b = n.port g.b

theorem SameAnd.mem {n m : Net} (h : SameAnd n m) {g : Box} (hc : g.conj = true) :
    g ∈ m.G ↔ g ∈ n.G := by
  have he : g ∈ m.G.filter Box.conj ↔ g ∈ n.G.filter Box.conj := by rw [h.gates]
  simpa [hc] using he

theorem SameAnd.trans {n m t : Net} (h : SameAnd n m) (k : SameAnd m t) : SameAnd n t := by
  refine ⟨k.gates.trans h.gates,?_⟩
  intro g hg hc
  obtain ⟨ha,hb⟩ := h.signals g hg hc
  obtain ⟨ha',hb'⟩ := k.signals g ((h.mem hc).mpr hg) hc
  exact ⟨ha'.trans ha,hb'.trans hb⟩

/-- A column occurring in just one equation can be computed immediately
    before the ordinary program. The other columns keep their total degrees,
    since each operand removed from the equation becomes a program operand. -/
theorem Runs.expose_live {D : Domain} {s : Sig} {n : Net} (h : Runs D s n)
    (hn : Normal n.Y n.R n.P) {q : Nat}
    (hq : q ∈ n.Y) (h1 : n.R.flatten.count q = 1) :
    ∃ m : Net, Runs D s m ∧ Normal m.Y m.R m.P ∧ m.R ⊆ n.R ∧
      m.X = n.X ∧ m.Y = n.Y.erase q ∧ m.price = n.price ∧
      (∀ i ∈ n.U, m.port i = n.port i) ∧ (∀ i ∈ m.U, m.d i = n.d i) ∧
      SameAnd n m ∧ (Live n.G n.o → Live m.G m.o) := by
  obtain ⟨r, S, a, hr, ha, hqa, hqS⟩ := places_one h1
  have hr' : r ∈ n.R := hr.mem_iff.mpr List.mem_cons_self
  have sub (b) (hb : b ∈ S) : b ∈ n.R := hr.mem_iff.mpr (List.mem_cons_of_mem _ hb)
  let U := n.X ++ n.Y.erase q
  have hu : n.U.Perm (q :: U) :=
    ((List.Perm.refl n.X).append (List.perm_cons_erase hq)).trans List.perm_middle
  obtain ⟨hqu, hnd⟩ := List.nodup_cons.mp (hu.nodup_iff.mp h.lin.names)
  have old (i) (hi : i ∈ U) : i ∈ n.U := hu.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have remains (i) (hi : i ∈ n.U) (hne : i ≠ q) : i ∈ U :=
    (List.mem_cons.mp (hu.mem_iff.mp hi)).resolve_left hne
  have rows (i) (hi : i ∈ S.flatten) : i ∈ U := by
    apply remains i _ (fun e => hqS (e ▸ hi))
    exact h.lin.rows i (hr.flatten.mem_iff.mpr (List.mem_append_right r hi))
  have operands (i) (hi : i ∈ a) : i ∈ U := by
    apply remains i _ (fun e => hqa (e ▸ hi))
    exact h.lin.rows i (List.mem_flatten.mpr
      ⟨r, hr', ha.mem_iff.mpr (List.mem_cons_of_mem _ hi)⟩)
  have hw : 2 ≤ a.length := by
    have := hn.wide _ hr'
    rw [ha.length_eq, List.length_cons] at this
    omega
  have hc : Chain (q :: U) n.G n.o :=
    h.chain.change (fun i _ hi => hu.mem_iff.mp hi) (fun _ hi => h.chain.sep (hu.mem_iff.mpr hi))
  have hf : Holds D n.v (r :: S) := h.holds.subset (fun _ hi => hr.mem_iff.mpr hi)
  have he : Same D (wire n.v q) (par n.v a) := hf.perm_row ha _ List.mem_cons_self
  obtain ⟨G, v, hc', hs, hl, hv, hd, hg, live⟩ := hc.prepend_parity h.sound hqu operands hw he
  let m : Net := ⟨n.X, n.Y.erase q, S, G, n.o, v⟩
  have keep (i) (hi : i ∈ n.U ++ ids n.G) : m.port i = n.port i :=
    funext (fun x => hv x i ((hu.append_right _).mem_iff.mp hi))
  have keepU (i) (hi : i ∈ n.U) := keep i (List.mem_append_left _ hi)
  have wide (b) (hb : b ∈ S) := h.wide _ (sub b hb)
  have hm : Runs D s m := by
    refine ⟨⟨hnd, rows, fun i hi => (mem_ports.mp hi).2,
      (h.lin.square.perm hr).drop_private hq hqS⟩, ?_, wide, hc', hs, ?_⟩
    · apply (h.holds.subset sub).congr
      intro i hi
      change Same D (m.port i) (n.port i)
      rw [keepU i (old i (rows i hi))]
      exact Same.refl _ _
    change Same D s (m.port n.o)
    rw [keep n.o h.chain.answer]
    exact h.result
  have deg (i) (hi : i ∈ m.U) : m.d i = n.d i := by
    rw [m.degree hi, n.degree (old _ hi), hr.flatten.count_eq, List.flatten_cons,
      List.count_append, ha.count_eq, List.count_cons,
      ite_eq_right (show ¬ (q == i) = true from fun e => hqu ((beq_iff_eq.mp e).symm ▸ hi))]
    change S.flatten.count i + (refs G n.o).count i = _
    rw [hd i hi]
    omega
  have norm : Normal m.Y m.R m.P := by
    refine ⟨fun b hb => hn.distinct b (sub b hb), wide, ?_, ?_⟩
    · intro i hi
      change 2 ≤ m.d i
      rw [deg i (List.mem_append_right _ hi)]
      exact hn.paid i (List.mem_of_mem_erase hi)
    intro i hi hi'
    change 3 ≤ m.d i
    rw [deg i (List.mem_append_right _ hi)]
    apply hn.branch i (List.mem_of_mem_erase hi)
    change 2 ≤ S.flatten.count i at hi'
    rw [hr.flatten.count_eq, List.flatten_cons, List.count_append]
    omega
  have hand : SameAnd n m := by
    refine ⟨hg,?_⟩
    intro g he _
    obtain ⟨ha,hb⟩ := box_refs he n.o
    exact ⟨keep _ (h.chain.cover _ ha),keep _ (h.chain.cover _ hb)⟩
  have liveness (hl : Live n.G n.o) : Live m.G m.o := by
    apply live hl
    have paid : 2 ≤ n.d q := hn.paid _ hq
    rw [n.degree (List.mem_append_right _ hq), h1] at paid
    exact List.count_pos_iff.mp (by omega)
  refine ⟨m, hm, norm, sub, rfl, rfl, ?_, keepU, deg, hand, liveness⟩
  have hprice := h.price
  rw [hr.length_eq, hr.flatten.length_eq, List.flatten_cons, List.length_append, ha.length_eq,
    List.length_cons, List.length_cons] at hprice
  have hmprice : m.price + 2 * S.length = n.X.length + S.flatten.length + G.length := hm.price
  omega

theorem Runs.expose_column {D : Domain} {s : Sig} {n : Net} (h : Runs D s n)
    (hn : Normal n.Y n.R n.P) (hp : NoPair n.R) {q : Nat}
    (hq : q ∈ n.Y) (h1 : n.R.flatten.count q = 1) :
    ∃ m : Net, Runs D s m ∧ Normal m.Y m.R m.P ∧ NoPair m.R ∧
      m.X = n.X ∧ m.Y = n.Y.erase q ∧ m.price = n.price ∧
      (∀ i ∈ n.U, m.port i = n.port i) ∧ (∀ i ∈ m.U, m.d i = n.d i) ∧
      SameAnd n m := by
  obtain ⟨m, hm, norm, sub, hx, hy, hv, keep, deg, hand, _⟩ := h.expose_live hn hq h1
  exact ⟨m, hm, norm, fun b hb c hc => hp b (sub hb) c (sub hc), hx, hy, hv, keep, deg, hand⟩

#print axioms Runs.expose_column

/-- With at most three excess auxiliary occurrences the linear system
    unfolds entirely without changing the multiplicity of any primary. -/
theorem Runs.expose_and {D : Domain} {s : Sig} {n : Net} (h : Runs D s n)
    (hn : Normal n.Y n.R n.P) (hp : NoPair n.R) (he : excess n.L n.Y 2 ≤ 3) :
    ∃ m : Net, Runs D s m ∧ m.X = n.X ∧ m.Y = [] ∧ m.R = [] ∧ m.price = n.price ∧
      (∀ i ∈ n.X, m.port i = n.port i) ∧ (∀ i ∈ n.X, m.d i = n.d i) ∧
      SameAnd n m := by
  by_cases hy : n.Y = []
  · have hr := h.lin.square.size
    rw [hy, List.length_nil] at hr
    exact ⟨n, h, rfl, hy, List.eq_nil_of_length_eq_zero hr, rfl, fun _ _ => rfl, fun _ _ => rfl,
      ⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨q, hq, h1⟩ := single_column h.lin.square hn hp he hy
  obtain ⟨m, hm, hn', hp', hx, hy', hc, hv, hd, hg⟩ := h.expose_column hn hp hq h1
  have he' : excess m.L m.Y 2 ≤ 3 := by
    have le : excess m.L m.Y 2 ≤ excess n.L m.Y 2 :=
      excess_mono (fun i hi => Nat.le_of_eq (hd i (List.mem_append_right _ hi)))
    rw [hy'] at le ⊢
    rw [excess_erase _ _ hq] at he
    omega
  obtain ⟨u, hu, hx', hy'', hr, hc', hv', hd', hg'⟩ := hm.expose_and hn' hp' he'
  have mem (i) (hi : i ∈ n.X) : i ∈ m.X := hx.symm ▸ hi
  exact ⟨u, hu, hx'.trans hx, hy'', hr, hc'.trans hc,
    fun i hi => (hv' i (mem i hi)).trans (hv i (List.mem_append_left _ hi)),
    fun i hi => (hd' i (mem i hi)).trans (hd i (List.mem_append_left _ (mem i hi))),
    hg.trans hg'⟩
termination_by n.Y.length
decreasing_by
  rw [hy', List.length_erase_of_mem hq]
  have := List.length_pos_of_mem hq
  omega

#print axioms Runs.expose_and

theorem Runs.expose {D : Domain} {s : Sig} {n : Net} (h : Runs D s n)
    (hn : Normal n.Y n.R n.P) (hp : NoPair n.R) (he : excess n.L n.Y 2 ≤ 3) :
    ∃ m : Net, Runs D s m ∧ m.X = n.X ∧ m.Y = [] ∧ m.R = [] ∧ m.price = n.price ∧
      (∀ i ∈ n.X, m.port i = n.port i) ∧ (∀ i ∈ n.X, m.d i = n.d i) := by
  obtain ⟨m,hm,hx,hy,hr,hc,hv,hd,_⟩ := h.expose_and hn hp he
  exact ⟨m,hm,hx,hy,hr,hc,hv,hd⟩

#print axioms Runs.expose

end KnuthNet
