import KnuthConjecture.Network.FreePrimary

set_option autoImplicit false

/-! # A private fictitious input in a linear equation

Pivot on an auxiliary of the unique equation reading the input.
Deleting the equation makes that auxiliary a new fictitious input.
It either occurs at least twice or has a single ordinary port.
-/

namespace KnuthNet

open KnuthMatrix

variable {n : Net} {D : Domain} {s : Sig} {q : Nat}

/-- Eliminate a row at its private primary and put a pivot among the inputs. -/
theorem Runs.promote (h : Runs D s n) (hb : ∀ r ∈ n.R, r.Nodup) (hq : q ∈ n.X) (hd : n.d q = 1)
    {r : Row} {S : Rows} (hp : n.R.Perm (r :: S)) (hr : q ∈ r) :
    ∃ b ∈ n.Y, b ∈ r ∧
      let m := {n with X := b :: n.X.erase q, Y := n.Y.erase b, R := S}
      Runs D s m ∧ n.d b = m.d b + 1 ∧ n.U.Perm (q :: m.U) := by
  rw [n.degree (List.mem_append_left _ hq),hp.flatten.count_eq,List.flatten_cons,
    List.count_append,count_once (hb _ (hp.mem_iff.mpr List.mem_cons_self)) hr] at hd
  have hnr : q ∉ refs n.G n.o := List.count_eq_zero.mp (by omega)
  have hqs : q ∉ S.flatten := List.count_eq_zero.mp (by omega)
  have hmem := hp.mem_iff.mpr List.mem_cons_self
  have sub (b) (he : b ∈ S) := hp.mem_iff.mpr (List.mem_cons_of_mem _ he)
  obtain ⟨b,hb',hbr,sq⟩ := (h.lin.square.perm hp).pick
  let X := n.X.erase q
  let m := {n with X := b :: X,Y := n.Y.erase b,R := S}
  have perm : n.U.Perm (q :: m.U) := by
    refine ((List.perm_cons_erase hq).append (List.perm_cons_erase hb')).trans ?_
    exact List.perm_middle.cons _
  obtain ⟨hne,hn⟩ := List.nodup_cons.mp (perm.nodup_iff.mp h.lin.names)
  have hu (i) (hi : i ∈ n.U) (he : i ≠ q) : i ∈ m.U :=
    (List.mem_cons.mp (perm.mem_iff.mp hi)).resolve_left he
  have hu' (i) (hi : i ∈ m.U) : i ∈ n.U := perm.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have run : Runs D s m := by
    refine ⟨⟨hn,?_,fun _ e => (mem_ports.mp e).2,sq⟩,h.holds.subset sub,
      fun u he => h.wide _ (sub u he),h.chain.change ?_ (fun _ e => h.chain.sep (hu' _ e)),
      h.sound,h.result⟩
    · intro i hi
      apply hu i _ (fun e => hqs (e ▸ hi))
      exact h.lin.rows _ (hp.flatten.mem_iff.mpr (List.mem_append_right r hi))
    exact fun i hi e => hu i e (fun he => hnr (he ▸ hi))
  have bX : b ∈ m.X := List.mem_cons_self
  have degree : n.d b = m.d b + 1 := by
    rw [n.degree (List.mem_append_right _ hb'),m.degree (List.mem_append_left _ bX),
      hp.flatten.count_eq,List.flatten_cons,List.count_append,count_once (hb _ hmem) hbr]
    change 1 + S.flatten.count b + (refs n.G n.o).count b =
      S.flatten.count b + (refs n.G n.o).count b + 1
    omega
  exact ⟨b,hb',hbr,run,degree,perm⟩

theorem FreeAt.pivot {i b : Nat} {m : Net} {r : Row}
    (hf : FreeAt D s n.v (n.X.erase i) i) (h : Runs D s n)
    (hr : r ∈ n.R) (ir : i ∈ r) (hn : r.Nodup) (run : Runs D s m)
    (perm : n.U.Perm (i :: m.U)) (hm : m.X = b :: n.X.erase i) (hv : m.v = n.v) :
    FreeAt D s n.v (n.X.erase i) b := by
  intro x hx
  obtain ⟨y,hy,he,ht,hne⟩ := hf x hx
  refine ⟨y,hy,he,ht,?_⟩
  intro eq
  have same : ∀ j ∈ m.U, n.v x j = n.v y j := by
    rw [← hv]
    apply run.lin.unique
    · intro j hj
      rw [hm] at hj
      rw [hv]
      rcases List.mem_cons.mp hj with rfl | hj
      · exact eq
      exact ht _ hj
    exact fun _ e => (run.holds _ e).eq hx hy
  have hrest : parityOver (r.erase i) (n.v x) = parityOver (r.erase i) (n.v y) := by
    apply par_congr
    intro j hj
    obtain ⟨hn,hj'⟩ := (hn).mem_erase_iff.mp hj
    exact same _ ((List.mem_cons.mp (perm.mem_iff.mp (h.lin.rows _
      (List.mem_flatten.mpr ⟨_,hr,hj'⟩)))).resolve_left hn)
  have hh : parityOver r (n.v x) = parityOver r (n.v y) := (h.holds r hr).eq hx hy
  rw [par_perm (List.perm_cons_erase ir),par_perm (List.perm_cons_erase ir)] at hh
  change xor (n.v x i) (parityOver (r.erase i) (n.v x)) =
    xor (n.v y i) (parityOver (r.erase i) (n.v y)) at hh
  rw [hrest] at hh
  exact hne (Bool.xor_left_inj.mp hh)

theorem Runs.free_column (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hr : q ∈ n.R.flatten)
    (hf : FreeAt D s n.v (n.X.erase q) q) : Drops D s n q 3 := by
  have hpos := List.count_pos_iff.mpr hr
  have hdeg := hd
  rw [n.degree (List.mem_append_left _ hq)] at hdeg
  obtain ⟨r,S,a,hp,ha,hqa,_⟩ := places_one (q := q) (R := n.R) (by omega)
  have hmem := hp.mem_iff.mpr List.mem_cons_self
  have sub (b) (he : b ∈ S) := hp.mem_iff.mpr (List.mem_cons_of_mem _ he)
  obtain ⟨b,hb',hbr,run,degree,perm⟩ := h.promote hb.normal.distinct hq hd hp (ha.mem_iff.mpr List.mem_cons_self)
  let X := n.X.erase q
  let m := {n with X := b :: X,Y := n.Y.erase b,R := S}
  change Runs D s m at run
  change n.d b = m.d b + 1 at degree
  have free : FreeAt D s m.v (m.X.erase b) b := by
    have := hf.pivot h hmem (ha.mem_iff.mpr List.mem_cons_self) (hb.normal.distinct _ hmem) run perm
      (b := b) rfl rfl
    simpa [m,X] using this
  have bX : b ∈ m.X := List.mem_cons_self
  have drop : Drops D s m b 2 := by
    by_cases hm : b ∈ m.R.flatten
    · have hmany := List.count_pos_iff.mpr hm
      have hh : 3 ≤ n.d b := hb.normal.branch b hb' (by
        rw [hp.flatten.count_eq,List.flatten_cons,List.count_append,
          count_once (hb.normal.distinct _ hmem) hbr]
        change 0 < S.flatten.count b at hmany
        omega)
      have wide (u) (hu : u ∈ m.R) : 2 ≤ (omitNames [b] u).length :=
        (single_width hb b u (sub _ hu)).1
      obtain ⟨t,run,hx,hv,hg⟩ := run.drop_repeated hb.live ho bX wide free
      exact ⟨t,run,hx,hv,by omega⟩
    have : 2 ≤ n.d b := hb.normal.paid b hb'
    exact run.drop_external hb.live ho bX (by omega) hm free (.inl (by omega))
  obtain ⟨t,run',hx,hv,hg⟩ := drop
  refine ⟨t,run',by simpa [m,X] using hx,hv,?_⟩
  have hn := h.gates
  have hn' : m.gates + 2 * S.length = S.flatten.length + n.G.length := run.gates
  rw [hp.length_eq,hp.flatten.length_eq,List.length_cons,List.flatten_cons,List.length_append] at hn
  have := h.wide _ hmem
  omega

theorem Runs.free_linear (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hl : ∀ g ∈ n.G, g.reads q → g.conj = false)
    (hf : FreeAt D s n.v (n.X.erase q) q) : Drops D s n q 3 := by
  by_cases hr : q ∈ n.R.flatten
  · exact h.free_column hb ho hq hd hr hf
  exact h.drop_external hb.live ho hq (by omega) hr hf (.inr ⟨by omega,hd,hl⟩)

theorem Runs.free_input (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hf : FreeAt D s n.v (n.X.erase q) q) : Drops D s n q 2 := by
  have hu : 0 < n.d q := List.count_pos_iff.mpr (hb.used _ hq)
  by_cases hd : n.d q = 1
  · by_cases hr : q ∈ n.R.flatten
    · obtain ⟨m,hm,hx,hv,he⟩ := h.free_column hb ho hq hd hr hf
      exact ⟨m,hm,hx,hv,by omega⟩
    exact h.drop_external hb.live ho hq hu hr hf (.inl (by omega))
  obtain ⟨m,hm,hx,hv,he⟩ := h.drop_repeated hb.live ho hq (fun _ hr => (single_width hb _ _ hr).1) hf
  exact ⟨m,hm,hx,hv,by omega⟩

#print axioms Runs.free_input
#print axioms Runs.free_linear

end KnuthNet
