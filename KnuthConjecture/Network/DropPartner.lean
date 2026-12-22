import KnuthConjecture.Network.FrontPivot

set_option autoImplicit false

/-! # Removing a private partner after a pivot -/

namespace KnuthNet
open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {v : Values} {D : Domain} {q e : Nat}

/-- Before normalizing shortened rows, remove unused columns of
    multiplicity one. No row costs a negative number of gates. -/
theorem prune_width_two {Y : List Nat} {R : Rows} (h : Lin X Y R P) (hv : Holds D v R)
    (hw : ∀ r ∈ R, 2 ≤ r.length) :
    ∃ Z S, Lin X Z S P ∧ Holds D v S ∧ (∀ i ∈ Z, i ∈ Y) ∧
      cost X Z S P + 2 * R.length ≤ X.length + R.flatten.length + P.length := by
  by_cases hs : Solvent Y R P
  · exact ⟨Y, R, h, hv, fun _ hi => hi, Nat.le_of_eq (h.formula hs)⟩
  obtain ⟨i, hi, hl⟩ : ∃ i ∈ Y, (R.flatten ++ P).count i < 2 := by
    apply Classical.byContradiction
    intro hn
    exact hs (fun i hi => Nat.le_of_not_gt (fun e => hn ⟨i, hi, e⟩))
  have := List.count_pos_iff.mpr (h.square.det.mem hi)
  rw [List.count_append] at hl
  obtain ⟨a, S, _, hp, _, _, hr⟩ := places_one (q := i) (R := R) (by omega)
  have ht := (Simplifies.refl h hv).perm hp
  have hn := (ht.lin.drop_private hi hr (List.count_eq_zero.mp (by omega))).1
  obtain ⟨Z, L, hm, hh, hu, hc⟩ := prune_width_two hn
    (ht.holds.subset (fun _ hj => List.mem_cons_of_mem _ hj))
    (fun r hj => hw r (hp.mem_iff.mpr (List.mem_cons_of_mem _ hj)))
  refine ⟨Z, L, hm, hh, fun _ hj => List.mem_of_mem_erase (hu _ hj), ?_⟩
  have := hw a (hp.mem_iff.mpr List.mem_cons_self)
  rw [hp.length_eq, hp.flatten.length_eq, List.flatten_cons, List.length_append, List.length_cons]
  omega
termination_by R.length
decreasing_by rw [hp.length_eq, List.length_cons]; omega

theorem filter_ne_len (P : List Nat) (q : Nat) :
    (P.filter (fun i => i != q)).length + P.count q = P.length := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    by_cases h : i = q <;> simp [h] <;> omega

/-- Deleting the sole port of e also deletes its defining equation.
    The second unit saved here is the price of that equation. -/
theorem Lin.drop_partner (h : Lin X Y R P) (hv : Holds D v R) (hs : Solvent Y R P)
    (he : e ∈ Y) (hr : R.flatten.count e = 1) (hp : P.count e = 1)
    (hw : ∀ r ∈ R, 2 ≤ r.length ∧ (e ∈ r → 3 ≤ r.length)) :
    let Q := P.filter (fun i => i != e)
    ∃ Z S, Lin X Z S Q ∧ Holds D v S ∧ (∀ i ∈ Z, i ∈ Y) ∧ e ∉ Z ∧ cost X Z S Q + 2 ≤ cost X Y R P := by
  intro Q
  obtain ⟨a, S, b, perm, ha, _, hn⟩ := places_one hr
  have ht := (Simplifies.refl h hv).perm perm
  have hu := (ht.lin.fewer_ports (show Q.Sublist P from List.filter_sublist)).1
  have hl := (hu.drop_private he hn (by simp [Q])).1
  obtain ⟨Z, L, hm, hh, hsub, hc⟩ := prune_width_two hl
    (ht.holds.subset (fun _ hj => List.mem_cons_of_mem _ hj))
    (fun r hj => (hw r (perm.mem_iff.mpr (List.mem_cons_of_mem _ hj))).1)
  refine ⟨Z, L, hm, hh, fun _ hj => List.mem_of_mem_erase (hsub _ hj),
    fun h => (ht.lin.square.cols.mem_erase_iff.mp (hsub _ h)).1 rfl, ?_⟩
  have := (hw a (perm.mem_iff.mpr List.mem_cons_self)).2 (ha.mem_iff.mpr List.mem_cons_self)
  have := h.formula hs
  have hlen : Q.length + P.count e = P.length := filter_ne_len P e
  rw [perm.length_eq, perm.flatten.length_eq, List.flatten_cons, List.length_append,
    List.length_cons] at this
  omega

/-- A column that is already private cannot share its row with
    another private column of the invertible system. -/
theorem separate_columns (h : Lin X Y R P) (hq : q ∈ Y) (he : e ∈ Y) (hne : q ≠ e)
    (hq' : R.flatten.count q = 1) (he' : R.flatten.count e = 1)
    {r : Row} (hr : r ∈ R) (hem : e ∈ r) : q ∉ r := by
  intro hqm
  have perm := List.perm_cons_erase hr
  rw [perm.flatten.count_eq, List.flatten_cons, List.count_append] at hq' he'
  have := List.count_pos_iff.mpr hem
  have := List.count_pos_iff.mpr hqm
  have hs := (h.square.perm perm).drop_private he (List.count_eq_zero.mp (by omega))
  have := List.count_pos_iff.mpr (hs.det.mem ((List.mem_erase_of_ne hne).mpr hq))
  omega

#print axioms Lin.drop_partner
end KnuthNet

namespace KnuthNet
open KnuthMatrix

variable {σ : State145} {n : Net} {q e : Nat} {g : Box} {G : Program}
    {X Y P : List Nat} {R : Rows} {k : Nat}

/-- A restriction fixing a port q and leaving e available for deletion. -/
structure Ready (D : Domain) (n : Net) (q e k : Nat) : Prop where
  data : ∃ X Y R, let P := n.P.filter (fun i => i != q)
    Lin X Y R P ∧ Holds D n.v R ∧ Solvent Y R P ∧
    (∀ i ∈ X, i ∈ n.X) ∧ (∀ i ∈ Y, i ∈ n.Y) ∧
    cost X Y R P + k = n.linearCost ∧ e ∈ Y ∧ R.flatten.count e = 1 ∧ P.count e = 1 ∧
    ∀ r ∈ R, 2 ≤ r.length ∧ (e ∈ r → 3 ≤ r.length)

theorem Fit.ready_block (h : Fit σ n) (hb : Basic n) (hp : 10 < phi11 σ)
    (hg : n.G = g :: G) (he : e ∈ n.Y) (he' : n.P.count e = 1)
    (hop : (g.a = q ∧ g.b = e) ∨ (g.b = q ∧ g.a = e))
    (hf : Fixed σ.Dom (n.port q)) (hd : Fixed σ.Dom (n.port g.dst))
    (hr : Ready σ.Dom n q e k) :
    ∃ m, Fit σ m ∧ m.price + k + 2 ≤ n.price := by
  obtain ⟨X, Y, R, hl, hv, hs, hx, hy, hc, hey, h1, h2, hw⟩ := hr.data
  let P := n.P.filter (fun i => i != q)
  let Q := P.filter (fun i => i != e)
  obtain ⟨Z, S, hm, hh, hu, heZ, heq⟩ := hl.drop_partner hv hs hey h1 h2 hw
  let w : Values := fun x i => if i = e then false else n.v x i
  have keep (i) (hi : i ≠ e) : wire w i = n.port i := by
    funext x; simp [w, wire, Net.port, hi]
  have hw' : Holds σ.Dom w S := by
    apply hh.congr
    intro i hi
    have ne : i ≠ e := by
      intro eq
      subst i
      exact (List.mem_append.mp (hm.rows _ hi)).elim
        (fun hx' => h.run.lin.out he (hx _ hx')) heZ
    rw [keep _ ne]
    exact Same.refl _ _
  have heU : e ∈ n.U := List.mem_append_right _ he
  have hnq : q ≠ e := by
    rcases hop with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> intro eq <;> subst q <;> subst e <;>
      rw [Net.P, count_ports heU, hg, refs, List.count_cons, List.count_cons] at he' <;>
      simp [eq] at he' <;> omega
  have tail : e ∉ refs G n.o := by
    rw [Net.P, count_ports heU, hg, refs, List.count_cons, List.count_cons] at he'
    apply List.count_eq_zero.mp
    rcases hop with ⟨_, heq⟩ | ⟨_, heq⟩ <;> simp only [heq, beq_self_eq_true, ite_true] at he' <;> omega
  have sound : Sound σ.Dom w n.G := by
    intro b hb'
    have nd : b.dst ≠ e := fun eq => h.run.chain.sep heU (mem_ids.mpr ⟨b, hb', eq⟩)
    unfold Box.ok
    rw [keep _ nd]
    have op := h.run.sound _ hb'
    rw [hg] at hb'
    rcases List.mem_cons.mp hb' with eq | ht
    · subst b
      have hwq : Fixed σ.Dom (wire w q) := by rwa [keep _ hnq]
      have hwe : Fixed σ.Dom (wire w e) := ⟨false, fun x _ => by simp [wire, w]⟩
      have both : Fixed σ.Dom (wire w g.a) ∧ Fixed σ.Dom (wire w g.b) := by
        rcases hop with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> rw [ha, hb] <;> constructor <;> assumption
      cases g.conj
      · exact hd.same (both.1.xor both.2)
      exact ⟨false, false, hd.same (by
        obtain ⟨u, h1'⟩ := both.1
        obtain ⟨v, h2'⟩ := both.2
        exact ⟨u && v, fun x hx' => by simp [h1' x hx', h2' x hx']⟩)⟩
    obtain ⟨ha, hb⟩ := box_refs ht n.o
    rw [keep _ (fun eq => tail (eq ▸ ha)), keep _ (fun eq => tail (eq ▸ hb))]
    exact op
  have result : Same σ.Dom (target σ) (wire w n.o) := by
    rw [keep _ (fun eq => tail (eq ▸ answer_ref G n.o))]
    exact h.run.result
  have rt : Routes σ.Dom w w n.P Q := (Routes.fix (q := q) (v := w)
    (by change Fixed σ.Dom (wire w q); rwa [keep q hnq]) n.P).trans
      (Routes.fix (q := e) ⟨false, fun x _ => by simp [wire, w]⟩ P)
  obtain ⟨W, J, L, hn', hno, hle⟩ := (Move.refl hm hw').normal
  obtain ⟨f, out, tr⟩ := h.run.chain.trace sound
    (fun hfix => varies_large h.inst hp (result.fixed hfix)) (rt.trans hn'.route) hn'.lin.ports (by
      intro i hi
      apply h.run.chain.sep
      rcases List.mem_append.mp hi with hi | hi
      · exact List.mem_append_left _ (hx _ hi)
      exact List.mem_append_right _ (hy _ (hu _ (hn'.names _ hi))))
  let m : Net := ⟨X, W, J, rewrite f n.G, out, w⟩
  have run : Runs σ.Dom (target σ) m :=
    ⟨hn'.lin.program_ports _ _, hn'.holds, hno.wide, tr.chain, tr.sound, result.trans tr.result⟩
  refine ⟨m, ⟨h.inst, run, ?_⟩, ?_⟩
  · intro i hi
    change Atom σ (wire w i)
    rw [keep _ (h.run.lin.sep (hx _ hi) he)]
    exact h.atoms _ (hx _ hi)
  have fee := h.run.chain.fee hb.live tr.action (by rw [tr.output]; simp)
  rw [tr.input] at fee
  have hlin := h.run.linear hb.normal.paid
  have hmprice : m.price + 2 * J.length = X.length + J.flatten.length + (rewrite f n.G).length :=
    run.price
  have := hn'.lin.formula hno.paid
  change (rewrite f n.G).length + n.P.length + bonus f n.G n.o = n.G.length + L.length at fee
  omega

end KnuthNet

namespace KnuthNet
open KnuthMatrix
variable {σ : State145} {n : Net} {q e : Nat} {I J : Rows} {r : Row}

theorem Runs.ready_input {D : Domain} {s : Sig} (h : Runs D s n) (hb : Basic n)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hqP : q ∈ n.P)
    (he : e ∈ n.Y) (heR : n.R.flatten.count e = 1) (heP : n.P.count e = 1) :
    Ready D n q e 2 := by
  obtain ⟨hl, hc⟩ := h.lin.fix_input hq
  have hn := List.count_pos_iff.mpr hqP
  change (n.R.flatten ++ n.P).count q = 1 at hd
  rw [hd] at hc
  rw [List.count_append] at hd
  have ne := h.lin.sep hq he
  have eq : n.R.map (fun r => r.filter (fun i => i != q)) = n.R := by
    refine Eq.trans (List.map_congr_left ?_) (List.map_id n.R)
    intro r hr
    apply List.filter_eq_self.mpr
    intro i hi
    have hu : i ≠ q := by
      intro e
      have := List.count_pos_iff.mpr (show q ∈ n.R.flatten from
        List.mem_flatten.mpr ⟨r, hr, e ▸ hi⟩)
      omega
    simpa using hu
  rw [eq] at hl hc
  refine ⟨_, _, _, hl, h.holds, ?_, fun _ hi => List.mem_of_mem_erase hi,
    fun _ hi => hi, ?_, he, heR, ?_, ?_⟩
  · intro i hi
    have := hb.normal.paid i hi
    rw [List.count_append] at this ⊢
    rw [List.count_filter (by simp [Ne.symm (h.lin.sep hq hi)])]
    exact this
  · unfold Net.linearCost; omega
  · rw [List.count_filter (by simp [Ne.symm ne]), heP]
  exact fun r hr => ⟨Nat.le_trans (by decide : 2 ≤ 3) (h.wide _ hr), fun _ => h.wide r hr⟩

theorem Runs.ready_residual {D : Domain} {s : Sig} (h : Runs D s n) (hb : Basic n)
    (hq : q ∈ n.Y) (hd : ∀ a ∈ n.R, e ∈ a → q ∈ a → 4 ≤ a.length) (hf : Fixed D (n.port q))
    (he : e ∈ n.Y) (heR : (n.R.erase r).flatten.count e = 1) (heP : n.P.count e = 1)
    (hne : q ≠ e) (hp : n.R.Perm (I ++ J)) (hi : Isolates n.Y I q) (ha : r ∈ I) :
    Ready D n q e (directPrice n.X n.R n.P q r) := by
  have hm := hp.mem_iff.mpr (List.mem_append_left J ha)
  have hs := List.perm_cons_erase hm
  have hfront := (Simplifies.refl h.lin h.holds).perm hs
  have hsq := h.lin.square.pivot_erase hq hp hi ha
  obtain ⟨T, ht, hl, hc⟩ := hfront.lin.direct_private (hb.normal.perm hs) hq hsq
  have solv := (hfront.lin.direct (hb.normal.perm hs) hq hsq).2.1
  have htail : Holds D n.v (n.R.erase r) :=
    hfront.holds.subset (fun _ hr => List.mem_cons_of_mem _ hr)
  refine ⟨T, _, _, hl, htail.fix hf, solv, fun _ hu => ht.subset hu,
    fun _ hu => List.mem_of_mem_erase hu, ?_, (List.mem_erase_of_ne hne.symm).mpr he, ?_, ?_, ?_⟩
  · have eq : cost n.X n.Y n.R n.P = cost n.X n.Y (r :: n.R.erase r) n.P :=
      charge_perm (hs.flatten.append_right n.P)
    rw [Net.linearCost, eq, directPrice.front hs]
    simpa only [Nat.add_assoc] using hc
  · rw [flat_filter_names, List.count_filter (by simp [Ne.symm hne])]
    exact heR
  · rw [List.count_filter (by simp [Ne.symm hne]), heP]
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  have hvr := List.mem_of_mem_erase hv
  have hw := h.wide _ hvr
  have len := filter_ne_len v q
  by_cases hqv : q ∈ v
  · rw [count_once (hb.normal.distinct _ hvr) hqv] at len
    exact ⟨by omega, fun hem => by have := hd _ hvr (List.mem_filter.mp hem).1 hqv; omega⟩
  rw [List.count_eq_zero.mpr hqv] at len
  exact ⟨by omega, fun _ => by omega⟩

theorem Runs.ready_pivot {D : Domain} {s : Sig} (h : Runs D s n) (hb : Basic n)
    (hq : q ∈ n.Y) (hd : ∀ a ∈ n.R, e ∈ a → q ∈ a → 4 ≤ a.length) (hf : Fixed D (n.port q))
    (he : e ∈ n.Y) (heR : n.R.flatten.count e = 1) (heP : n.P.count e = 1)
    (hne : q ≠ e) (hp : n.R.Perm (I ++ J)) (hi : Isolates n.Y I q) (ha : r ∈ I) :
    Ready D n q e (directPrice n.X n.R n.P q r) := by
  have ner : e ∉ r := by
    intro her
    have hh := hi.two he (List.mem_flatten.mpr ⟨r, ha, her⟩) hne
    rw [hp.flatten.count_eq, List.flatten_append, List.count_append] at heR
    omega
  refine h.ready_residual hb hq hd hf he ?_ heP hne hp hi ha
  have hs := List.perm_cons_erase (hp.mem_iff.mpr (List.mem_append_left J ha))
  rw [hs.flatten.count_eq, List.flatten_cons, List.count_append, List.count_eq_zero.mpr ner,
    Nat.zero_add] at heR
  exact heR

theorem Fit.ready_input (h : Fit σ n) (hb : Basic n)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hqP : q ∈ n.P)
    (he : e ∈ n.Y) (heR : n.R.flatten.count e = 1) (heP : n.P.count e = 1) :
    Ready σ.Dom n q e 2 := h.run.ready_input hb hq hd hqP he heR heP

theorem Fit.ready_pivot (h : Fit σ n) (hb : Basic n)
    (hq : q ∈ n.Y) (hd : n.R.flatten.count q = 1) (hf : Fixed σ.Dom (n.port q))
    (he : e ∈ n.Y) (heR : n.R.flatten.count e = 1) (heP : n.P.count e = 1)
    (hne : q ≠ e) (hp : n.R.Perm (I ++ J)) (hi : Isolates n.Y I q) (ha : r ∈ I) :
    Ready σ.Dom n q e (directPrice n.X n.R n.P q r) := by
  exact h.run.ready_pivot hb hq (fun _ ha he' heq =>
    (separate_columns h.run.lin hq he hne hd heR ha he' heq).elim)
    hf he heR heP hne hp hi ha

#print axioms Fit.ready_block
#print axioms Fit.ready_pivot
#print axioms Fit.ready_input

end KnuthNet
