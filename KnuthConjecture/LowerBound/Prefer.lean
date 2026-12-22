import KnuthConjecture.LowerBound.One

set_option autoImplicit false
namespace X11

abbrev Point := Nat → Bool
def Bid (σ : State145) (A E : List S) (n : Nat) (d : Int) (P : Point → Prop) : Prop :=
  ∃ τ k, Bill σ τ A E n k ∧ k ≤ d ∧ (k = d → ∀ v, τ.Dom v → P v)
def Choose (N : Nat) : Prop :=
  ∀ {σ : State145} {x : S} {E : List S} {n : Nat}, Inst11 σ → n ≤ N →
    Net σ (x :: E) n → ∀ a, Bid σ [x] E n 3 (fun v => x v = a)

variable {σ τ : State145} {A B C D E F K L T : List Pin} {x y t : Pin}
  {n N : Nat} {d : Int} {z : S} {r : Point} {P : Point → Prop} {b : Bool}

theorem atomChoice (hi : Inst11 σ) (hx : Atom σ z) (a : Bool) :
    ∃ τ, Sub σ τ ∧ Fixed τ z ∧ phi11 σ - phi11 τ ≤ 4 ∧
      (phi11 σ - phi11 τ = 4 → ∀ v, τ.Dom v → z v = a) := by
  rcases hx with hf | ⟨i, hiS, c, ha⟩
  · exact ⟨σ, ⟨hi, fun _ h => h, fun _ h => rfl, fun _ h => h, .inl rfl⟩, hf, by omega, by omega⟩
  obtain ⟨p,hp,ho⟩ := hi.nonzero i hiS
  have hl : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear i
  let e := xor a c
  have av := cost_input11 hi hiS hp ho e
  by_cases cheap : cost11 σ (input11 i) p e ≤ 4
  · have eq (v) (hv : (cut11 σ (input11 i) p e).Dom v) : z v = a := by
      obtain ⟨hd,h⟩ := (cut_dom11 hi hl hp ho e v).mp hv
      rw [ha v hd,h]; simp [e]
    exact ⟨_, netCutSub hi hl hp ho e, ⟨a,eq⟩, cheap, fun _ => eq⟩
  have lt : cost11 σ (input11 i) p (!e) < 4 := by split at av <;> omega
  refine ⟨_, netCutSub hi hl hp ho (!e), ⟨xor (!e) c, ?_⟩, Int.le_of_lt lt,
    fun eq => (Int.ne_of_lt lt eq).elim⟩
  intro v hv
  obtain ⟨hd,h⟩ := (cut_dom11 hi hl hp ho (!e) v).mp hv
  rw [ha v hd,h]

def Agree (A : List Pin) (r v : Point) := ∀ u ∈ A, u.val v = u.val r

theorem atomLast {U : List S} {j : Int} (he : E.Perm (C ++ F))
    (hx : Atom σ x.val) (hs : ∀ v ∈ vals C, Same σ v x.val)
    (hp : Bill σ τ U (vals F) n d) (a : Bool) (bound : d + 3 ≤ j + C.length)
    (goal : d + 3 = j + C.length → ∀ v, τ.Dom v → x.val v = a → P v) :
    Bid σ (x.val :: U) (vals E) (n+1) j P := by
  obtain ⟨ht,hu,m,hm,hf,hc⟩ := hp
  obtain ⟨ρ,hr,fix,le,eq⟩ := atomChoice ht.inst (ht.atoms _ hx) a
  have sub := compRP ht hr
  obtain ⟨rest,massEq⟩ := restoreRP he (fun v hv => fixedRP sub fix (hs v hv)) (hf.sub hr)
  have mono := (massRP hr (vals F)).1
  have len := he.length_eq
  rw [List.length_append] at len
  refine ⟨ρ, d + (phi11 τ - phi11 ρ) - 1 - C.length,
    ⟨sub, ?_, m, by omega, rest, ?_⟩, by omega, ?_⟩
  · intro u hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact fix
    · exact fixedSubSO hr (hu _ hv)
  · simp only [vals, List.length_map] at hc massEq mono ⊢
    omega
  · intro tight v hv
    exact goal (by omega) v (hr.dom v hv) (eq (by omega) v hv)

theorem agreeAtom (hr : σ.Dom r) (ha : A.Perm (B ++ D)) (he : E.Perm (C ++ F))
    (hx : Atom σ x.val) (hs : ∀ v ∈ vals (B ++ C), Same σ v x.val)
    (hp : Bid σ (vals D) (vals F) n (debt D) (Agree D r))
    (hd : debt D + 3 ≤ d + C.length) :
    Bid σ (vals (x :: A)) (vals E) (n+1) d (Agree (x :: A) r) := by
  obtain ⟨τ,k,h,le,eq⟩ := hp
  simp only [vals, List.map_append] at hs
  obtain ⟨ρ,l,hb,hl,el⟩ := atomLast (P := Agree (x :: A) r) he hx
    (fun u hu => hs u (List.mem_append_right _ hu)) h (x.val r) (j := d) (by omega)
    (by
      intro tight v hv ex u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ex
      rcases List.mem_append.mp (ha.mem_iff.mp hu) with hu | hu
      · obtain ⟨c,hc⟩ := hs u.val (List.mem_append_left _ (List.mem_map_of_mem hu))
        rw [hc v (h.1.dom v hv),hc r hr,ex]
      · exact eq (by omega) v hv u hu)
  refine ⟨ρ,l,⟨hb.1, ?_,hb.2.2⟩,hl,el⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hb.2.1 _ (.head _)
  have mem := (ha.map Pin.val).mem_iff.mp hu
  rw [List.map_append] at mem
  rcases List.mem_append.mp mem with e | e
  · exact fixedRP hb.1 (hb.2.1 _ (.head _)) (hs _ (List.mem_append_left _ e))
  · exact hb.2.1 _ (.tail _ e)

theorem rootsAgree (hi : Inst11 σ) (hr : σ.Dom r) (h : Roots σ (A ++ E) n) :
    Bid σ (vals A) (vals E) n (debt A) (Agree A r) := by
  induction n using Nat.strongRecOn generalizing A E with
  | ind n ih =>
    cases A with
    | nil =>
      obtain ⟨τ,hb⟩ := h.pay (A := []) hi
      exact ⟨τ,_,hb,Int.le_refl _,by simp [Agree]⟩
    | cons x A =>
      obtain ⟨k,B,C,D,F,rfl,ha,he,h0,hx,hs,hsing⟩ := pickRP (x := x) (A := A) (E := E) h
      exact agreeAtom hr ha he hx hs (ih k (by omega) h0) (by have := debtRP ha hsing; omega)

theorem Choose.apply {N : Nat} (oh : Choose N) {σ : State145} {x : S} {E : List S} {n : Nat}
    (hi : Inst11 σ) (hle : n ≤ N) (h : Supply σ (x :: E) n) (a : Bool) :
    ∃ τ j, j ≤ (3 : Int) ∧ (j = 3 → ∀ v, τ.Dom v → x v = a) ∧ Sub σ τ ∧ Fixed τ x ∧ ∃ m ≤ n, Supply τ E m ∧
      phi11 σ - phi11 τ + m + mass τ E ≤ (n : Int) + mass σ E + j + wt σ x - 1 := by
  by_cases hx : Fixed σ x
  · refine ⟨σ, 1, by omega, by omega, ⟨hi, fun _ hv => hv, fun _ _ => rfl, fun _ ha => ha, .inl rfl⟩,
      hx, n, Nat.le_refl _, ?_, by omega⟩
    exact h.copy fun u hu => .inr ⟨u, .tail _ hu, phaseId _ _⟩
  have ha : Supply σ (x :: activeSO σ E) n := by
    apply h.copy
    intro u hu
    refine .inr ⟨u, ?_, phaseId _ _⟩
    exact List.mem_cons.mpr ((List.mem_cons.mp hu).imp_right fun he => (memActiveSO.mp he).1)
  obtain ⟨k, hk, hn⟩ := ha.trim (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hx
    · exact (memActiveSO.mp hu).2)
  obtain ⟨τ, j, ⟨hs, hf, m, hm, ht, hc⟩, le, eq⟩ := oh hi (Nat.le_trans hk hle) hn a
  obtain ⟨hl, he⟩ := massActiveSO hs E
  rw [hl, he] at hc
  have := show wt σ x = 1 from ite_eq_right hx
  refine ⟨τ, j, le, eq, hs, hf x (.head _), m, Nat.le_trans hm hk, ht.copy ?_, by omega⟩
  intro u hu
  by_cases hfix : Fixed σ u
  · exact .inl (fixedSubSO hs hfix)
  · exact .inr ⟨u, memActiveSO.mpr ⟨hu, hfix⟩, phaseId _ _⟩

/-- Process the other demands first. Charge a repeated source once and
ask for its reference value on the restricted network. -/
theorem gateAgree (hr : σ.Dom r) (oh : Choose N) (hn : n+1 ≤ N)
    (h : Bid σ (vals A) (x.val :: y.val :: vals E) n (debt A) (Agree A r))
    (hs : Sum σ x.val y.val z) (hg : Group σ (K ++ L) z true) (hk : K ≠ []) :
    Bid σ (vals (K ++ A)) (vals (L ++ E)) (n+1)
      (debt (K ++ A) - (if 2 ≤ K.length then 1 else 0)) (Agree (K ++ A) r) := by
  have price : debt A + 3 ≤ (L.length : Int) + (debt (K ++ A) -
      (if 2 ≤ K.length then 1 else 0)) := by
    simp only [debt, List.length_append, List.filter_append]
    have hpos := List.length_pos_iff.mpr hk
    split
    · omega
    by_cases hl : L = []
    · subst L
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil K hk
      have ht' := (hg t (List.mem_append_left _ ht)).2.1.mpr (by simp; omega)
      have := List.length_pos_of_mem (List.mem_filter.mpr ⟨ht, ht'⟩ :
        t ∈ K.filter Pin.single)
      omega
    · have := List.length_pos_iff.mpr hl
      omega
  obtain ⟨τ,k,h0,le,eq⟩ := h
  obtain ⟨ht,fa,m,hm,sp,cost⟩ := h0.gateOut hs
  obtain ⟨ρ,j,lj,ej,sub,fz,l,hl,rest,cc⟩ := oh.apply ht.inst (Nat.le_trans hm hn) sp (z r)
  have st := compRP ht sub
  have fixed (u) (hu : u ∈ K ++ L) := fixedRP st fz (hg u hu).1
  obtain ⟨out,me⟩ := restoreRP (E := L ++ E) (.refl _) (by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact fixed u (List.mem_append_right _ hu)) rest
  refine ⟨ρ,k+j-L.length,⟨st,?_,l,by omega,out,?_⟩,by omega,?_⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    rcases List.mem_append.mp hu with hu | hu
    · exact fixed u (List.mem_append_left _ hu)
    · exact fixedSubSO sub (fa _ (List.mem_map_of_mem hu))
  · rw [me]
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,vals,List.length_map,
      List.length_append] at cost cc ⊢
    omega
  · intro tight v hv u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨a,ha⟩ := (hg u (List.mem_append_left _ hu)).1
      rw [ha v (st.dom v hv),ha r hr,ej (by omega) v hv]
    · exact eq (by omega) v (sub.dom v hv) _ hu

theorem Bid.perm {U V W X : List S} {e : Int} {Q : Point → Prop} (h : Bid σ U V n d P)
    (ha : W.Perm U) (he : X.Perm V) (hle : d ≤ e)
    (imp : ∀ v, σ.Dom v → P v → Q v) : Bid σ W X n e Q := by
  obtain ⟨τ,k,hb,le,eq⟩ := h
  exact ⟨τ,k,hb.change ha he (Int.le_refl _),by omega,
    fun tight v hv => imp v (hb.1.dom v hv) (eq (by omega) v hv)⟩

theorem Bid.pass {U : List S} (h : Bid σ U (x.val :: y.val :: vals E) n d P)
    (hs : Sum σ x.val y.val z) (hg : Group σ L z true) (hl : L ≠ []) :
    Bid σ U (vals (L ++ E)) (n+1) d P := by
  obtain ⟨τ,k,hb,le,eq⟩ := h
  exact ⟨τ,k,hb.pass hs hg hl,le,eq⟩

theorem multiAgree (hi : Inst11 σ) (hr : σ.Dom r) (oh : Choose N)
    (h : Peel σ b T n) (hn : n ≤ N) (p : (A ++ E).Perm T) :
    Bid σ (vals A) (vals E) n (debt A) (Agree A r) := by
  induction h generalizing A E with
  | base h => exact rootsAgree hi hr (h.reorder p)
  | @gate U V _ m a c w _ hs hg _ _ _ hp hl ih =>
    obtain ⟨K,B,F,R,pa,pe,pv,pu⟩ := splitFront (p.trans hp)
    have e := ih (by omega) ((moveTwo a c B R).symm.trans (pu.symm.cons c |>.cons a))
    have g := hg.reorder pv
    by_cases hk : K = []
    · subst K
      simp only [List.nil_append] at pa pv g
      have hf : F ≠ [] := fun he => hl (pv.trans (by rw [he])).eq_nil
      exact (e.pass hs g hf).perm (pa.map _) (pe.map _) (by rw [debtPerm pa]; omega)
        (fun _ _ h u hu => h _ (pa.mem_iff.mp hu))
    · exact (gateAgree hr oh hn e hs g hk).perm (pa.map _) (pe.map _)
        (by rw [debtPerm pa]; split <;> omega) (fun _ _ h u hu => h _ (pa.mem_iff.mp hu))

def parity (A : List Pin) (v : Point) := A.foldr (fun u acc => xor (u.val v) acc) false
theorem parCons (v : Point) : parity (x :: A) v = xor (x.val v) (parity A v) := rfl
theorem parPerm (p : A.Perm B) (v : Point) : parity A v = parity B v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [parCons,parCons,ih]
  | swap => simp only [parCons,Bool.xor_left_comm]
  | trans _ _ i j => exact i.trans j

theorem agreePar {v : Point} (h : Agree A r v) : parity A v = parity A r := by
  induction A with
  | nil => rfl
  | cons u A ih => rw [parCons,parCons,h u (.head _),ih (fun t ht => h t (.tail _ ht))]

abbrev Par (A : List Pin) (r v : Point) := parity A v = parity A r

theorem parSum (hr : σ.Dom r) (hs : Sum σ x.val y.val t.val) {v : Point} (hv : σ.Dom v)
    (e : Par (x :: y :: A) r v) : Par (t :: A) r v := by
  obtain ⟨a,ha⟩ := hs
  unfold Par at *
  simp only [parCons] at e ⊢
  rw [ha v hv,ha r hr]
  simpa only [Bool.xor_assoc, Bool.xor_comm a] using congrArg (fun u => xor u a) e

/-- The extra leaf is fixed last. If it repeats, its copies already save
one unit, so all demands can instead follow the reference assignment. -/
theorem flatRoots (hi : Inst11 σ) (hr : σ.Dom r)
    (h : Roots σ (x :: y :: (A ++ E)) n) (hs : Sum σ x.val y.val t.val)
    (ne : A ≠ []) :
    Bid σ (vals (t :: A)) (vals E) n (debt (x :: y :: A) - 1) (Par (t :: A) r) := by
  cases A with
  | nil => contradiction
  | cons w A =>
    have swap (a c : Pin) : (w :: a :: c :: A).Perm (a :: c :: w :: A) :=
      (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    have p := swap x y
    obtain ⟨k,B,C,D,F,rfl,ha,he,h0,hx,hb,sing⟩ :=
      pickRP (x := w) (A := x :: y :: A) (E := E) (h.reorder (p.append_right E))
    have step := debtRP ha sing
    rw [debtPerm p] at step
    by_cases empty : B = []
    · subst B
      simp only [List.nil_append] at ha hb
      rw [← debtPerm ha] at step
      obtain ⟨τ,bill⟩ := Roots.pair (A := A) (E := F) hi (h0.reorder (ha.append_right F)) hs
      have fixed : ∃ c, ∀ v, τ.Dom v → parity (t :: A) v = c := by
        have aux (U : List Pin) (hu : ∀ u ∈ vals U, Fixed τ u) :
            ∃ c, ∀ v, τ.Dom v → parity U v = c := by
          induction U with
          | nil => exact ⟨false,fun _ _ => rfl⟩
          | cons u U ih =>
            obtain ⟨a,ha⟩ := hu _ (.head _)
            obtain ⟨b,hb⟩ := ih (fun _ hm => hu _ (.tail _ hm))
            exact ⟨xor a b,fun v hv => by rw [parCons,ha v hv,hb v hv]⟩
        exact aux _ bill.2.1
      obtain ⟨c,hc⟩ := fixed
      have sw : (t :: w :: A).Perm (w :: t :: A) := .swap _ _ _
      apply Bid.perm (P := Par (t :: w :: A) r) _ (sw.map Pin.val) .rfl (Int.le_refl _)
        (fun _ _ h => h)
      apply atomLast he hx hb bill (xor (parity (t :: w :: A) r) c) (by omega)
      intro _ v hv eq
      unfold Par
      rw [parPerm sw v,parCons,eq,hc v hv]
      simp
    · have hp := agreeAtom (d := debt (w :: x :: y :: A) - 1) hr ha he hx hb
        (rootsAgree hi hr h0) (by
          rw [debtPerm p]
          have := List.length_pos_iff.mpr empty
          omega)
      obtain ⟨τ,j,bill,le,eq⟩ := hp
      rw [debtPerm p] at le eq
      have hb' := bill.change (p.symm.map Pin.val) .rfl (Int.le_refl _)
      refine ⟨τ,j,hb'.sum hs,le,fun tight v hv => parSum hr hs (bill.1.dom v hv) ?_⟩
      exact agreePar (fun u hu => eq tight v hv u (p.mem_iff.mpr hu))

theorem flatChoice (hr : σ.Dom r) (ne : A ≠ []) (hi : Inst11 σ) (h : Peel σ b T n) (hs : Sum σ x.val y.val t.val)
    (hf : ∀ t ∈ x :: y :: A, t.gate = false) (p : (x :: y :: (A ++ E)).Perm T) :
    Bid σ (vals (t :: A)) (vals E) n (debt (x :: y :: A) - 1) (Par (t :: A) r) := by
  have ref := hr
  induction h generalizing E with
  | base hr => exact flatRoots hi ref (hr.reorder p) hs ne
  | @gate U V _ m a c w _ hw hg _ _ _ hp hl ih =>
    obtain ⟨K, B, F, R, pa, pe, pv, pu⟩ :=
      splitFront (A := x :: y :: A) (E := E) (p.trans hp)
    have hk : K = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have e := hf _ (pa.mem_iff.mpr (List.mem_append_left _ ht))
      have := (hg t (pv.mem_iff.mpr (List.mem_append_left _ ht))).2.2
      rw [e] at this
      contradiction
    subst K
    simp only [List.nil_append] at pa pv
    have q := ((moveTwo a c (x :: y :: A) R).symm.trans
      (((pa.append_right R).trans pu.symm).cons c |>.cons a))
    have e := ih (E := a :: c :: R) q
    exact (e.pass hw hg hl).perm .rfl
      ((pe.trans (pv.symm.append_right R)).map Pin.val) (Int.le_refl _) (fun _ _ h => h)

def Plan (r : Point) (σ : State145) (b : Bool) (A E : List Pin) (n : Nat) : Prop :=
  Bid σ (vals A) (vals E) n (debt A - 1) (Par A r) ∨
    (b = false ∧ Hole σ (vals A) (vals E) n)

theorem Plan.perm {B F : List Pin} (h : Plan r σ b A E n) (pa : B.Perm A) (pe : F.Perm E) :
    Plan r σ b B F n := by
  rcases h with hp | ⟨hb, hh⟩
  · exact .inl (hp.perm (pa.map _) (pe.map _) (by rw [debtPerm pa]; omega) (by
      intro v _ e; unfold Par; rw [parPerm pa, parPerm pa]; exact e))
  · exact .inr ⟨hb, hh.perm (pa.map _) (pe.map _)⟩

theorem Plan.pass (h : Plan r σ b A (x :: y :: E) n) (hs : Sum σ x.val y.val z)
    (hg : Group σ L z true) (hl : L ≠ []) : Plan r σ b A (L ++ E) (n+1) := by
  rcases h with hp | ⟨hb, hh⟩
  · exact .inl (Bid.pass hp hs hg hl)
  · right
    rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
    exact ⟨hb, hh.pass hs (groupPhase hg (List.Subset.refl _))⟩

theorem growChoice (hr : σ.Dom r) (ne : A ≠ []) (hi : Inst11 σ) (h : Peel σ b (x :: y :: (A ++ E)) n)
    (hs : Sum σ x.val y.val t.val) (hg : Group σ (t :: L) t.val true)
    (hb : b = true → x.single = false ∧ y.single = false)
    (ih : (∃ u ∈ x :: y :: A, u.gate = true) → Plan r σ b (x :: y :: A) E n) :
    Plan r σ b (t :: A) (L ++ E) (n+1) := by
  have expand (h : Bid σ (vals (t :: A)) (vals E) n (debt (x :: y :: A) - 1)
      (Par (t :: A) r)) (hx : x.single = false) (hy : y.single = false) :
      Plan r σ b (t :: A) (L ++ E) (n+1) := by
    obtain ⟨τ,k,hb,le,eq⟩ := h
    let j := debt (x :: y :: A) - k
    have bill : Bill σ τ (t.val :: vals A) (vals E) n (debt (x :: y :: A) - j) :=
      hb.change .rfl .rfl (by unfold j; omega)
    exact .inl ⟨τ,_,bill.expand hx hy hg,by unfold j; omega,
      fun e => eq (by unfold j at e; omega)⟩
  have ph := groupPhase hg (L := L) (fun _ hu => List.mem_cons_of_mem _ hu)
  by_cases both : x.single = false ∧ y.single = false
  · by_cases he : ∃ u ∈ x :: y :: A, u.gate = true
    · rcases ih he with hp | ⟨eb, ho⟩
      · obtain ⟨τ,k,bill,le,eq⟩ := hp
        exact expand ⟨τ,k,bill.sum hs,le,fun e v hv =>
          parSum hr hs (bill.1.dom v hv) (eq e v hv)⟩ both.1 both.2
      · right
        rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
        exact ⟨eb, ho.up hs ph⟩
    · have hf : ∀ u ∈ x :: y :: A, u.gate = false :=
        fun u hu => Bool.eq_false_iff.mpr fun eq => he ⟨u, hu, eq⟩
      exact expand (flatChoice hr ne hi h hs hf .rfl) both.1 both.2
  · right
    refine ⟨Bool.eq_false_iff.mpr (fun e => both (hb e)), ?_⟩
    rw [show vals (L ++ E) = vals L ++ vals E from List.map_append]
    have aux (a c : Pin) (hp : Peel σ b (a :: c :: (A ++ E)) n) (ha : a.single = true) :
        Hole σ (t.val :: vals A) (vals L ++ vals E) (n+1) := by
      obtain ⟨hn, hd⟩ := Peel.drop (A := [a]) (E := c :: (A ++ E)) hp (by simpa using ha)
      apply startHole hn _ ph
      apply hd.incl
      simp only [vals, List.map_cons, List.map_append, List.mem_cons, List.mem_append]
      grind
    by_cases ha : x.single = true
    · exact aux x y h ha
    · exact aux y x (h.reorder (.swap _ _ _)) (by grind)

set_option maxHeartbeats 600000 in

/-- Replacing one demand by two preserves its parity up to a fixed phase.
A private predecessor gives the same reversal as in the unpriced tree. -/
theorem treeChoice (hr : σ.Dom r) (two : 2 ≤ A.length) (hi : Inst11 σ) (oh : Choose N) (h : Peel σ b T n) (hn : n ≤ N)
    (p : (A ++ E).Perm T) (ha : ∀ u ∈ A, u.paths = 1) (he : ∀ u ∈ E, u.paths = 0)
    (hw : ∃ u ∈ A, u.gate = true) : Plan r σ b A E n := by
  induction h generalizing A E with
  | base hr =>
    obtain ⟨u, hu, eq⟩ := hw
    have := hr.input u (p.mem_iff.mp (List.mem_append_left _ hu))
    rw [eq] at this
    contradiction
  | @gate U V _ m a c w h0 hs hg hx hy hb hp hl ih =>
    obtain ⟨K, B, F, R, pa, pe, pv, pu⟩ := splitFront (p.trans hp)
    have g := hg.reorder pv
    have hB : ∀ u ∈ B, u.paths = 1 :=
      fun u hu => ha _ (pa.mem_iff.mpr (List.mem_append_right K hu))
    have hR : ∀ u ∈ R, u.paths = 0 :=
      fun u hu => he _ (pe.mem_iff.mpr (List.mem_append_right F hu))
    have hF : ∀ u ∈ F, u.paths = 0 :=
      fun u hu => he _ (pe.mem_iff.mpr (List.mem_append_left R hu))
    have eq : total V = total (K ++ F) := (pv.map Pin.paths).sum_nat
    have q := pu.symm.cons c |>.cons a
    have q' := (moveTwo a c B R).symm.trans q
    have len := pa.length_eq
    rw [List.length_append] at len
    apply Plan.perm _ pa pe
    match K with
    | [] =>
      simp only [List.nil_append] at pa pv g eq ⊢
      have h0' := (eq.trans (totalZero hF))
      have hz : ∀ u ∈ a :: c :: R, u.paths = 0 := by
        intro u e
        rcases List.mem_cons.mp e with rfl | e
        · exact hx.trans h0'
        rcases List.mem_cons.mp e with rfl | e
        · exact hy.trans h0'
        exact hR _ e
      obtain ⟨u, hu, eu⟩ := hw
      have r := ih (by simp at len; omega) (by omega) q' hB hz ⟨u, pa.mem_iff.mp hu, eu⟩
      exact r.pass hs g (fun e => hl (pv.trans (by rw [e])).eq_nil)
    | [u] =>
      have hu := ha u (pa.mem_iff.mpr (by simp))
      change total V = u.paths + total F at eq
      rw [hu, totalZero hF] at eq
      have hz : ∀ v ∈ a :: c :: B, v.paths = 1 := by
        intro v e
        rcases List.mem_cons.mp e with rfl | e
        · exact hx.trans eq
        rcases List.mem_cons.mp e with rfl | e
        · exact hy.trans eq
        exact hB _ e
      obtain ⟨hs', hg'⟩ := asOutput hs (t := u) (L := F) g
      exact growChoice (A := B) hr (by intro e; simp [e] at len; omega) hi (h0.reorder q) hs' hg' (fun e => hb e eq)
        (fun w => ih (by simp) (by omega) q hz hR w)
    | u :: v :: W =>
      have res := gateAgree (K := u :: v :: W) (L := F) hr oh hn
        (multiAgree hi hr oh h0 (by omega) q') hs g (by simp)
      exact .inl (res.perm .rfl .rfl (by simp) (fun _ _ h => agreePar h))

theorem bottom (hi : Inst11 σ) (h : Roots σ (x :: y :: E) n) (hs : Sum σ x.val y.val z)
    (nf : ¬ Fixed σ z) (ne : ¬ (x.single = true ∧ y.single = true)) :
    Pay σ [z] (vals E) n 3 := by
  obtain ⟨k,B,C,D,F,rfl,ha,he,h0,hx,hb,sx⟩ := pickRP (A := [y]) (E := E) h
  have empty : B = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have e : u = y := List.mem_singleton.mp (ha.mem_iff.mpr (List.mem_append_left _ hu))
    subst u
    obtain ⟨a,hy⟩ := hb y.val (List.mem_map.mpr ⟨y,List.mem_append_left _ hu,rfl⟩)
    obtain ⟨b,hz⟩ := hs
    exact nf ⟨xor a b,fun v hv => by simp [hz v hv,hy v hv]⟩
  subst B
  have h1 : Roots σ (y :: F) k := h0.reorder (ha.append_right F)
  obtain ⟨l,B,G,D,H,rfl,ha',he',h2,hy,hg,sy⟩ := pickRP (A := []) (E := F) h1
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp ha'.symm.eq_nil
  have p : E.Perm ((C ++ G) ++ H) := by
    rw [List.append_assoc]; exact he.trans (he'.append_left C)
  have pay := Roots.pay (A := []) (E := H) hi h2
  exact payPairRP (A := []) p hx hy hs hb hg pay (by decide)
    (by
      rw [List.length_append]
      have : debt [] = 0 := rfl
      by_cases h : C.length + G.length = 0
      · exact (ne ⟨sx.mpr (by rw [List.length_nil]; omega),sy.mpr (by rw [List.length_nil]; omega)⟩).elim
      omega)

theorem bottomPeel (hi : Inst11 σ) (h : Peel σ b T n) (hs : Sum σ x.val y.val z)
    (nf : ¬ Fixed σ z) (ne : ¬ (x.single = true ∧ y.single = true))
    (hf : ∀ t ∈ [x,y], t.gate = false) (p : (x :: y :: E).Perm T) :
    Pay σ [z] (vals E) n 3 := by
  induction h generalizing E with
  | base hr => exact bottom hi (hr.reorder p) hs nf ne
  | @gate U V _ m a c w _ hw hg _ _ _ hp hl ih =>
    obtain ⟨K, B, F, R, pa, pe, pv, pu⟩ := splitFront (A := [x,y]) (E := E) (p.trans hp)
    have hk : K = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      have e := hf _ (pa.mem_iff.mpr (List.mem_append_left _ ht))
      have := (hg t (pv.mem_iff.mpr (List.mem_append_left _ ht))).2.2
      rw [e] at this
      contradiction
    subst K
    simp only [List.nil_append] at pa pv
    have q := ((moveTwo a c [x,y] R).symm.trans
      (((pa.append_right R).trans pu.symm).cons c |>.cons a))
    have e := ih (E := a :: c :: R) q
    exact payChange (Pay.pass e hw hg hl) .rfl
      ((pe.trans (pv.symm.append_right R)).map Pin.val) (Int.le_refl _)

theorem parityChoice (hi : Inst11 σ) (hx : ∃ l, BoolLinearForm l ∧ Same σ z l)
    (hr : σ.Dom r) :
    ∃ τ, Sub σ τ ∧ Fixed τ z ∧ phi11 σ - phi11 τ ≤ 6 ∧
      (phi11 σ - phi11 τ = 6 → ∀ v, τ.Dom v → z v = z r) := by
  obtain ⟨l,hl,a,ha⟩ := hx
  by_cases pivot : ∃ p ∈ σ.Fp, l (σ.dir p) = true
  · obtain ⟨p,hp,ho⟩ := pivot
    have av := cost_avg11 hi l hp (l r)
    by_cases cheap : cost11 σ l p (l r) ≤ 6
    · have eq (v) (hv : (cut11 σ l p (l r)).Dom v) : z v = z r := by
        obtain ⟨hd,h⟩ := (cut_dom11 hi hl hp ho _ v).mp hv
        rw [ha v hd,h,ha r hr]
      exact ⟨_,netCutSub hi hl hp ho _,⟨_,eq⟩,cheap,fun _ => eq⟩
    have lt : cost11 σ l p (!(l r)) < 6 := by omega
    refine ⟨_,netCutSub hi hl hp ho (!(l r)),⟨xor (!(l r)) a,?_⟩,Int.le_of_lt lt,
      fun eq => (Int.ne_of_lt lt eq).elim⟩
    intro v hv
    obtain ⟨hd,h⟩ := (cut_dom11 hi hl hp ho _ v).mp hv
    rw [ha v hd,h]
  have hz : ∀ d ∈ chartDirs σ.Fp σ.dir, l d = false := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
    exact Bool.eq_false_iff.mpr fun ho => pivot ⟨p,hp,ho⟩
  refine ⟨σ,⟨hi,fun _ h => h,fun _ h => rfl,fun _ h => h,.inl rfl⟩,
    ⟨xor (l σ.x0) a,?_⟩,by omega,by omega⟩
  intro v hv
  rw [ha v hv]
  obtain ⟨mask,rfl⟩ := hv
  change xor (l (xorDir σ.x0 (spanShift (chartDirs σ.Fp σ.dir) mask))) a = _
  rw [hl.map_xor,lin_span_zero11 hl _ hz mask,Bool.xor_false]

theorem directChoice (ref : σ.Dom r) (hi : Inst11 σ) (h : Peel σ b (x :: y :: E) n) (hs : Sum σ x.val y.val z)
    (hd : (x.single = true ∧ y.single = true) ∨ Hole σ [x.val,y.val] (vals E) n) :
    Bid σ [z] (vals E) (n+1) 3 (fun v => z v = z r) := by
  obtain ⟨l, hl, a, ha⟩ := h.aff (.head _)
  obtain ⟨r, hr, c, hc⟩ := h.aff (.tail _ (.head _))
  have az : ∃ f, BoolLinearForm f ∧ Same σ z f := by
    obtain ⟨d, he⟩ := hs
    refine ⟨fun v => xor (l v) (r v), ⟨?_, ?_⟩, xor (xor a c) d, ?_⟩
    · rw [hl.zero, hr.zero, Bool.xor_self]
    · intro u v
      simp only [hl.map_xor, hr.map_xor, Bool.xor_assoc, Bool.xor_left_comm]
    · intro v hv
      simp only [he v hv, ha v hv, hc v hv, Bool.xor_assoc, Bool.xor_left_comm]
  obtain ⟨τ, ht, hz, he, eq⟩ := parityChoice hi az ref
  obtain ⟨hn, hu⟩ : 2 ≤ n ∧ Supply τ (vals E) (n-2) := by
    rcases hd with ⟨h1, h2⟩ | ho
    · obtain ⟨hn, hd⟩ := Peel.drop (A := [x,y]) (E := E) h (by simp [h1, h2])
      exact ⟨hn, hd.sub ht⟩
    · exact ⟨ho.1, ho.close ht hs hz⟩
  have := (massRP ht (vals E)).2
  exact ⟨τ,phi11 σ - phi11 τ - 3,⟨ht,by simpa using hz,n-2,by omega,hu,by omega⟩,
    by omega,fun e => eq (by omega)⟩

/-- At price three the root agrees with the prescribed point. If the
phase is missed, two outgoing wires suffice without a blocking bonus. -/
theorem rootChoice (hi : Inst11 σ) (hr : σ.Dom r) (nf : ¬ Fixed σ z)
    (oh : Choose n) (h : Peel σ false (x :: y :: E) n) (hs : Sum σ x.val y.val z)
    (he : ∀ u ∈ E, u.paths = 0) (hx : x.paths = 1) (hy : y.paths = 1) :
    Bid σ [z] (vals E) (n+1) 3 (fun v => z v = z r) := by
  by_cases hd : x.single = true ∧ y.single = true
  · exact directChoice hr hi h hs (.inl hd)
  by_cases hw : ∃ u ∈ [x,y], u.gate = true
  · rcases treeChoice (A := [x,y]) (E := E) hr (by simp) hi oh h (Nat.le_refl _) .rfl
        (by simp [hx,hy]) he hw with ⟨τ,k,bill,le,eq⟩ | ⟨_,hole⟩
    · have bound : debt [x,y] ≤ 5 := by
        simp only [debt,List.filter_cons,List.filter_nil]
        split <;> split <;> simp_all
      obtain ⟨ht,hf,m,hm,hu,hc⟩ := Bill.sum (A := []) bill hs
      refine ⟨τ,k-1,⟨ht,hf,m,by omega,hu,by omega⟩,by omega,?_⟩
      intro tight v hv
      have ep := eq (by omega) v hv
      simp only [Par,parCons,show ∀ w, parity [] w = false from fun _ => rfl,
        Bool.xor_false] at ep
      obtain ⟨a,ha⟩ := hs
      simp only [ha v (ht.dom v hv),ha r hr,ep]
    · exact directChoice hr hi h hs (.inr hole)
  have hf : ∀ t ∈ [x,y], t.gate = false :=
    fun u hu => Bool.eq_false_iff.mpr fun eq => hw ⟨u,hu,eq⟩
  obtain ⟨τ,ht,fix,m,hm,rest,cost⟩ := bottomPeel (E := E) hi h hs nf hd hf .rfl
  exact ⟨τ,2,⟨ht,fix,m,by omega,rest,by omega⟩,by omega,by omega⟩

theorem singleChoice (hi : Inst11 σ) (h : Peel σ false (t :: E) n)
    (ht : t.paths = 1) (he : ∀ u ∈ E, u.paths = 0)
    (oh : ∀ k, k < n → Choose k) (a : Bool) :
    Bid σ [t.val] (vals E) n 3 (fun v => t.val v = a) := by
  by_cases nf : Fixed σ t.val
  · have sub : Sub σ σ := ⟨hi,fun _ e => e,fun _ _ => rfl,fun _ e => e,.inl rfl⟩
    have := (massRP sub (vals E)).2
    exact ⟨σ,0,⟨sub,by simpa using nf,n,Nat.le_refl _,
      ⟨n,Nat.le_refl _,_,h.net,fun _ hu => .inr (.tail _ hu)⟩,by omega⟩,by omega,by omega⟩
  obtain ⟨r,hr,er⟩ : ∃ r, σ.Dom r ∧ t.val r = a := by
    apply Classical.byContradiction
    intro no
    apply nf
    refine ⟨!a,fun v hv => ?_⟩
    have ne : t.val v ≠ a := fun e => no ⟨v,hv,e⟩
    cases a <;> cases e : t.val v <;> simp_all
  rw [← er]
  cases h with
  | base roots =>
    have h0 := rootsAgree (A := [t]) (E := E) hi hr roots
    exact h0.perm .rfl .rfl (by simp [debt,List.filter_cons]; split <;> simp)
      (fun _ _ h => h t (.head _))
  | @gate U V _ m x y w h0 hs hg hx hy _ hp hl =>
    have om : Choose m := oh m (by omega)
    rcases List.mem_append.mp (hp.mem_iff.mp (.head _)) with e | e
    · obtain ⟨l,s,rfl⟩ := List.append_of_mem e
      have q : (l ++ t :: s).Perm (t :: (l ++ s)) := List.perm_middle
      have pe := List.Perm.cons_inv (hp.trans (q.append_right U))
      have hz : ∀ u ∈ (l ++ s) ++ U, u.paths = 0 := fun u hu => he u (pe.mem_iff.mpr hu)
      have eq := (q.map Pin.paths).sum_nat
      change total _ = t.paths + total (l ++ s) at eq
      rw [ht, totalZero (E := l ++ s) (fun u hu => hz _ (List.mem_append_left _ hu))] at eq
      obtain ⟨hs',hg'⟩ := asOutput hs (hg.reorder q)
      obtain ⟨τ,k,bill,le,eq'⟩ := rootChoice hi hr nf om h0 hs'
        (fun u hu => hz _ (List.mem_append_right _ hu)) (hx.trans eq) (hy.trans eq)
      have hL := Bill.extra (L := l ++ s) bill (fun u hu => (hg' u (.tail _ hu)).1)
      exact ⟨τ,k,hL.change .rfl (pe.map _) (Int.le_refl _),le,eq'⟩
    · obtain ⟨l,s,rfl⟩ := List.append_of_mem e
      have q : (l ++ t :: s).Perm (t :: (l ++ s)) := List.perm_middle
      have pe := List.Perm.cons_inv (hp.trans ((q.append_left V).trans List.perm_middle))
      have p : (t :: x :: y :: (l ++ s)).Perm (x :: y :: (l ++ t :: s)) :=
        (moveTwo x y [t] (l ++ s)).symm.trans (q.symm.cons y |>.cons x)
      have h2 := om hi (Nat.le_refl m) (h0.reorder p).net (t.val r)
      exact (Bid.pass (E := l ++ s) h2 hs hg hl).perm .rfl (pe.map _) (by omega)
        (fun _ _ h => h)

theorem allChoose (N : Nat) : Choose N := by
  induction N using Nat.strongRecOn with
  | _ N ih =>
    intro σ x E n hi hn h a
    obtain ⟨u,R,m,hm,rfl,rfl,hu,hr,hf⟩ := h.annotate
    obtain ⟨τ,k,⟨ht,fix,j,hj,sp,cost⟩,le,eq⟩ :=
      singleChoice hi hf hu hr (fun k hk => ih k (by omega)) a
    exact ⟨τ,k,⟨ht,fix,j,by omega,sp,by omega⟩,le,eq⟩

end X11
