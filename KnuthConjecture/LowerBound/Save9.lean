import KnuthConjecture.LowerBound.Nine

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ τ : State145}

structure Slice (σ τ : State145) : Prop where
  inst : Inst11 τ
  dim : τ.Fp.length < σ.Fp.length
  target : ∀ v, τ.Dom v → circuitOutput τ.c v = circuitOutput σ.c v
  high : 10 < phi11 τ

theorem Slice.self (s : Slice σ τ) : Sub τ τ :=
  ⟨s.inst,fun _ => id,fun _ _ => rfl,fun _ => id,.inl rfl⟩

abbrev valW (σ : State145) (w : Wire) : S := fun v => wv11 σ.c v w
def FreeAt (σ τ : State145) (H : Wire → Prop) (j : Nat) :=
  Fixed τ (gv11 σ.c j) ∨ ∃ w, wireRefOk j w ∧ ¬ H w ∧
    (∀ i, w = .inp i → referencesInput σ.c i = true) ∧ Same τ (gv11 σ.c j) (valW σ w)

theorem atomsNet (J : List Nat) (hj : ∀ i ∈ J, Atom τ (input11 i)) :
    Net τ (J.map input11) J.length := by
  induction J with
  | nil => exact .nil
  | cons i J ih =>
    exact .atom (L := [input11 i]) (ih (fun k hk => hj k (by simp [hk])))
      (hj i (by simp))
      (by simp [Same]) (List.Perm.refl _)

theorem save (h : Min11 σ) (ht : Slice σ τ)
    (H : Wire → Prop) (D J : List Nat)
    (hn : D.Nodup) (hb : ∀ j ∈ D, j < σ.c.length)
    (hj : ∀ i ∈ J, Atom τ (input11 i))
    (hi : ∀ i, referencesInput σ.c i = true → ¬ H (.inp i) →
      Fixed τ (input11 i) ∨ ∃ k ∈ J, Same τ (input11 i) (input11 k))
    (hc : phi11 σ - phi11 τ + J.length ≤ (D.length : Int) + reads145 σ)
    (hy : ∀ k, H (.gate k) → k + 1 < σ.c.length)
    (skip : ∀ j ∈ D, ¬ H (.gate j) → FreeAt σ τ H j)
    (safe : ∀ j (hj : j < σ.c.length), j ∉ D → ∀ w, Reads σ.c[j] w → ¬ H w) : False := by
  obtain ⟨I, c, hiS, pc, hcost⟩ := net_pool (atomsNet J hj)
  let A (d : Circuit) (n : Nat) := ∀ w, wireRefOk n w → ¬ H w →
    (∀ i, w = Wire.inp i → referencesInput σ.c i = true) → Available τ I d (valW σ w)
  have build (n : Nat) (hl : n ≤ σ.c.length) (L : List Nat) (sub : L ⊆ D)
      (nd : L.Nodup) (bd : ∀ j ∈ L, j < n) (full : ∀ j ∈ D, j < n → j ∈ L) :
      ∃ d : Circuit, Pool τ I d [] ∧ A d n ∧ d.length + I.length + L.length ≤ J.length + n := by
    induction n generalizing L with
    | zero =>
      have e : L = [] := by cases L with
                              | nil => rfl
                              | cons j l => exact (Nat.not_lt_zero _ (bd j (by simp))).elim
      refine ⟨c, ⟨pc.wf, pc.cover, by simp⟩, ?_, by simpa [e] using hcost⟩
      intro w hw ne hr
      cases w with
      | gate j => exact (Nat.not_lt_zero j hw).elim
      | const b => exact fixed_avail ⟨b, fun _ _ => rfl⟩
      | inp i =>
        rcases hi i (hr i rfl) ne with fix | ⟨k,mem,eq⟩
        · exact fixed_avail fix
        · exact (pc.has (input11 k) (List.mem_map.mpr ⟨k,mem,rfl⟩)).phase eq
    | succ n ih =>
      have hnl : n < σ.c.length := hl
      obtain ⟨d, pd, ad, cost⟩ := ih (by omega) (L.erase n)
        (fun _ hm => sub (List.mem_of_mem_erase hm)) (nd.erase _) (by
          intro j hm
          have := bd j (List.mem_of_mem_erase hm)
          have ne : j ≠ n := fun e => nd.not_mem_erase (a := n) (e ▸ hm)
          omega) (fun j hj lt => (List.mem_erase_of_ne (by omega : j ≠ n)).mpr
            (full j hj (by omega)))
      have extend (r : Circuit) (ar : A r n)
          (av : ¬ H (.gate n) → Available τ I r (gv11 σ.c n)) : A r (n+1) := by
        intro w hw ne hr
        cases w with
        | gate j =>
          by_cases e : j = n
          · subst j
            exact av ne
          change j < n+1 at hw
          exact ar (.gate j) (show j < n by omega) ne hr
        | inp i => exact ar _ trivial ne hr
        | const b => exact ar _ trivial ne hr
      by_cases mem : n ∈ D
      · have len := List.length_erase_of_mem (full n mem (by omega))
        refine ⟨d, pd, extend d ad ?_, by omega⟩
        intro ne
        rcases skip n mem ne with hf | ⟨w, hw, nw, hr, hs⟩
        · exact fixed_avail hf
        · exact (ad w hw nw hr).phase hs
      have ns := safe n hnl mem
      have arg (w) (hw : wireRefOk n w) (hr : Reads σ.c[n] w) : Available τ I d (valW σ w) :=
        ad w hw (ns w hr) (fun i e =>
          referencesInput_of_wire _ _ (List.getElem_mem hnl) i (e ▸ hr : Reads σ.c[n] (.inp i)))
      have wf := WFFrom_get 0 σ.c h.inst.pre.wf n hnl
      have pair : Pool τ I d [valW σ σ.c[n].lhs, valW σ σ.c[n].rhs] := by
        refine ⟨pd.wf, pd.cover, ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact arg _ (by simpa using wf.1) (.inl rfl)
        · exact arg _ (by simpa using wf.2) (.inr rfl)
      obtain ⟨g, pg, ag⟩ := pair.appendGate (z := gv11 σ.c n) σ.c[n].fn
        ⟨false, fun v _ => by rw [Bool.xor_false]; exact gv_eval11 h.inst.pre.wf hnl v⟩
      rw [List.erase_of_not_mem (fun e => mem (sub e))] at cost
      exact ⟨_, pg, extend _ (fun w hw ne hr => (ad w hw ne hr).snoc g) (fun _ => ag),
        by simp; omega⟩
  obtain ⟨d, pd, ad, cost⟩ := build _ (Nat.le_refl _) D (fun _ e => e) hn hb (fun _ e _ => e)
  have pos := h.size5.2.1
  let j := σ.c.length - 1
  have eq : circuitOutput σ.c = gv11 σ.c j := funext fun v =>
    getLastD_eq_getD145 _ j (by rw [runCircuitAux_length]; unfold j; omega) false
  have out : Pool τ I d [circuitOutput σ.c] := by
    refine ⟨pd.wf, pd.cover, fun u hu => ?_⟩
    rw [List.mem_singleton.mp hu, eq]
    exact ad (.gate j) (show j < σ.c.length by unfold j; omega)
      (fun e => by have := hy j e; unfold j at this; omega) (by simp)
  have out' : Pool τ I d [circuitOutput τ.c] := by
    refine ⟨pd.wf,pd.cover,fun u hu => ?_⟩
    rw [List.mem_singleton.mp hu]
    exact (out.has _ List.mem_cons_self).phase ⟨false,by simpa using ht.target⟩
  obtain ⟨r, hr, wr⟩ := output_pool ht.self ht.high hiS out'
  have loss := h.loss hr ht.dim
  change (vWeight37 σ : Int) - vWeight37 { τ with c := r } < phi11 σ - phi11 τ at loss
  have e : vWeight37 σ = σ.c.length + reads145 σ := rfl
  omega

theorem before (h : Min11 σ) {j : Nat} (hj : j < σ.c.length) {w : Wire}
    (hr : Reads σ.c[j] w) : wireRefOk j w ∧
    ∀ i, w = .inp i → referencesInput σ.c i = true := by
  refine ⟨?_, fun i e => referencesInput_of_wire _ _ (List.getElem_mem hj) i
    (e ▸ hr : Reads σ.c[j] (.inp i))⟩
  have wf := WFFrom_get 0 σ.c h.inst.pre.wf j hj
  rcases hr with e | e
  · rw [← e]; simpa using wf.1
  · rw [← e]; simpa using wf.2

theorem bypass (h : Min11 σ) {x : Wire} {j : Nat} {H : Wire → Prop} (hj : j < σ.c.length)
    (hr : Reads σ.c[j] x) (ny : ∀ w, Reads σ.c[j] w → ¬ H w)
    (hf : Fixed τ (valW σ x)) : FreeAt σ τ H j := by
  obtain ⟨b, hb⟩ := hf
  unfold valW at hb
  have arg {w} (hw : Reads σ.c[j] w) (hs : Same τ (gv11 σ.c j) (valW σ w)) :
      FreeAt σ τ H j :=
    .inr ⟨w, (before h hj hw).1, ny w hw, (before h hj hw).2, hs⟩
  rcases hr with e | e
  · rcases evalGate_const_fst_dichotomy σ.c[j].fn b with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact arg (.inr rfl) ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, hb v hv, ht]⟩
    · exact .inl ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, hb v hv, ht]⟩
  · rcases evalGate_const_snd_dichotomy σ.c[j].fn b with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact arg (.inl rfl) ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, hb v hv, ht]⟩
    · exact .inl ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, hb v hv, ht]⟩

theorem other (h : Min11 σ) {m : Nat} (hm : m < σ.c.length) {w : Wire}
    (hp : 2 ≤ ports145 σ.c w) : ∃ k, ∃ hk : k < σ.c.length, k ≠ m ∧ Reads σ.c[k] w := by
  have eq := ports_removeAt_eq145 w σ.c m hm
  have ne := (h.operands hm).2
  have pos : 1 ≤ ports145 (removeAt m σ.c) w := by
    split at eq <;> split at eq <;> first | omega | exact (ne (by simp_all)).elim
  obtain ⟨d, hd, hr⟩ := reader_of_ports11 _ _ pos
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have len := removeAt_length m σ.c hm
  by_cases lt : j < m
  · refine ⟨j, by omega, by omega, ?_⟩
    have e : (removeAt m σ.c)[j] = σ.c[j] := removeAt_get_lt _ _ _ lt (by omega) hj
    rwa [e] at hr
  · refine ⟨j+1, by omega, by omega, ?_⟩
    have e : (removeAt m σ.c)[j] = σ.c[j+1] :=
      removeAt_get_gt σ.c (j+1) m (by omega) (by omega) hj
    rwa [e] at hr

theorem mark (h : Min11 σ) (s : Slice σ τ) {m : Nat} (hm : m < σ.c.length)
    (fix : Fixed τ (gv11 σ.c m)) :
    ∃ r, ∃ hr : r < σ.c.length, m < r ∧
      (∀ i, Fixed τ (input11 i) → ¬ Reads σ.c[r] (.inp i)) ∧
      ∀ H, (∀ w, Reads σ.c[r] w → ¬ H w) → FreeAt σ τ H r := by
  let P (j : Nat) := j < σ.c.length ∧ Fixed τ (gv11 σ.c j)
  obtain ⟨j,⟨hj,fj⟩,max⟩ := exists_highest11 P _ (fun _ z => z.1) m ⟨hm,fix⟩
  have mj := Nat.le_of_not_gt (fun lt => max m lt ⟨hm,fix⟩)
  have last : j+1 < σ.c.length := by
    apply Nat.lt_of_not_ge
    intro le
    apply output_not_fixed s.self s.high
    obtain ⟨b,hb⟩ := fj
    refine ⟨b,fun v hv => (s.target v hv).trans (Eq.trans ?_ (hb v hv))⟩
    exact getLastD_eq_getD145 _ j (by rw [runCircuitAux_length]; omega) false
  obtain ⟨g,hg,read⟩ := reader_of_ports11 _ _ (h.live j last)
  obtain ⟨r,hr,rfl⟩ := List.getElem_of_mem hg
  have jr : j < r := (before h hr read).1
  refine ⟨r,hr,by omega,?_,fun H safe => bypass h hr read safe fj⟩
  rintro i ⟨t,ht⟩ ri
  apply max r jr
  obtain ⟨b,hb⟩ := fj
  change ∀ v, τ.Dom v → v i = t at ht
  refine ⟨hr,?_⟩
  rcases read with l|l <;> rcases ri with u|u
  · simp [l] at u
  · exact ⟨evalGate σ.c[r].fn b t,fun v hv => by
      rw [gv_eval11 h.inst.pre.wf hr,l,u,wv_gate11,hb v hv]; simp [wv11,getWire,ht v hv]⟩
  · exact ⟨evalGate σ.c[r].fn t b,fun v hv => by
      rw [gv_eval11 h.inst.pre.wf hr,l,u,wv_gate11,hb v hv]; simp [wv11,getWire,ht v hv]⟩
  · simp [l] at u

abbrev used (σ : State145) := σ.S.filter (referencesInput σ.c)

theorem used_iff (h : Min11 σ) (i : Nat) : i ∈ used σ ↔ referencesInput σ.c i = true :=
  ⟨fun e => (List.mem_filter.mp e).2,fun e => List.mem_filter.mpr ⟨h.inst.pre.covers i e,e⟩⟩

end C9
