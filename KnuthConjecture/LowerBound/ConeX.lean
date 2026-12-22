import KnuthConjecture.LowerBound.Flow

set_option autoImplicit false
namespace X11
open ValidateWeightedGENormalization (referencesInput)

abbrev Edge := Wire × Nat
def sig (c : Circuit) (w : Wire) : S := fun v => wv11 c v w
def tag (c : Circuit) (e : Edge) : Pin :=
  ⟨sig c e.1, decide (ports145 c e.1 = 1), match e.1 with | .gate _ => true | _ => false, e.2⟩

def fan (c : Circuit) (w : Wire) :=
  ports145 c w + if w = .gate (c.length - 1) then 1 else 0
def charge (c : Circuit) (J : List Nat) (w : Wire) :=
  (J.map fun j => (preds11 c j).count w).sum
def sources (J I : List Nat) := J.map Wire.gate ++ I.map Wire.inp
def Book (c : Circuit) (J I : List Nat) (F : List Edge) : Prop :=
  ∀ w, (F.map Prod.fst).count w + charge c J w =
    if w ∈ sources J I then fan c w else 0

def Before (c : Circuit) (j r : Nat) : Prop :=
  j ≠ r ∧ Wire.gate j ∉ preds11 c r

variable {σ : State145} {c : Circuit} {J I : List Nat} {F L E : List Edge} {g j r : Nat}

theorem sameSelf (σ : State145) (z : S) : Same σ z z :=
  ⟨false, fun _ _ => (Bool.xor_false _).symm⟩

theorem predLower (hw : WF c) (h : Wire.gate j ∈ preds11 c r) : j < r := by
  by_cases hr : r < c.length
  · obtain ⟨hl, hu⟩ := wf_operands145 c hw r hr
    simp only [preds11, List.getElem?_eq_getElem hr, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with h | h
    · rw [← h] at hl
      exact hl
    · rw [← h] at hu
      exact hu
  · simp [preds11, List.getElem?_eq_none (by omega : c.length ≤ r)] at h

private theorem chargeNil (h : ∀ r ∈ J, Wire.gate j ∉ preds11 c r) :
    charge c J (.gate j) = 0 := by
  unfold charge
  induction J with
  | nil => rfl
  | cons r J ih =>
    simp [List.count_eq_zero.mpr (h r (by simp)), ih (fun t ht => h t (by simp [ht]))]

theorem splitEdge (F : List Edge) (w : Wire) :
    ∃ L E : List Edge, F.Perm (L ++ E) ∧ (∀ u ∈ L, u.1 = w) ∧
      (∀ u ∈ E, u.1 ≠ w) := by
  let p := fun u : Edge => decide (u.1 = w)
  refine ⟨_, _, (List.filter_append_perm p F).symm, ?_, ?_⟩
  · intro u hu
    simpa [p] using (List.mem_filter.mp hu).2
  · intro u hu
    simpa [p] using (List.mem_filter.mp hu).2

theorem splitCount {w : Wire} (p : F.Perm (L ++ E)) (hl : ∀ u ∈ L, u.1 = w)
    (he : ∀ u ∈ E, u.1 ≠ w) (z : Wire) :
    (F.map Prod.fst).count z = if z = w then L.length else (E.map Prod.fst).count z := by
  rw [(p.map Prod.fst).count_eq, List.map_append, List.count_append]
  by_cases hz : z = w
  · subst z
    have h₁ : (L.map Prod.fst).count w = (L.map Prod.fst).length :=
      List.count_eq_length.mpr (by
        intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact (hl u hu).symm)
    have h₂ : w ∉ E.map Prod.fst := by
      intro h
      obtain ⟨u, hu, e⟩ := List.mem_map.mp h
      exact he u hu e
    simp [h₁, List.count_eq_zero.mpr h₂]
  · have h₁ : z ∉ L.map Prod.fst := by
      intro h
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact hz (hl u hu)
    simp [hz, List.count_eq_zero.mpr h₁]

theorem Book.pop (hw : WF c) (hj : j < c.length)
    (ord : ∀ r ∈ J, Before c j r) (a : Book c (j :: J) I F)
    (p : F.Perm (L ++ E)) (hl : ∀ u ∈ L, u.1 = .gate j) (he : ∀ u ∈ E, u.1 ≠ .gate j) :
    L.length = fan c (.gate j) ∧
    ∀ n, Book c J I ((c[j].lhs, n) :: (c[j].rhs, n) :: E) := by
  have cnt (z) := splitCount p hl he z
  have empty := chargeNil (fun r hr => (ord r hr).2)
  have no : Wire.gate j ∉ preds11 c j := fun hm => Nat.lt_irrefl j (predLower hw hm)
  have miss : Wire.gate j ∉ sources J I := by
    simp [sources]
    exact fun h => (ord j h).1 rfl
  have balance (w) :
      (if w = Wire.gate j then L.length else (E.map Prod.fst).count w) +
        ((preds11 c j).count w + charge c J w) =
        if w ∈ Wire.gate j :: sources J I then fan c w else 0 := by
    simpa only [cnt, charge, List.map_cons, List.sum_cons, sources, List.cons_append,
      List.mem_cons] using a w
  constructor
  · simpa [List.count_eq_zero.mpr no, empty] using balance (.gate j)
  intro n w
  have t := balance w
  by_cases e : w = Wire.gate j
  · subst w
    have hn : Wire.gate j ∉ E.map Prod.fst := by
      intro hm
      obtain ⟨u, hu, eq⟩ := List.mem_map.mp hm
      exact he u hu eq
    simp only [preds11, List.getElem?_eq_getElem hj, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at no
    simp [empty, miss, List.count_eq_zero.mpr hn, Ne.symm no.1, Ne.symm no.2]
  · simp only [List.mem_cons, e, false_or, preds11, List.getElem?_eq_getElem hj,
      List.count_cons, List.count_nil, ↓reduceIte] at t
    simp only [List.map_cons, List.count_cons]
    omega

theorem Book.member (a : Book c J I F) {u : Edge} (hu : u ∈ F) :
    u.1 ∈ sources J I := by
  have ht := a u.1
  have hpos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hu)
  by_cases e : u.1 ∈ sources J I
  · exact e
  rw [ite_eq_right e] at ht
  omega

theorem groupTag {w : Wire} (hl : ∀ u ∈ L, u.1 = w) (len : L.length = ports145 σ.c w) :
    Group σ (L.map (tag σ.c)) (sig σ.c w) (match w with | .gate _ => true | _ => false) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  cases w <;> simp [tag, hl u hu, len, sameSelf]

private theorem rootsX (b : Bool) (hi : ∀ i ∈ I, i ∈ σ.S)
    (nd : I.Nodup) (a : Book σ.c [] I F) : Flow σ b (F.map (tag σ.c)) I.length := by
  induction I generalizing F with
  | nil =>
    cases F with
    | nil => exact .nil
    | cons t F => simpa [sources] using a.member (List.mem_cons_self (a := t) (l := F))
  | cons i I ih =>
    obtain ⟨L, E, p, hl, he⟩ := splitEdge F (.inp i)
    have cnt (w) := splitCount p hl he w
    have len : L.length = ports145 σ.c (.inp i) := by
      simpa [cnt, charge, sources, fan] using a (.inp i)
    refine .atom (ih (F := E) (fun j hj => hi j (by simp [hj])) (List.nodup_cons.mp nd).2 ?_)
      (.inr ⟨i, hi i (by simp), sameSelf σ (input11 i)⟩) (groupTag hl len) ?_
    · intro w
      by_cases e : w = .inp i
      · subst w
        have hn : Wire.inp i ∉ E.map Prod.fst := by
          intro hm
          obtain ⟨u, hu, eq⟩ := List.mem_map.mp hm
          exact he u hu eq
        simp [charge, sources, (List.nodup_cons.mp nd).1, List.count_eq_zero.mpr hn]
      · simpa [cnt, e, sources] using a w
    · simpa only [List.map_append] using p.map (tag σ.c)

def ways (c : Circuit) (r n : Nat) : Wire → Nat
  | .gate k => paths11 c r n k
  | _ => 0

private theorem waysStep (hj : j < c.length) (ne : j ≠ r) (n : Nat) :
    paths11 c r (n+1) j =
      ways c r n c[j].lhs + ways c r n c[j].rhs := by
  rw [paths11, ite_eq_right ne, List.getElem?_eq_getElem hj]
  rfl

private theorem waysStable (hw : WF c) (r : Nat) {n m : Nat} {w : Wire}
    (hn : wireRefOk n w) (hm : wireRefOk m w) : ways c r n w = ways c r m w := by
  induction n generalizing m w with
  | zero => cases w <;> simp [wireRefOk, ways] at hn ⊢
  | succ n ih =>
    cases w with
    | const | inp => rfl
    | gate k =>
      change k < n + 1 at hn
      change k < m at hm
      cases m with
      | zero => omega
      | succ m =>
        change paths11 c r (n+1) k = paths11 c r (m+1) k
        by_cases e : k = r
        · simp [paths11, e]
        by_cases hk : k < c.length
        · obtain ⟨hl, hr⟩ := wf_operands145 c hw k hk
          have go (u : Wire) (h : wireRefOk k u) : ways c r n u = ways c r m u := by
            apply ih <;> cases u <;> simp [wireRefOk] at h ⊢ <;> omega
          rw [waysStep hk e, waysStep hk e, go _ hl, go _ hr]
        · simp [paths11, e, List.getElem?_eq_none (by omega : c.length ≤ k)]

theorem waysZero (hw : WF c) (n : Nat) {w : Wire} (h : wireRefOk r w) :
    ways c r n w = 0 := by
  induction n generalizing w with
  | zero =>
    cases w with
    | gate k => exact ite_eq_right (Nat.ne_of_lt (show k < r from h))
    | _ => rfl
  | succ n ih =>
    cases w with
    | gate k =>
      change k < r at h
      change paths11 c r (n+1) k = 0
      by_cases hk : k < c.length
      · obtain ⟨hl, hr⟩ := wf_operands145 c hw k hk
        have go (u : Wire) (hu : wireRefOk k u) : ways c r n u = 0 := by
          apply ih
          cases u <;> simp [wireRefOk] at hu ⊢ <;> omega
        rw [waysStep hk (Nat.ne_of_lt h), go _ hl, go _ hr]
      · simp [paths11, Nat.ne_of_lt h, List.getElem?_eq_none (by omega : c.length ≤ k)]
    | _ => rfl

theorem waysPred (hw : WF c) (hj : j < c.length) (hne : j ≠ r) :
    paths11 c r c.length j =
      ways c r c.length c[j].lhs + ways c r c.length c[j].rhs := by
  have e := waysStable hw r (w := .gate j) (n := c.length) (m := c.length+1)
    hj (show j < c.length+1 by omega)
  exact e.trans (waysStep hj hne c.length)

def load (c : Circuit) (r : Nat) (F : List Edge) :=
  (F.map fun u => ways c r c.length u.1 * u.2).sum

theorem loadZero (h : ∀ u ∈ F, ways c r c.length u.1 = 0 ∨ u.2 = 0) :
    load c r F = 0 := by
  induction F with
  | nil => rfl
  | cons u F ih =>
    change ways c r c.length u.1 * u.2 + load c r F = 0
    rw [ih (by intro t ht; exact h t (by simp [ht]))]
    rcases h u (by simp) with e | e <;> simp [e]

theorem loadSplit (c : Circuit) (p : F.Perm (L ++ E))
    (hl : ∀ u ∈ L, u.1 = .gate j) (r : Nat) :
    load c r F = paths11 c r c.length j * total (L.map (tag c)) + load c r E := by
  have h : load c r L = paths11 c r c.length j * total (L.map (tag c)) := by
    clear p
    induction L with
    | nil => simp [load, total]
    | cons u L ih =>
      change ways c r c.length u.1 * u.2 + load c r L =
        paths11 c r c.length j * (u.2 + total (L.map (tag c)))
      rw [hl u (by simp), ih (fun t ht => hl t (by simp [ht])), Nat.mul_add]
      rfl
  rw [← h]
  unfold load
  rw [(p.map _).sum_nat, List.map_append, List.sum_append]

theorem sumTag (h : Min11 σ) (hj : j < σ.c.length) (lin : LinGate11 σ.c j)
    (n : Nat) :
    Sum σ (tag σ.c (σ.c[j].lhs,n)).val (tag σ.c (σ.c[j].rhs,n)).val (gv11 σ.c j) := by
  obtain ⟨_, a, ha⟩ := lin.xor
  refine ⟨a, fun v _ => ?_⟩
  rw [gv_eval11 h.inst.pre.wf hj, ha]
  rfl

theorem notSingle (hj : j < c.length) (nr : NoReversal11 c g)
    (one : paths11 c j c.length g = 1) (n : Nat) :
    (tag c (c[j].lhs,n)).single = false ∧ (tag c (c[j].rhs,n)).single = false := by
  have a := nr j hj one
  simp only [preds11, List.getElem?_eq_getElem hj] at a
  simp [tag, a _ (show c[j].lhs ∈ [c[j].lhs, c[j].rhs] by simp),
    a _ (show c[j].rhs ∈ [c[j].lhs, c[j].rhs] by simp)]

theorem flowX (h : Min11 σ) (b : Bool) (hn : b = true → NoReversal11 σ.c g)
    (hi : ∀ i ∈ I, i ∈ σ.S) (nd : I.Nodup)
    (lin : ∀ j ∈ J, LinGate11 σ.c j ∧ j+1 < σ.c.length)
    (ord : J.Pairwise (· > ·)) (a : Book σ.c J I F)
    (path : ∀ r ∈ J, load σ.c r F = paths11 σ.c r σ.c.length g) :
    Flow σ b (F.map (tag σ.c)) (I.length + J.length) := by
  induction J generalizing F with
  | nil => exact rootsX b hi nd a
  | cons j J ih =>
    obtain ⟨lj, hlast⟩ := lin j (by simp)
    have hj : j < σ.c.length := by omega
    obtain ⟨gt, ord'⟩ := List.pairwise_cons.mp ord
    have hw := h.inst.pre.wf
    have before : ∀ r ∈ J, Before σ.c j r := by
      intro r hr
      have := gt r hr
      exact ⟨by omega, fun he => by have := predLower hw he; omega⟩
    obtain ⟨L, E, p, hl, he⟩ := splitEdge F (.gate j)
    obtain ⟨len, pop⟩ := a.pop hw hj before p hl he
    have eq : L.length = ports145 σ.c (.gate j) := by
      simpa [fan, show j ≠ σ.c.length - 1 by omega] using len
    let n := total (L.map (tag σ.c))
    have z : load σ.c j E = 0 := by
      apply loadZero
      intro u hu
      left
      apply waysZero hw
      have hm := a.member (p.mem_iff.mpr (List.mem_append_right L hu))
      have ne := he u hu
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, hk, e⟩ := List.mem_map.mp hm
        rw [← e]
        exact gt k ((List.mem_cons.mp hk).resolve_left (fun hkj => ne (by rw [← e, hkj])))
      · obtain ⟨k, _, e⟩ := List.mem_map.mp hm
        rw [← e]
        trivial
    have val : n = paths11 σ.c j σ.c.length g := by
      have t := path j (by simp)
      rw [loadSplit σ.c p hl, paths_self11, z, Nat.one_mul, Nat.add_zero] at t
      exact t
    have next := ih (fun r hr => lin r (by simp [hr])) ord' (pop n) (by
      intro r hr
      have t := path r (by simp [hr])
      rw [loadSplit σ.c p hl, waysPred hw hj (before r hr).1, Nat.add_mul] at t
      rw [← t, Nat.add_assoc]
      rfl)
    refine .gate next (sumTag h hj lj n) (groupTag hl eq) rfl rfl
      (fun eb en => notSingle hj (hn eb) (val.symm.trans en) n) ?_ ?_
    · simpa only [List.map_append] using p.map (tag σ.c)
    · intro emp
      have := congrArg List.length emp
      rw [List.length_map, List.length_nil] at this
      have := h.live j hlast
      omega

private theorem fullCharge (w : Wire) (p : J.Perm (List.range c.length)) :
    charge c J w = ports145 c w := by
  unfold charge ports145
  rw [(p.map _).sum_nat]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < c.length := by simpa using h₂
  simp only [List.getElem_map, List.getElem_range, preds11, List.getElem?_eq_getElem hi,
    List.count_cons, List.count_nil, beq_iff_eq]
  omega

theorem fullBook (h : Min11 σ) (pos : 0 < σ.c.length)
    (p : J.Perm (List.range σ.c.length)) :
    Book σ.c J (σ.S.filter (referencesInput σ.c)) [(.gate (σ.c.length - 1),0)] := by
  intro w
  rw [fullCharge w p]
  have last : Wire.gate (σ.c.length - 1) ∈ sources J (σ.S.filter (referencesInput σ.c)) := by
    simp [sources, p.mem_iff, show σ.c.length - 1 < σ.c.length by omega]
  by_cases e : w ∈ sources J (σ.S.filter (referencesInput σ.c))
  · rw [ite_eq_left e]
    simp only [fan, List.map_cons, List.map_nil, List.count_cons, List.count_nil,
      beq_iff_eq, Nat.zero_add, Nat.add_comm]
    simp only [eq_comm (a := w)]
  · have ne : Wire.gate (σ.c.length - 1) ≠ w := fun eq => e (eq ▸ last)
    have zero : ports145 σ.c w = 0 := by
      by_cases hz : ports145 σ.c w = 0
      · exact hz
      obtain ⟨d, hd, ho⟩ := reader_of_ports11 σ.c w (by omega)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      exfalso
      cases w with
      | const b =>
        obtain ⟨hl, hr⟩ := (h.operands hi).1 b
        exact ho.elim hl hr
      | inp k =>
        have hr := referencesInput_of_wire σ.c _ (List.getElem_mem hi) k ho
        exact e (by simp [sources, hr, h.inst.pre.covers k hr])
      | gate k =>
        have lt := predLower h.inst.pre.wf (r := i) (j := k) (by
          simpa [preds11, List.getElem?_eq_getElem hi, eq_comm] using ho)
        exact e (by simp [sources, p.mem_iff, show k < σ.c.length by omega])
    simp [zero, ne, e]

private theorem linPred (lin : LinGate11 c j) (hm : Wire.gate r ∈ preds11 c j) :
    LinGate11 c r := by
  cases lin with
  | mk j hj _ _ hl hr =>
    simp only [preds11, List.getElem?_eq_getElem hj, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    exact hm.elim (fun e => hl r e.symm) (fun e => hr r e.symm)

private theorem schedule (hw : WF c) (hg : LinGate11 c g) :
    ∃ A J : List Nat, (A ++ g :: J).Perm (List.range c.length) ∧
      (A ++ g :: J).Pairwise (Before c) ∧ (g :: J).Pairwise (· > ·) ∧
      ∀ j ∈ J, LinGate11 c j := by
  classical
  let select := fun j => decide (j ≤ g ∧ LinGate11 c j)
  let R := (List.range c.length).reverse
  let A := R.filter (fun j => !select j)
  let B := R.filter select
  have desc : R.Pairwise (· > ·) := List.pairwise_reverse.mpr List.pairwise_lt_range
  have ds : B.Pairwise (· > ·) := desc.filter _
  have pm : (A ++ B).Perm (List.range c.length) :=
    (List.perm_append_comm.trans (List.filter_append_perm select R)).trans (List.reverse_perm _)
  have sb : ∀ j ∈ B, j ≤ g ∧ LinGate11 c j := by
    intro j hj
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  have before : R.Pairwise (Before c) := desc.imp (by
    intro i j lt
    exact ⟨by omega, fun hm => by have := predLower hw hm; omega⟩)
  have ord : (A ++ B).Pairwise (Before c) := by
    refine List.pairwise_append.mpr ⟨before.filter _, before.filter _, ?_⟩
    intro i hi j hj
    have ni : ¬ (i ≤ g ∧ LinGate11 c i) := by
      intro h
      have f := (List.mem_filter.mp hi).2
      simp [select, h] at f
    obtain ⟨le, lin⟩ := sb j hj
    refine ⟨fun e => ni (e.symm ▸ sb j hj), fun hm => ni ⟨?_, linPred lin hm⟩⟩
    have := predLower hw hm
    omega
  have mem : g ∈ B := by
    obtain ⟨lt, _⟩ := hg.xor
    simp [B, R, select, lt, hg]
  obtain ⟨J, eq⟩ : ∃ J, B = g :: J := by
    generalize B = K at mem ds sb ⊢
    cases K with
    | nil => contradiction
    | cons j J =>
      rcases List.mem_cons.mp mem with e | hm
      · exact ⟨J, by rw [e]⟩
      have := (List.pairwise_cons.mp ds).1 g hm
      have := (sb j (by simp)).1
      omega
  rw [eq] at pm ord ds sb
  exact ⟨A, J, pm, ord, ds, fun j hj => (sb j (by simp [hj])).2⟩

def value (c : Circuit) (u : Edge) := sig c u.1

theorem tailX {D : List Nat} (h : Min11 σ) (A : List Nat) (n : Nat)
    (ha : ∀ j ∈ A, j < σ.c.length) (ord : (A ++ J).Pairwise (Before σ.c))
    (a : Book σ.c (A ++ J) I F) (hz : ∀ u ∈ F, u.2 = 0)
    (tail : Tail σ (circuitOutput σ.c) (F.map (value σ.c)) n D) :
    ∃ B, Book σ.c J I B ∧ (∀ u ∈ B, u.2 = 0) ∧
      Tail σ (circuitOutput σ.c) (B.map (value σ.c)) (n + A.length) (A.reverse ++ D) := by
  induction A generalizing F n D with
  | nil => exact ⟨F, a, hz, tail⟩
  | cons j A ih =>
    have hj := ha j (by simp)
    obtain ⟨before, ord'⟩ := List.pairwise_cons.mp ord
    obtain ⟨L, E, p, hl, he⟩ := splitEdge F (.gate j)
    obtain ⟨len, pop⟩ := a.pop h.inst.pre.wf hj before p hl he
    have hpos : 0 < L.length := by
      rw [len, fan]
      by_cases e : j = σ.c.length - 1
      · simp [e]
      · have := h.live j (by omega)
        omega
    rw [List.length_cons, show n + (A.length + 1) = n + 1 + A.length by omega]
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih (D := j :: D) (n+1) (fun k hk => ha k (by simp [hk])) ord' (pop 0)
    · intro u hu
      rcases List.mem_cons.mp hu with e | hu
      · simp [e]
      rcases List.mem_cons.mp hu with e | hu
      · simp [e]
      exact hz u (p.mem_iff.mpr (List.mem_append_right _ hu))
    · refine Tail.step (x := sig σ.c σ.c[j].lhs) (y := sig σ.c σ.c[j].rhs)
        (z := gv11 σ.c j) (f := σ.c[j].fn) (L := L.map (value σ.c))
        (E := E.map (value σ.c)) tail ⟨false, ?_⟩ ?_ ?_ ?_ ?_
      · intro v _
        rw [gv_eval11 h.inst.pre.wf hj, Bool.xor_false]
        rfl
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        rw [value, hl u hu]
        exact sameSelf _ _
      · intro emp
        have := congrArg List.length emp
        rw [List.length_map, List.length_nil] at this
        omega
      · simpa only [List.map_append] using p.map (value σ.c)
      · rintro τ ⟨hj',fix,hg⟩
        refine ⟨fix,hg.imp_left ?_⟩
        rw [List.length_map,len,fan]
        omega

theorem coneX {σ : State145} (h : Min11 σ) {g : Nat} (hg : LinGate11 σ.c g)
    (hb : 2 ≤ ports145 σ.c (.gate g)) (b : Bool) (hn : b = true → NoReversal11 σ.c g) :
    ∃ (x y : Pin) (E L : List Pin) (n m : Nat),
      Flow σ b (x :: y :: E) n ∧ Sum σ x.val y.val (gv11 σ.c g) ∧
      (∀ t ∈ E, t.paths = 0) ∧ x.paths = 1 ∧ y.paths = 1 ∧
      (b = true → x.single = false ∧ y.single = false) ∧ (x.gate = true ∨ y.gate = true) ∧
      (∀ u ∈ L, Same σ u.val (gv11 σ.c g)) ∧ L.length = ports145 σ.c (.gate g) ∧
      (∃ T D, Tail σ (circuitOutput σ.c) T m D ∧ T.Perm ((L ++ E).map Pin.val) ∧
        ∀ j, g < j → j < σ.c.length → j ∈ D) ∧
      n + 1 + m ≤ vWeight37 σ := by
  have hw := h.inst.pre.wf
  have last := h.not_last11 (g := g) (by omega)
  have gl : g < σ.c.length := by omega
  obtain ⟨A, J, p, ord, desc, lin⟩ := schedule hw hg
  have ha : ∀ j ∈ A, j < σ.c.length := fun j hj =>
    List.mem_range.mp (p.mem_iff.mp (List.mem_append_left _ hj))
  have init := fullBook h (by omega) p
  have ne : σ.c ≠ [] := fun e => by simp [e] at gl
  obtain ⟨B, book, hz, tail⟩ := tailX h A 0 ha ord init
    (by simp) (.done ⟨false, fun v _ => by
      rw [Bool.xor_false]
      exact circuitOutput_eq_getD_last σ.c ne v⟩)
  rw [Nat.zero_add] at tail
  obtain ⟨L, E, perm, hl, he⟩ := splitEdge B (.gate g)
  have before := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  obtain ⟨len, pop⟩ := book.pop hw gl before perm hl he
  have len' : L.length = ports145 σ.c (.gate g) := by
    simpa [fan, show g ≠ σ.c.length - 1 by omega] using len
  have zero : ∀ u ∈ E, u.2 = 0 := fun u hu =>
    hz u (perm.mem_iff.mpr (List.mem_append_right _ hu))
  obtain ⟨gt, desc'⟩ := List.pairwise_cons.mp desc
  have flow := flowX h b hn (fun i hi => (List.mem_filter.mp hi).1)
    (h.inst.pre.Snodup.filter _) (fun j hj => ⟨lin j hj, by have := gt j hj; omega⟩)
    desc' (pop 1) (by
      intro r hr
      rw [waysPred hw gl (before r hr).1]
      change ways σ.c r σ.c.length σ.c[g].lhs * 1 +
        (ways σ.c r σ.c.length σ.c[g].rhs * 1 + load σ.c r E) = _
      rw [loadZero (fun u hu => Or.inr (zero u hu)), Nat.add_zero, Nat.mul_one, Nat.mul_one])
  refine ⟨_, _, E.map (tag σ.c), L.map (tag σ.c), _, _, flow, sumTag h gl hg 1,
    ?_, rfl, rfl, fun eb => notSingle gl (hn eb) (paths_self11 σ.c g) 1, ?_, ?_,
    by rw [List.length_map, len'], ⟨_, _, tail, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact zero u hu
  · obtain ⟨k, hk⟩ := (h.branch11 hg hb).1
    simp only [preds11, List.getElem?_eq_getElem gl, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with hk | hk
    · left
      rw [← hk]
      rfl
    · right
      rw [← hk]
      rfl
  · exact fun u hu => (groupTag (σ := σ) hl len' u hu).1
  · rw [← List.map_append, List.map_map]
    exact perm.map (value σ.c)
  · intro j lt hj
    have mem := p.mem_iff.mpr (List.mem_range.mpr hj)
    rcases List.mem_append.mp mem with e | e
    · simpa using e
    rcases List.mem_cons.mp e with e | e
    · omega
    · have := gt j e; omega
  · have size := p.length_eq
    rw [List.length_append, List.length_cons, List.length_range] at size
    unfold vWeight37 reads145
    omega

end X11
