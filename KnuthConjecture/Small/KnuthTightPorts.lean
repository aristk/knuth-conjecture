import KnuthConjecture.Small.KnuthHyperplane
import KnuthConjecture.Small.KnuthPortChart

set_option autoImplicit false
namespace KnuthTightPorts
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthPortChart KnuthCofactorParity KnuthDeg4
open L4GraphReducedMinimal

def IsAnd (c : Circuit) (h : Nat) : Prop :=
  h < c.length ∧ ∃ a b cc : Bool, (c.getD h GATE_DEFAULT).fn = .andLike a b cc

/-- Slot `(h, false)` is the left operand of gate `h`, `(h, true)` the right one. -/
def slotWire (c : Circuit) (s : Nat × Bool) : Wire :=
  if s.2 then (c.getD s.1 GATE_DEFAULT).rhs else (c.getD s.1 GATE_DEFAULT).lhs

theorem slot_of_operand {c : Circuit} {h : Nat} {w : Wire}
    (hw : (c.getD h GATE_DEFAULT).lhs = w ∨ (c.getD h GATE_DEFAULT).rhs = w) :
    ∃ b, slotWire c (h, b) = w := by
  rcases hw with hw | hw
  · exact ⟨false, hw⟩
  · exact ⟨true, hw⟩

/-- AND gates reachable from `g` along AND-to-AND operand edges. -/
inductive ReachAnd (c : Circuit) (g : Nat) : Nat → Prop
  | refl : ReachAnd c g g
  | step {h j : Nat} : ReachAnd c g h → IsAnd c h →
      ((c.getD h GATE_DEFAULT).lhs = .gate j ∨ (c.getD h GATE_DEFAULT).rhs = .gate j) →
      IsAnd c j → ReachAnd c g j

theorem ReachAnd.isAnd {c : Circuit} {g j : Nat} (hg : IsAnd c g) (hj : ReachAnd c g j) :
    IsAnd c j := by
  cases hj with
  | refl => exact hg
  | step _ _ _ hand => exact hand

theorem ReachAnd.parent {c : Circuit} {g j : Nat} (hj : ReachAnd c g j) (hne : j ≠ g) :
    ∃ h, ReachAnd c g h ∧
      ((c.getD h GATE_DEFAULT).lhs = .gate j ∨ (c.getD h GATE_DEFAULT).rhs = .gate j) := by
  cases hj with
  | refl => exact absurd rfl hne
  | step hh _ harg _ => exact ⟨_, hh, harg⟩

theorem idxOf_getElem? {ports : List Wire} {w : Wire} (hw : w ∈ ports) :
    ports[ports.idxOf w]? = some w := by
  have hi := List.idxOf_lt_length_of_mem hw
  have he : ports[ports.idxOf w] = w := by
    have h := List.findIdx_getElem (p := fun z : Wire => z == w) (xs := ports) (w := hi)
    exact beq_iff_eq.mp h
  rw [List.getElem?_eq_getElem hi, he]

theorem idxOf_inj {ports : List Wire} {w w' : Wire} (hw : w ∈ ports) (hw' : w' ∈ ports)
    (h : ports.idxOf w = ports.idxOf w') : w = w' := by
  have h1 := idxOf_getElem? hw
  have h2 := idxOf_getElem? hw'
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-- In port coordinates an AND of the cone of `g` depends only on the coordinates of the
ports read inside the cone. -/
theorem cone_support {c : Circuit} (hwf : WFFrom 0 c) {ports : List Wire}
    (hcover : Covers c ports) {g : Nat} (hg : IsAnd c g) (y y' : Point)
    (hagree : ∀ h, ReachAnd c g h → ∀ w,
      ((c.getD h GATE_DEFAULT).lhs = w ∨ (c.getD h GATE_DEFAULT).rhs = w) → w ∈ ports →
      y (ports.idxOf w) = y' (ports.idxOf w)) :
    ∀ j, ReachAnd c g j →
      value (portCircuit ports c) y (.gate j) = value (portCircuit ports c) y' (.gate j) := by
  have hqwf := portCircuit_wf ports c 0 hwf
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    obtain ⟨hjl, a, b, cc, hf⟩ := hj.isAnd hg
    have hjq : j < (portCircuit ports c).length := by simpa [portCircuit] using hjl
    have hmem : c.getD j GATE_DEFAULT ∈ c := getD_mem c GATE_DEFAULT j hjl
    have href := refOk hwf hjl
    have hw : ∀ w, wireRefOk j w →
        ((c.getD j GATE_DEFAULT).lhs = w ∨ (c.getD j GATE_DEFAULT).rhs = w) →
        value (portCircuit ports c) y (portWire ports w) =
          value (portCircuit ports c) y' (portWire ports w) := by
      intro w hwr harg
      by_cases hp : w ∈ ports
      · simp only [portWire, ite_eq_left hp, value, getWire]
        exact hagree j hj w harg hp
      · simp only [portWire, ite_eq_right hp]
        cases w with
        | const bit => rfl
        | inp i => exact (hp (hcover _ hmem a b cc hf _ harg (Or.inl ⟨i, rfl⟩))).elim
        | gate i =>
            have hi : i < j := hwr
            cases hif : (c.getD i GATE_DEFAULT).fn with
            | andLike u v s =>
                exact ih i hi (ReachAnd.step hj ⟨hjl, a, b, cc, hf⟩ harg
                  ⟨by omega, u, v, s, hif⟩)
            | xorLike s =>
                exact (hp (hcover _ hmem a b cc hf _ harg
                  (Or.inr ⟨i, s, by omega, rfl, hif⟩))).elim
    change (runCircuitAux y [] (portCircuit ports c)).getD j false =
      (runCircuitAux y' [] (portCircuit ports c)).getD j false
    rw [val_gate hqwf hjq y, val_gate hqwf hjq y', portCircuit_getD ports c j hjl]
    simp only [portGate, hf]
    change evalGate _ (value (portCircuit ports c) y (portWire ports _))
        (value (portCircuit ports c) y (portWire ports _)) =
      evalGate _ (value (portCircuit ports c) y' (portWire ports _))
        (value (portCircuit ports c) y' (portWire ports _))
    rw [hw _ href.1 (Or.inl rfl), hw _ href.2 (Or.inr rfl)]

/-- **The odd cone reads every port.** -/
theorem cone_reads_all (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) {c : Circuit}
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {ports : List Wire} (hsize : ports.length = n) (hcover : Covers c ports) :
    ∃ g, IsAnd c g ∧ ∀ w ∈ ports, ∃ h, ReachAnd c g h ∧
      ((c.getD h GATE_DEFAULT).lhs = w ∨ (c.getD h GATE_DEFAULT).rhs = w) := by
  obtain ⟨g, hg, a, b, cc, hf, _, hess⟩ :=
    MOD3_port_normal_form_seed n r hn hδ c hwf hpos hcomp ports hsize hcover
  refine ⟨g, ⟨hg, a, b, cc, hf⟩, ?_⟩
  intro P hP
  apply Classical.byContradiction
  intro hno
  have hi : ports.idxOf P < n := by
    have := List.idxOf_lt_length_of_mem hP
    omega
  obtain ⟨y, hy⟩ := hess _ hi
  apply hy
  refine cone_support hwf hcover ⟨hg, a, b, cc, hf⟩ _ _ ?_ g ReachAnd.refl
  intro h hh w harg hw
  have hne : ports.idxOf w ≠ ports.idxOf P := by
    intro heq
    exact hno ⟨h, hh, by rw [← idxOf_inj hw hP heq]; exact harg⟩
  simp only [updAt, ite_eq_right hne]

def isAndB (gd : GateDef) : Bool :=
  match gd.fn with
  | .xorLike _ => false
  | .andLike _ _ _ => true

theorem acount_eq (c : Circuit) : Acount c = (c.filter isAndB).length := rfl

/-- Both slots of every gate of `L`. -/
def slotsOf (L : List Nat) : List (Nat × Bool) :=
  L.map (fun h => (h, false)) ++ L.map (fun h => (h, true))

theorem slots_le {L : List Nat} {S : List (Nat × Bool)} (hS : S.Nodup)
    (hsub : ∀ s ∈ S, s.1 ∈ L) : S.length ≤ 2 * L.length := by
  have h := L4R9ListCore.nodup_subset_length_le S (slotsOf L) hS (by
    intro s hs
    obtain ⟨h, b⟩ := s
    have hh : h ∈ L := hsub _ hs
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨h, hh, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨h, hh, rfl⟩))
  simp only [slotsOf, List.length_append, List.length_map] at h
  omega

theorem port_ne_and {c : Circuit} {w : Wire} (hw : IsPort c w) {h : Nat} (hh : IsAnd c h) :
    w ≠ .gate h := by
  intro heq
  subst heq
  obtain ⟨_, a, b, cc, hf⟩ := hh
  rcases hw with ⟨i, hi⟩ | ⟨k, s, _, hk, hfk⟩
  · cases hi
  · cases hk
    rw [hf] at hfk
    cases hfk

/-- **Tree property.** With a covering list of `n` ports and at most `n − 1` AND gates, two AND
slots reading the same listed port coincide. -/
theorem port_slot_unique (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) {c : Circuit}
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {ports : List Wire} (hsize : ports.length = n) (hnd : ports.Nodup)
    (hcover : Covers c ports) (hports : ∀ w ∈ ports, IsPort c w) (hA : Acount c + 1 ≤ n)
    {P : Wire} (hP : P ∈ ports) {s1 s2 : Nat × Bool} (h1 : IsAnd c s1.1) (h2 : IsAnd c s2.1)
    (hw1 : slotWire c s1 = P) (hw2 : slotWire c s2 = P) : s1 = s2 := by
  classical
  apply Classical.byContradiction
  intro hne
  obtain ⟨g, hg, hreach⟩ := cone_reads_all n r hn hδ hwf hpos hcomp hsize hcover
  let Kl : List Nat := (List.range c.length).filter (fun h => decide (ReachAnd c g h))
  let Al : List Nat := (List.range c.length).filter (fun h => isAndB (c.getD h GATE_DEFAULT))
  have hKl : ∀ h, h ∈ Kl ↔ ReachAnd c g h := by
    intro h
    simp only [Kl, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun hh => hh.2, fun hh => ⟨(hh.isAnd hg).1, hh⟩⟩
  have hAl : ∀ h, IsAnd c h → h ∈ Al := by
    intro h hh
    obtain ⟨hl, a, b, cc, hf⟩ := hh
    simp only [Al, List.mem_filter, List.mem_range]
    exact ⟨hl, by unfold isAndB; rw [hf]⟩
  have hAlen : Al.length = Acount c := by
    rw [acount_eq]
    exact range_filter_getD_length isAndB GATE_DEFAULT c
  have hKnd : Kl.Nodup := List.nodup_range.sublist List.filter_sublist
  have hgK : g ∈ Kl := (hKl g).2 ReachAnd.refl
  have hKand : ∀ h ∈ Kl, IsAnd c h := fun h hh => ((hKl h).1 hh).isAnd hg
  have hσ : ∀ w ∈ ports, ∃ s : Nat × Bool, s.1 ∈ Kl ∧ slotWire c s = w := by
    intro w hw
    obtain ⟨h, hh, harg⟩ := hreach w hw
    obtain ⟨b, hb⟩ := slot_of_operand harg
    exact ⟨(h, b), (hKl h).2 hh, hb⟩
  have hτ : ∀ h ∈ Kl.erase g, ∃ s : Nat × Bool, s.1 ∈ Kl ∧ slotWire c s = .gate h := by
    intro h hh
    obtain ⟨hne', hhK⟩ := (List.Nodup.mem_erase_iff hKnd).1 hh
    obtain ⟨h', hh', harg⟩ := ((hKl h).1 hhK).parent hne'
    obtain ⟨b, hb⟩ := slot_of_operand harg
    exact ⟨(h', b), (hKl h').2 hh', hb⟩
  let σf : Wire → Nat × Bool := fun w =>
    if hw : w ∈ ports then Classical.choose (hσ w hw) else (0, false)
  have hσf : ∀ w ∈ ports, (σf w).1 ∈ Kl ∧ slotWire c (σf w) = w := by
    intro w hw
    simp only [σf, dite_eq_left hw]
    exact Classical.choose_spec (hσ w hw)
  let τf : Nat → Nat × Bool := fun h =>
    if hh : h ∈ Kl.erase g then Classical.choose (hτ h hh) else (0, false)
  have hτf : ∀ h ∈ Kl.erase g, (τf h).1 ∈ Kl ∧ slotWire c (τf h) = .gate h := by
    intro h hh
    simp only [τf, dite_eq_left hh]
    exact Classical.choose_spec (hτ h hh)
  have hL1 : (ports.map σf).Nodup := nodup_map_on ports hnd σf (by
    intro x hx y hy hxy
    have e1 := (hσf x hx).2
    have e2 := (hσf y hy).2
    rw [hxy] at e1
    rw [e1] at e2
    exact e2)
  have hL2 : ((Kl.erase g).map τf).Nodup := nodup_map_on (Kl.erase g) (hKnd.erase g) τf (by
    intro x hx y hy hxy
    have e1 := (hτf x hx).2
    have e2 := (hτf y hy).2
    rw [hxy] at e1
    rw [e1] at e2
    exact Wire.gate.inj e2)
  have hdisj : ∀ a ∈ ports.map σf, ∀ b ∈ (Kl.erase g).map τf, a ≠ b := by
    intro a ha b hb hab
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hb
    have e1 := (hσf w hw).2
    have e2 := (hτf h hh).2
    rw [hab, e2] at e1
    exact port_ne_and (hports w hw) (hKand h (List.mem_of_mem_erase hh)) e1.symm
  have hnd12 : (ports.map σf ++ (Kl.erase g).map τf).Nodup :=
    List.nodup_append.mpr ⟨hL1, hL2, hdisj⟩
  have hsub12 : ∀ s ∈ ports.map σf ++ (Kl.erase g).map τf, s.1 ∈ Kl := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
      exact (hσf w hw).1
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hs
      exact (hτf h hh).1
  have hlen12 : (ports.map σf ++ (Kl.erase g).map τf).length = n + (Kl.length - 1) := by
    rw [List.length_append, List.length_map, List.length_map, List.length_erase_of_mem hgK,
      hsize]
  have hcone := slots_le hnd12 hsub12
  obtain ⟨e, he1, he2, hePs⟩ : ∃ e : Nat × Bool, IsAnd c e.1 ∧ slotWire c e = P ∧ e ≠ σf P := by
    by_cases h : s1 = σf P
    · exact ⟨s2, h2, hw2, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨s1, h1, hw1, h⟩
  have heL1 : e ∉ ports.map σf := by
    intro hm
    obtain ⟨w, hw, hwe⟩ := List.mem_map.mp hm
    have e1 := (hσf w hw).2
    rw [hwe, he2] at e1
    apply hePs
    rw [← hwe, ← e1]
  have heL2 : e ∉ (Kl.erase g).map τf := by
    intro hm
    obtain ⟨h, hh, hhe⟩ := List.mem_map.mp hm
    have e2 := (hτf h hh).2
    rw [hhe, he2] at e2
    exact port_ne_and (hports P hP) (hKand h (List.mem_of_mem_erase hh)) e2
  have hnde : (e :: (ports.map σf ++ (Kl.erase g).map τf)).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => (List.mem_append.mp hm).elim heL1 heL2, hnd12⟩
  have hsube : ∀ s ∈ e :: (ports.map σf ++ (Kl.erase g).map τf), s.1 ∈ Al := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hAl _ he1
    · exact hAl _ (hKand _ (hsub12 s hs))
  have hall := slots_le hnde hsube
  have hKpos : 0 < Kl.length := List.length_pos_of_mem hgK
  rw [List.length_cons, hlen12] at hall
  rw [hlen12] at hcone
  omega

theorem eq_of_xor_false {p q : Bool} (h : xor p q = false) : p = q := by
  cases p <;> cases q <;> simp_all

/-- If every AND below `k` agrees at `x` and `y`, every wire read at position `k` changes by its
raw linear form. -/
theorem wire_difference_below {c : Circuit} (hwf : WFFrom 0 c) (n : Nat) (x y : Point)
    (hsupp : OnCube n (fun i => xor (x i) (y i))) (k : Nat)
    (hand : ∀ j, j < k → j < c.length → ∀ a b cc : Bool,
      (c.getD j GATE_DEFAULT).fn = .andLike a b cc →
      value c x (.gate j) = value c y (.gate j)) :
    ∀ w, wireRefOk k w → xor (value c x w) (value c y w) =
      dot n (wireMask (runMask [] c) w) (fun i => xor (x i) (y i)) := by
  have hgate : ∀ j, j < k → j < c.length →
      xor (value c x (.gate j)) (value c y (.gate j)) =
        dot n ((runMask [] c).getD j (fun _ => false)) (fun i => xor (x i) (y i)) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro hjk hj
      have hw : ∀ w, wireRefOk j w →
          xor (value c x w) (value c y w) =
            dot n (wireMask (runMask [] c) w) (fun i => xor (x i) (y i)) := by
        intro w hwref
        cases w with
        | inp i => exact (dot_single n i _ hsupp).symm
        | const bit => simp [value, getWire, wireMask, dot_zero_coeff]
        | gate i =>
            have hi : i < j := hwref
            exact ih i hi (by omega) (by omega)
      cases hf : (c.getD j GATE_DEFAULT).fn with
      | andLike a b cc =>
          rw [hand j hjk hj a b cc hf, Bool.xor_self, runMask_getD_and c [] j a b cc hf hj]
          exact (dot_zero_coeff _ _ n (fun _ _ => rfl)).symm
      | xorLike s =>
          have href := refOk hwf hj
          have hm := runMask_getD_gate c [] hwf j hj
          simp only [List.nil_append] at hm
          rw [hm]
          simp only [gateMask, hf, fnMask, dot_xor]
          rw [← hw _ href.1, ← hw _ href.2]
          change xor ((runCircuitAux x [] c).getD j false)
            ((runCircuitAux y [] c).getD j false) = _
          rw [val_gate hwf hj x, val_gate hwf hj y]
          simp only [hf, evalGate]
          have hxor (xl xr yl yr bit : Bool) :
              xor (xor (xor xl xr) bit) (xor (xor yl yr) bit) =
                xor (xor xl yl) (xor xr yr) := by
            cases xl <;> cases xr <;> cases yl <;> cases yr <;> cases bit <;> rfl
          exact hxor _ _ _ _ s
  intro w hw
  cases w with
  | inp i => exact (dot_single n i _ hsupp).symm
  | const bit => simp [value, getWire, wireMask, dot_zero_coeff]
  | gate j =>
      have hj : j < k := hw
      by_cases hjl : j < c.length
      · exact hgate j hj hjl
      · have hrun (z : Point) : (runCircuitAux z [] c).getD j false = false := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [runCircuitAux_length]; omega)]
          rfl
        have hmask : (runMask [] c).getD j (fun _ => false) = (fun _ => false) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [runMask_length]; omega)]
          rfl
        change xor ((runCircuitAux x [] c).getD j false)
          ((runCircuitAux y [] c).getD j false) = _
        rw [hrun, hrun, show wireMask (runMask [] c) (.gate j) = (fun _ => false) from hmask]
        exact (dot_zero_coeff _ _ n (fun _ _ => rfl)).symm

/-- **Affine below the first AND.** On the cube, a wire read before the first AND equals its raw
form plus its value at the origin. -/
theorem affine_below {c : Circuit} (hwf : WFFrom 0 c) (n : Nat) {g : Nat}
    (hfirst : ∀ j, j < g → ¬ IsAnd c j) {w : Wire} (hw : wireRefOk g w) {x : Point}
    (hx : OnCube n x) :
    value c x w = xor (dot n (wireMask (runMask [] c) w) x) (value c (fun _ => false) w) := by
  have h := wire_difference_below hwf n x (fun _ => false) (by
      intro i hi
      simp only [Bool.xor_false]
      exact hx i hi) g
    (fun j hj hjl a b cc hf => absurd ⟨hjl, a, b, cc, hf⟩ (hfirst j hj)) w hw
  have hcong : dot n (wireMask (runMask [] c) w) (fun i => xor (x i) false) =
      dot n (wireMask (runMask [] c) w) x :=
    dot_congr _ _ _ n (fun i _ => Bool.xor_false (x i))
  rw [hcong] at h
  rw [← h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem dot_congr_left (L M v : Nat → Bool) :
    ∀ n, (∀ i, i < n → L i = M i) → dot n L v = dot n M v
  | 0, _ => rfl
  | n + 1, h => by
      simp only [dot]
      rw [dot_congr_left L M v n (fun i hi => h i (by omega)), h n (by omega)]

/-- **Dual shift.** For a listed port `P` of a covering list of at most `n` ports there is a shift
supported below `n`, orthogonal to every other listed port and seen by `P`. -/
theorem dual_shift (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) {c : Circuit}
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {ports : List Wire} (hsize : ports.length ≤ n) (hcover : Covers c ports)
    {P : Wire} (hP : P ∈ ports) :
    ∃ v : Point, (∀ i, n ≤ i → v i = false) ∧ (∃ i, i < n ∧ v i = true) ∧
      (∀ w ∈ ports, w ≠ P → dot n (wireMask (runMask [] c) w) v = false) ∧
      dot n (wireMask (runMask [] c) P) v = true := by
  have hlen := List.length_pos_of_mem hP
  obtain ⟨v, hsupp, hnz, horth⟩ :=
    exists_orth n ((ports.erase P).map (wireMask (runMask [] c))) (by
      rw [List.length_map, List.length_erase_of_mem hP]
      omega)
  have hother : ∀ w ∈ ports, w ≠ P → dot n (wireMask (runMask [] c) w) v = false :=
    fun w hw hne => horth _ (List.mem_map_of_mem ((List.mem_erase_of_ne hne).2 hw))
  refine ⟨v, hsupp, hnz, hother, ?_⟩
  cases hPv : dot n (wireMask (runMask [] c) P) v with
  | true => rfl
  | false =>
      exact absurd (andBlind_of_orth n c v hsupp (fun gd hgd a b cc hfn w hw hp => by
          by_cases hwP : w = P
          · rw [hwP]
            exact hPv
          · exact hother w (hcover gd hgd a b cc hfn w hw hp) hwP))
        (shift_obstruction n r hn hδ c hwf hpos hcomp v hnz hsupp)

/-- Every listed port has a nonzero mask below `n`. -/
theorem port_mask_ne_zero (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) {c : Circuit}
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {ports : List Wire} (hsize : ports.length ≤ n) (hcover : Covers c ports)
    {P : Wire} (hP : P ∈ ports) : ∃ i, i < n ∧ wireMask (runMask [] c) P i = true := by
  obtain ⟨v, _, _, _, hPv⟩ := dual_shift n r hn hδ hwf hpos hcomp hsize hcover hP
  apply Classical.byContradiction
  intro hno
  rw [dot_zero_coeff _ v n (fun j hj => by
    cases h : wireMask (runMask [] c) P j with
    | false => rfl
    | true => exact absurd ⟨j, hj, h⟩ hno)] at hPv
  cases hPv

theorem first_and_period (n r : Nat) (hn : 2 ≤ n) (hδ : (n + r) % 3 ≠ 0) {c : Circuit}
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {ports : List Wire} (hsize : ports.length ≤ n) (hcover : Covers c ports)
    {g : Nat} (hfirst : ∀ j, j < g → ¬ IsAnd c j)
    {Y Z : Wire} (hY : Y ∈ ports) (hZ : Z ∈ ports) (hYZ : Y ≠ Z) (hYg : wireRefOk g Y)
    {β κ : Bool} (hblock : ∀ x, value c x Y = β → value c x (.gate g) = κ)
    (hZonly : ∀ s : Nat × Bool, IsAnd c s.1 → slotWire c s = Z → s.1 = g) :
    ∃ v : Point, (∀ i, n ≤ i → v i = false) ∧ (∃ i, i < n ∧ v i = true) ∧
      dot n (wireMask (runMask [] c) Y) v = false ∧
      dot n (wireMask (runMask [] c) Z) v = true ∧
      ∃ e, ∀ x, value c x Y = β → MOD 3 r n (flipBelow n v x) = xor (MOD 3 r n x) e := by
  obtain ⟨v, hsupp, hnz, horth, hZv⟩ := dual_shift n r hn hδ hwf hpos hcomp hsize hcover hZ
  have hYv := horth Y hY hYZ
  refine ⟨v, hsupp, hnz, hYv, hZv,
    dot n (wireMask (runMask [] c) (.gate (c.length - 1))) v, ?_⟩
  intro x hx
  have hdiff : (fun i => xor (x i) (shiftIn v x i)) = v := by
    funext i
    simp only [shiftIn]
    cases x i <;> cases v i <;> rfl
  have hsupp' : OnCube n (fun i => xor (x i) (shiftIn v x i)) := by
    rw [hdiff]
    exact hsupp
  have hagree : ∀ j, j < c.length → ∀ a b cc : Bool,
      (c.getD j GATE_DEFAULT).fn = .andLike a b cc →
      value c x (.gate j) = value c (shiftIn v x) (.gate j) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro hj a b cc hf
      by_cases hjg : j = g
      · rw [hjg]
        have hdY := wire_difference_below hwf n x (shiftIn v x) hsupp' g
          (fun i hi hil a' b' cc' hf' => absurd ⟨hil, a', b', cc', hf'⟩ (hfirst i hi)) Y hYg
        rw [hdiff, hYv] at hdY
        have hY' : value c (shiftIn v x) Y = β := (eq_of_xor_false hdY).symm.trans hx
        rw [hblock x hx, hblock _ hY']
      · have hmem : c.getD j GATE_DEFAULT ∈ c := getD_mem c GATE_DEFAULT j hj
        have href := refOk hwf hj
        have hw : ∀ w, wireRefOk j w →
            ((c.getD j GATE_DEFAULT).lhs = w ∨ (c.getD j GATE_DEFAULT).rhs = w) →
            value c x w = value c (shiftIn v x) w := by
          intro w hwr harg
          by_cases hp : IsPort c w
          · have hwm := hcover _ hmem a b cc hf w harg hp
            have hwZ : w ≠ Z := by
              intro hwZ
              obtain ⟨bs, hbs⟩ := slot_of_operand harg
              exact hjg (hZonly (j, bs) ⟨hj, a, b, cc, hf⟩ (hbs.trans hwZ))
            have hd := wire_difference_below hwf n x (shiftIn v x) hsupp' j ih w hwr
            rw [hdiff, horth w hwm hwZ] at hd
            exact eq_of_xor_false hd
          · cases w with
            | inp i => exact absurd (Or.inl ⟨i, rfl⟩) hp
            | const bit => rfl
            | gate i =>
                have hi : i < j := hwr
                cases hif : (c.getD i GATE_DEFAULT).fn with
                | andLike u v' s => exact ih i hi (by omega) u v' s hif
                | xorLike s => exact absurd (Or.inr ⟨i, s, by omega, rfl, hif⟩) hp
        change (runCircuitAux x [] c).getD j false =
          (runCircuitAux (shiftIn v x) [] c).getD j false
        rw [val_gate hwf hj x, val_gate hwf hj (shiftIn v x)]
        change evalGate _ (value c x _) (value c x _) =
          evalGate _ (value c (shiftIn v x) _) (value c (shiftIn v x) _)
        rw [hw _ href.1 (Or.inl rfl), hw _ href.2 (Or.inr rfl)]
  have hout := wire_difference hwf n x (shiftIn v x) hsupp' hagree (.gate (c.length - 1))
  rw [hdiff] at hout
  rw [← shiftIn_eq_flipBelow n v x hsupp, ← hcomp, ← hcomp,
    output_eq_getD_last c _ hpos, output_eq_getD_last c x hpos]
  change value c (shiftIn v x) (.gate (c.length - 1)) =
    xor (value c x (.gate (c.length - 1))) _
  rw [← hout, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- A mask equal to one coordinate below `n`. -/
def Single (n : Nat) (L : Nat → Bool) (a : Nat) : Prop :=
  a < n ∧ ∀ i, i < n → L i = decide (i = a)

/-- A mask equal to two distinct coordinates below `n`. -/
def Pair (n : Nat) (L : Nat → Bool) (a b : Nat) : Prop :=
  a < n ∧ b < n ∧ a ≠ b ∧ ∀ i, i < n → L i = (decide (i = a) || decide (i = b))

theorem Pair.swap {n : Nat} {L : Nat → Bool} {a b : Nat} (h : Pair n L a b) : Pair n L b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun i hi => by rw [h.2.2.2 i hi, Bool.or_comm]⟩

theorem dot_single_of {n : Nat} {L : Nat → Bool} {a : Nat} (h : Single n L a) (v : Nat → Bool) :
    dot n L v = v a := by
  rw [dot_congr_left L (fun j => decide (j = a)) v n h.2]
  exact dot_single_lt a v n h.1

theorem dot_pair_of {n : Nat} {L : Nat → Bool} {a b : Nat} (h : Pair n L a b) (v : Nat → Bool) :
    dot n L v = xor (v a) (v b) := by
  obtain ⟨ha, hb, hab, hL⟩ := h
  rw [dot_congr_left L (fun j => xor (decide (j = a)) (decide (j = b))) v n (fun i hi => by
      rw [hL i hi]
      by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp_all), dot_xor,
    dot_single_lt a v n ha, dot_single_lt b v n hb]

/-- The first AND is blocked by its left operand at its left constant. -/
theorem and_blocks_lhs {c : Circuit} (hwf : WFFrom 0 c) {g : Nat} (hg : g < c.length)
    {a b cc : Bool} (hf : (c.getD g GATE_DEFAULT).fn = .andLike a b cc) (x : Point)
    (hx : value c x (c.getD g GATE_DEFAULT).lhs = a) : value c x (.gate g) = cc := by
  change (runCircuitAux x [] c).getD g false = cc
  rw [val_gate hwf hg x, hf]
  change evalGate _ (value c x _) (value c x _) = cc
  rw [hx]
  simp [evalGate]

theorem and_blocks_rhs {c : Circuit} (hwf : WFFrom 0 c) {g : Nat} (hg : g < c.length)
    {a b cc : Bool} (hf : (c.getD g GATE_DEFAULT).fn = .andLike a b cc) (x : Point)
    (hx : value c x (c.getD g GATE_DEFAULT).rhs = b) : value c x (.gate g) = cc := by
  change (runCircuitAux x [] c).getD g false = cc
  rw [val_gate hwf hg x, hf]
  change evalGate _ (value c x _) (value c x _) = cc
  rw [hx]
  simp [evalGate]

/-- **Lemma 1 at the first AND.** The blocking operand has a one- or two-coordinate mask, and the
dual shift of the other operand is fixed accordingly. -/
theorem first_and_hyperplane (n r : Nat) (hn : 6 ≤ n) (hδ : (n + r) % 3 ≠ 0) {c : Circuit}
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {ports : List Wire} (hsize : ports.length ≤ n) (hcover : Covers c ports)
    {g : Nat} (hfirst : ∀ j, j < g → ¬ IsAnd c j)
    {Y Z : Wire} (hY : Y ∈ ports) (hZ : Z ∈ ports) (hYZ : Y ≠ Z) (hYg : wireRefOk g Y)
    {β κ : Bool} (hblock : ∀ x, value c x Y = β → value c x (.gate g) = κ)
    (hZonly : ∀ s : Nat × Bool, IsAnd c s.1 → slotWire c s = Z → s.1 = g) :
    ∃ v : Point, dot n (wireMask (runMask [] c) Z) v = true ∧
      ((∃ a b, Pair n (wireMask (runMask [] c) Y) a b ∧ Pair n v a b) ∨
        (∃ a, Single n (wireMask (runMask [] c) Y) a ∧ ∀ i, i < n → v i = !decide (i = a))) := by
  obtain ⟨v, _, hnz, hYv, hZv, e, hper⟩ :=
    first_and_period n r (by omega) hδ hwf hpos hcomp hsize hcover hfirst hY hZ hYZ hYg hblock
      hZonly
  have hLY := port_mask_ne_zero n r (by omega) hδ hwf hpos hcomp hsize hcover hY
  have hhyp : ∀ x, dot n (wireMask (runMask [] c) Y) x = xor β (value c (fun _ => false) Y) →
      MOD 3 r n (flipBelow n v x) = xor (MOD 3 r n x) e := by
    intro x hx
    have hx'n : OnCube n (fun i => if i < n then x i else false) := fun i hi => by
      simp [show ¬ i < n by omega]
    have hagree : ∀ i, i < n → (fun i => if i < n then x i else false) i = x i :=
      fun i hi => by simp [hi]
    have hval : value c (fun i => if i < n then x i else false) Y = β := by
      rw [affine_below hwf n hfirst hYg hx'n, dot_congr _ _ _ n hagree, hx, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    have h := hper _ hval
    have hm1 : MOD 3 r n (fun i => if i < n then x i else false) = MOD 3 r n x := by
      unfold MOD
      rw [popcountBelow_congr n _ x hagree]
    have hm2 : MOD 3 r n (flipBelow n v (fun i => if i < n then x i else false)) =
        MOD 3 r n (flipBelow n v x) := by
      unfold MOD
      rw [popcountBelow_congr n _ (flipBelow n v x) (fun i hi => by simp [flipBelow, hi])]
    rw [← hm1, ← hm2]
    exact h
  obtain ⟨_, hcase⟩ := KnuthHyperplane.hyperplane_shift hn hδ hLY hnz hYv hhyp
  refine ⟨v, hZv, ?_⟩
  rcases hcase with ⟨a, b, ha, hb, hab, hL, hv, _⟩ | ⟨a, ha, hL, hv, _⟩
  · exact Or.inl ⟨a, b, ⟨ha, hb, hab, hL⟩, ⟨ha, hb, hab, hv⟩⟩
  · exact Or.inr ⟨a, ⟨ha, hL⟩, hv⟩

theorem single_pair_config {n : Nat} {LZ : Nat → Bool} {p s t : Nat} (hZ : Pair n LZ s t)
    (hx : xor (!decide (s = p)) (!decide (t = p)) = true) : ∃ d, Pair n LZ p d := by
  by_cases h1 : s = p
  · subst h1
    exact ⟨t, hZ⟩
  · by_cases h2 : t = p
    · subst h2
      exact ⟨s, hZ.swap⟩
    · simp [h1, h2] at hx

theorem pair_pair_config {n : Nat} {LY LZ : Nat → Bool} {p q s t : Nat} (hY : Pair n LY p q)
    (hZ : Pair n LZ s t)
    (hx : xor (decide (s = p) || decide (s = q)) (decide (t = p) || decide (t = q)) = true) :
    ∃ a b d, a ≠ d ∧ Pair n LY a b ∧ Pair n LZ b d := by
  have hpq := hY.2.2.1
  have hst := hZ.2.2.1
  by_cases h1 : s = p
  · subst h1
    have h3 : t ≠ s := fun h => hst h.symm
    have h4 : t ≠ q := by
      intro h4
      subst h4
      simp [h3] at hx
    exact ⟨q, s, t, fun h => h4 h.symm, hY.swap, hZ⟩
  · by_cases h2 : s = q
    · subst h2
      have h4 : t ≠ p := by
        intro h4
        subst h4
        simp [h1] at hx
      exact ⟨p, s, t, fun h => h4 h.symm, hY, hZ⟩
    · by_cases h3 : t = p
      · subst h3
        exact ⟨q, t, s, fun h => h2 h.symm, hY.swap, hZ.swap⟩
      · by_cases h4 : t = q
        · subst h4
          exact ⟨p, t, s, fun h => h1 h.symm, hY, hZ.swap⟩
        · simp [h1, h2, h3, h4] at hx

theorem first_and_config (n r : Nat) (hn : 6 ≤ n) (hδ : (n + r) % 3 ≠ 0) {c : Circuit}
    (hwf : WFFrom 0 c) (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    {ports : List Wire} (hsize : ports.length = n) (hnd : ports.Nodup)
    (hcover : Covers c ports) (hports : ∀ w ∈ ports, IsPort c w) (hA : Acount c + 1 ≤ n)
    {g : Nat} (hg : IsAnd c g) (hfirst : ∀ j, j < g → ¬ IsAnd c j)
    (hYp : IsPort c (c.getD g GATE_DEFAULT).lhs) (hZp : IsPort c (c.getD g GATE_DEFAULT).rhs) :
    (∃ a d, a ≠ d ∧ Single n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).lhs) a ∧
        Single n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).rhs) d) ∨
      (∃ a d, Single n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).lhs) a ∧
        Pair n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).rhs) a d) ∨
      (∃ a d, Pair n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).lhs) a d ∧
        Single n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).rhs) a) ∨
      (∃ a b d, a ≠ d ∧ Pair n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).lhs) a b ∧
        Pair n (wireMask (runMask [] c) (c.getD g GATE_DEFAULT).rhs) b d) := by
  obtain ⟨hgl, a, b, cc, hf⟩ := hg
  have hgA : IsAnd c g := ⟨hgl, a, b, cc, hf⟩
  have hmem := getD_mem c GATE_DEFAULT g hgl
  have hY := hcover _ hmem a b cc hf _ (Or.inl rfl) hYp
  have hZ := hcover _ hmem a b cc hf _ (Or.inr rfl) hZp
  have href := refOk hwf hgl
  have huniq : ∀ P ∈ ports, ∀ s1 s2 : Nat × Bool, IsAnd c s1.1 → IsAnd c s2.1 →
      slotWire c s1 = P → slotWire c s2 = P → s1 = s2 :=
    fun P hP s1 s2 h1 h2 hw1 hw2 =>
      port_slot_unique n r (by omega) hδ hwf hpos hcomp hsize hnd hcover hports hA hP h1 h2
        hw1 hw2
  have hYZ : (c.getD g GATE_DEFAULT).lhs ≠ (c.getD g GATE_DEFAULT).rhs := by
    intro heq
    have h := huniq _ hY (g, false) (g, true) hgA hgA rfl heq.symm
    simp at h
  have hZonly : ∀ s : Nat × Bool, IsAnd c s.1 → slotWire c s = (c.getD g GATE_DEFAULT).rhs →
      s.1 = g := by
    intro s hs hsw
    rw [huniq _ hZ s (g, true) hs hgA hsw rfl]
  have hYonly : ∀ s : Nat × Bool, IsAnd c s.1 → slotWire c s = (c.getD g GATE_DEFAULT).lhs →
      s.1 = g := by
    intro s hs hsw
    rw [huniq _ hY s (g, false) hs hgA hsw rfl]
  obtain ⟨v, hZv, hcY⟩ := first_and_hyperplane n r hn hδ hwf hpos hcomp (by omega) hcover
    hfirst hY hZ hYZ href.1 (and_blocks_lhs hwf hgl hf) hZonly
  obtain ⟨v', hYv', hcZ⟩ := first_and_hyperplane n r hn hδ hwf hpos hcomp (by omega) hcover
    hfirst hZ hY hYZ.symm href.2 (and_blocks_rhs hwf hgl hf) hYonly
  rcases hcY with ⟨p, q, hPY, hPv⟩ | ⟨p, hSY, hSv⟩
  · rcases hcZ with ⟨s, t, hPZ, _⟩ | ⟨s, hSZ, hSv'⟩
    · rw [dot_pair_of hPZ v, hPv.2.2.2 s hPZ.1, hPv.2.2.2 t hPZ.2.1] at hZv
      exact Or.inr (Or.inr (Or.inr (pair_pair_config hPY hPZ hZv)))
    · rw [dot_pair_of hPY v', hSv' p hPY.1, hSv' q hPY.2.1] at hYv'
      obtain ⟨d, hd⟩ := single_pair_config hPY hYv'
      exact Or.inr (Or.inr (Or.inl ⟨s, d, hd, hSZ⟩))
  · rcases hcZ with ⟨s, t, hPZ, _⟩ | ⟨s, hSZ, _⟩
    · rw [dot_pair_of hPZ v, hSv s hPZ.1, hSv t hPZ.2.1] at hZv
      obtain ⟨d, hd⟩ := single_pair_config hPZ hZv
      exact Or.inr (Or.inl ⟨p, d, hSY, hd⟩)
    · rw [dot_single_of hSZ v, hSv s hSZ.1] at hZv
      refine Or.inl ⟨p, s, fun h => ?_, hSY, hSZ⟩
      subst h
      simp at hZv

end KnuthTightPorts
