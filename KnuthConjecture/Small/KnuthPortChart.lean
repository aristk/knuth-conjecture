import KnuthConjecture.Small.KnuthDeg4

set_option autoImplicit false
namespace KnuthPortChart
open KnuthShift KnuthDeg4 KnuthCofactorParity KnuthMenuLemmas L4GraphReducedMinimal

abbrev Point := Nat → Bool

def OnCube (n : Nat) (x : Point) : Prop := ∀ i, n ≤ i → x i = false

def value (c : Circuit) (x : Point) (w : Wire) : Bool :=
  getWire x (runCircuitAux x [] c) w

def Covers (c : Circuit) (ports : List Wire) : Prop :=
  ∀ gd ∈ c, ∀ a b cc : Bool, gd.fn = .andLike a b cc →
    ∀ w, (gd.lhs = w ∨ gd.rhs = w) → IsPort c w → w ∈ ports

def RawKernelTrivial (n : Nat) (c : Circuit) (ports : List Wire) : Prop :=
  ∀ v : Point, OnCube n v →
    (∀ w ∈ ports, dot n (wireMask (runMask [] c) w) v = false) →
    ∀ i, i < n → v i = false

def portMap (c : Circuit) (ports : List Wire) (x : Point) : Point :=
  fun i => (ports.map (value c x)).getD i false

/-- Equal port values determine every actual AND, in physical order. -/
theorem and_values_eq {c : Circuit} (hwf : WFFrom 0 c) (ports : List Wire)
    (hcover : Covers c ports) (x y : Point)
    (hports : ∀ w ∈ ports, value c x w = value c y w) :
    ∀ k, k < c.length → ∀ a b cc : Bool,
      (c.getD k GATE_DEFAULT).fn = .andLike a b cc →
      value c x (.gate k) = value c y (.gate k) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk a b cc hfn
    have hmem : c.getD k GATE_DEFAULT ∈ c :=
      getD_mem c GATE_DEFAULT k hk
    have hw : ∀ w, wireRefOk k w →
        ((c.getD k GATE_DEFAULT).lhs = w ∨ (c.getD k GATE_DEFAULT).rhs = w) →
        value c x w = value c y w := by
      intro w hwref harg
      cases w with
      | inp i => exact hports _ (hcover _ hmem a b cc hfn _ harg (Or.inl ⟨i, rfl⟩))
      | const bit => rfl
      | gate j =>
          have hj : j < k := hwref
          cases hf : (c.getD j GATE_DEFAULT).fn with
          | andLike u v s => exact ih j hj (by omega) u v s hf
          | xorLike s =>
              exact hports _ (hcover _ hmem a b cc hfn _ harg
                (Or.inr ⟨j, s, by omega, rfl, hf⟩))
    have href := refOk hwf hk
    change (runCircuitAux x [] c).getD k false = (runCircuitAux y [] c).getD k false
    rw [val_gate hwf hk x, val_gate hwf hk y]
    change evalGate _ (value c x _) (value c x _) =
      evalGate _ (value c y _) (value c y _)
    rw [hw _ href.1 (Or.inl rfl), hw _ href.2 (Or.inr rfl)]

/-- With equal AND outputs, every wire difference is its raw linear form. -/
theorem wire_difference {c : Circuit} (hwf : WFFrom 0 c) (n : Nat) (x y : Point)
    (hsupp : OnCube n (fun i => xor (x i) (y i)))
    (hand : ∀ k, k < c.length → ∀ a b cc : Bool,
      (c.getD k GATE_DEFAULT).fn = .andLike a b cc →
      value c x (.gate k) = value c y (.gate k)) :
    ∀ w, xor (value c x w) (value c y w) =
      dot n (wireMask (runMask [] c) w) (fun i => xor (x i) (y i)) := by
  have hgate : ∀ k, k < c.length →
      xor (value c x (.gate k)) (value c y (.gate k)) =
        dot n ((runMask [] c).getD k (fun _ => false)) (fun i => xor (x i) (y i)) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk
      have hw : ∀ w, wireRefOk k w →
          xor (value c x w) (value c y w) =
            dot n (wireMask (runMask [] c) w) (fun i => xor (x i) (y i)) := by
        intro w hwref
        cases w with
        | inp i => exact (dot_single n i _ hsupp).symm
        | const bit => simp [value, getWire, wireMask, dot_zero_coeff]
        | gate j =>
            have hj : j < k := hwref
            exact ih j hj (by omega)
      cases hf : (c.getD k GATE_DEFAULT).fn with
      | andLike a b cc =>
          rw [hand k hk a b cc hf, Bool.xor_self,
            runMask_getD_and c [] k a b cc hf hk]
          exact (dot_zero_coeff _ _ n (fun _ _ => rfl)).symm
      | xorLike s =>
          have href := refOk hwf hk
          have hm := runMask_getD_gate c [] hwf k hk
          simp only [List.nil_append] at hm
          rw [hm]
          simp only [gateMask, hf, fnMask, dot_xor]
          rw [← hw _ href.1, ← hw _ href.2]
          change xor ((runCircuitAux x [] c).getD k false)
            ((runCircuitAux y [] c).getD k false) = _
          rw [val_gate hwf hk x, val_gate hwf hk y]
          simp only [hf, evalGate]
          have hxor (xl xr yl yr bit : Bool) :
              xor (xor (xor xl xr) bit) (xor (xor yl yr) bit) =
                xor (xor xl yl) (xor xr yr) := by
            cases xl <;> cases xr <;> cases yl <;> cases yr <;> cases bit <;> rfl
          exact hxor _ _ _ _ s
  intro w
  cases w with
  | inp i => exact (dot_single n i _ hsupp).symm
  | const bit => simp [value, getWire, wireMask, dot_zero_coeff]
  | gate k =>
      by_cases hk : k < c.length
      · exact hgate k hk
      · have hrun (z : Point) : (runCircuitAux z [] c).getD k false = false := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [runCircuitAux_length]; omega)]
          rfl
        have hmask : (runMask [] c).getD k (fun _ => false) = (fun _ => false) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [runMask_length]; omega)]
          rfl
        change xor ((runCircuitAux x [] c).getD k false)
          ((runCircuitAux y [] c).getD k false) = _
        rw [hrun, hrun, show wireMask (runMask [] c) (.gate k) = (fun _ => false) from hmask]
        exact (dot_zero_coeff _ _ n (fun _ _ => rfl)).symm

/-- Collisions of actual ports are also collisions of their raw forms. -/
theorem ports_equal_raw_orth {c : Circuit} (hwf : WFFrom 0 c) (n : Nat)
    (ports : List Wire) (hcover : Covers c ports) (x y : Point)
    (hx : OnCube n x) (hy : OnCube n y)
    (hports : ∀ w ∈ ports, value c x w = value c y w) :
    ∀ w ∈ ports, dot n (wireMask (runMask [] c) w) (fun i => xor (x i) (y i)) = false := by
  have hsupp : OnCube n (fun i => xor (x i) (y i)) := by
    intro i hi
    change xor (x i) (y i) = false
    rw [hx i hi, hy i hi]
    rfl
  intro w hw
  rw [← wire_difference hwf n x y hsupp (and_values_eq hwf ports hcover x y hports) w,
    hports w hw, Bool.xor_self]

theorem portMap_at (c : Circuit) (ports : List Wire) (x : Point)
    (i : Nat) (hi : i < ports.length) :
    portMap c ports x i = value c x ports[i] := by
  simp [portMap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem portMap_supported (c : Circuit) (ports : List Wire) (x : Point) :
    OnCube ports.length (portMap c ports x) := by
  intro i hi
  simp [portMap, List.getD_eq_getElem?_getD, hi]

/-- Full raw rank makes the physical port map injective on the input cube. -/
theorem portMap_injective (n : Nat) (c : Circuit) (hwf : WFFrom 0 c)
    (ports : List Wire) (hcover : Covers c ports) (hkernel : RawKernelTrivial n c ports)
    (x y : Point) (hx : OnCube n x) (hy : OnCube n y)
    (heq : portMap c ports x = portMap c ports y) : x = y := by
  have hports : ∀ w ∈ ports, value c x w = value c y w := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hw
    have h := congrFun heq i
    rw [portMap_at c ports x i hi, portMap_at c ports y i hi, hwi] at h
    exact h
  have hsupp : OnCube n (fun i => xor (x i) (y i)) := by
    intro i hi
    change xor (x i) (y i) = false
    rw [hx i hi, hy i hi]
    rfl
  have hz := hkernel _ hsupp (ports_equal_raw_orth hwf n ports hcover x y hx hy hports)
  funext i
  by_cases hi : i < n
  · have h := hz i hi
    cases hxi : x i <;> cases hyi : y i <;> simp_all
  · rw [hx i (by omega), hy i (by omega)]

/-- The certified noncritical MOD shift obstruction supplies the raw kernel. -/
theorem MOD3_raw_kernel (n r : Nat) (hn : 2 ≤ n) (hdelta : (n + r) % 3 ≠ 0)
    (c : Circuit) (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    (ports : List Wire) (hcover : Covers c ports) : RawKernelTrivial n c ports := by
  intro v hsupp horth i hi
  cases hv : v i with
  | false => rfl
  | true =>
      exact (shift_obstruction n r hn hdelta c hwf hpos hcomp v ⟨i, hi, hv⟩ hsupp
        (andBlind_of_orth n c v hsupp (fun gd hgd a b cc hfn w hw hp =>
          horth w (hcover gd hgd a b cc hfn w hw hp)))).elim

def cube : Nat → List Point
  | 0 => [fun _ => false]
  | n + 1 => (cube n).map (fun x => updAt x n false) ++
      (cube n).map (fun x => updAt x n true)

theorem mem_cube (n : Nat) (x : Point) : x ∈ cube n ↔ OnCube n x := by
  induction n generalizing x with
  | zero =>
      constructor
      · intro hx
        have heq : x = (fun _ => false) := List.mem_singleton.mp hx
        rw [heq]
        intro i _
        rfl
      · intro hx
        have heq : x = (fun _ => false) := funext (fun i => hx i (by omega))
        exact List.mem_singleton.mpr heq
  | succ n ih =>
      constructor
      · intro hx
        rcases List.mem_append.mp hx with hx | hx <;>
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        · intro i hi
          have hne : i ≠ n := by omega
          simp [updAt, hne, (ih y).mp hy i (by omega)]
        · intro i hi
          have hne : i ≠ n := by omega
          simp [updAt, hne, (ih y).mp hy i (by omega)]
      · intro hx
        let low : Point := updAt x n false
        have hlow : OnCube n low := by
          intro i hi
          by_cases he : i = n
          · subst i
            simp [low, updAt]
          · simp [low, updAt, he, hx i (by omega)]
        have hrestore (b : Bool) (hb : x n = b) : updAt low n b = x := by
          funext i
          by_cases he : i = n
          · subst i
            simp [updAt, hb]
          · simp [updAt, low, he]
        cases hb : x n with
        | false =>
            exact List.mem_append_left _ (List.mem_map.mpr
              ⟨low, (ih low).mpr hlow, hrestore false hb⟩)
        | true =>
            exact List.mem_append_right _ (List.mem_map.mpr
              ⟨low, (ih low).mpr hlow, hrestore true hb⟩)

theorem update_injective (n : Nat) (b : Bool) (x y : Point)
    (hx : OnCube n x) (hy : OnCube n y) (heq : updAt x n b = updAt y n b) : x = y := by
  funext i
  by_cases hi : i = n
  · subst i
    rw [hx n (by omega), hy n (by omega)]
  · have h := congrFun heq i
    simpa only [updAt, ite_eq_right hi] using h

theorem nodup_map_on {α β : Type} (xs : List α) (hnd : xs.Nodup) (f : α → β)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem
    (fun hx hy hne heq => hne (hinj _ hx _ hy heq)) hnd

theorem cube_nodup (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
      apply List.nodup_append.mpr
      refine ⟨?_, ?_, ?_⟩
      · exact nodup_map_on (cube n) ih (fun x => updAt x n false)
          (fun x hx y hy heq => update_injective n false x y
            ((mem_cube n x).mp hx) ((mem_cube n y).mp hy) heq)
      · exact nodup_map_on (cube n) ih (fun x => updAt x n true)
          (fun x hx y hy heq => update_injective n true x y
            ((mem_cube n x).mp hx) ((mem_cube n y).mp hy) heq)
      · intro x hx y hy heq
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hx
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hy
        have h := congrFun (hu.trans (heq.trans hv.symm)) n
        simp [updAt] at h

/-- A self-injection of a complete finite list merely permutes it. -/
theorem perm_of_injective_on {α : Type} (xs : List α) (hnd : xs.Nodup) (f : α → α)
    (hclosed : ∀ x ∈ xs, f x ∈ xs)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Perm xs := by
  classical
  have hmnd := nodup_map_on xs hnd f hinj
  have hsub : xs.map f ⊆ xs := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hclosed x hx
  have hback : ∀ y ∈ xs, y ∈ xs.map f := by
    intro y hy
    apply Classical.byContradiction
    intro hnot
    have hsub' : xs.map f ⊆ xs.erase y := by
      intro z hz
      have hne : z ≠ y := by
        intro heq
        exact hnot (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub hz)
    have hlen := L4R9ListCore.nodup_subset_length_le (xs.map f) (xs.erase y) hmnd hsub'
    rw [List.length_map, List.length_erase_of_mem hy] at hlen
    have hpos : 0 < xs.length := List.length_pos_of_mem hy
    omega
  apply List.perm_iff_count.mpr
  intro a
  rw [hmnd.count, hnd.count]
  have hmem : a ∈ xs.map f ↔ a ∈ xs := ⟨fun h => hsub h, hback a⟩
  simp only [hmem]

/-- The actual independent port interface is a permutation of the n-cube. -/
theorem portMap_perm (n : Nat) (c : Circuit) (hwf : WFFrom 0 c)
    (ports : List Wire) (hsize : ports.length = n) (hcover : Covers c ports)
    (hkernel : RawKernelTrivial n c ports) :
    ((cube n).map (portMap c ports)).Perm (cube n) := by
  apply perm_of_injective_on (cube n) (cube_nodup n)
  · intro x _
    apply (mem_cube n _).mpr
    rw [← hsize]
    exact portMap_supported c ports x
  · intro x hx y hy heq
    exact portMap_injective n c hwf ports hcover hkernel x y
      ((mem_cube n x).mp hx) ((mem_cube n y).mp hy) heq

theorem xor_fold_append (xs ys : List Bool) :
    (xs ++ ys).foldr xor false = xor (xs.foldr xor false) (ys.foldr xor false) := by
  induction xs with
  | nil => simp
  | cons b xs ih => simp only [List.cons_append, List.foldr_cons, ih, Bool.xor_assoc]

/-- The full ANF coefficient is the parity of the symbolic cube fold. -/
theorem cube_parity (n : Nat) (f : Point → Bool) :
    ((cube n).map f).foldr xor false = topCoeff f n := by
  induction n generalizing f with
  | zero => simp [cube, topCoeff]
  | succ n ih =>
      simp only [cube, List.map_append, List.map_map, xor_fold_append]
      rw [ih, ih]
      exact Bool.xor_comm _ _

theorem topCoeff_of_cube_perm (n : Nat) (phi : Point → Point)
    (hperm : ((cube n).map phi).Perm (cube n)) (f : Point → Bool) :
    topCoeff (fun x => f (phi x)) n = topCoeff f n := by
  have h := (hperm.map f).foldr_eq' (fun a _ b _ z => by
    change xor b (xor a z) = xor a (xor b z)
    cases a <;> cases b <;> cases z <;> rfl) false
  simp only [List.map_map, cube_parity] at h
  exact h

theorem port_topCoeff (n : Nat) (c : Circuit) (hwf : WFFrom 0 c)
    (ports : List Wire) (hsize : ports.length = n) (hcover : Covers c ports)
    (hkernel : RawKernelTrivial n c ports) (f : Point → Bool) :
    topCoeff (fun x => f (portMap c ports x)) n = topCoeff f n :=
  topCoeff_of_cube_perm n _ (portMap_perm n c hwf ports hsize hcover hkernel) f

/-- Odd cube parity makes every coordinate essential. -/
theorem odd_essential (n : Nat) (f : Point → Bool) (hodd : topCoeff f n = true)
    (i : Nat) (hi : i < n) : ∃ x, f (updAt x i false) ≠ f (updAt x i true) := by
  apply Classical.byContradiction
  intro hnot
  have hcofactor : ∀ x, f (updAt x i false) = f (updAt x i true) := by
    intro x
    apply Classical.byContradiction
    intro hne
    exact hnot ⟨x, hne⟩
  have hself (x : Point) : updAt x i (x i) = x := by
    funext j
    by_cases hj : j = i <;> simp [updAt, hj]
  have hreset (x : Point) : f x = f (updAt x i false) := by
    have h : f (updAt x i (x i)) = f (updAt x i false) := by
      cases hx : x i with
      | false => rfl
      | true => exact (hcofactor x).symm
    rwa [hself] at h
  let v : Point := fun j => decide (j = i)
  have hshift : ∀ x, f (flipBelow n v x) = xor (f x) false := by
    intro x
    rw [Bool.xor_false, hreset (flipBelow n v x), hreset x]
    apply congrArg f
    funext j
    by_cases hj : j = i
    · simp [updAt, hj]
    · simp [updAt, hj, flipBelow, v]
  have hz := topCoeff_of_shift n f v false ⟨i, hi, by simp [v]⟩ hshift
  rw [hodd] at hz
  simp at hz

theorem topCoeff_input (n : Nat) (hn : 2 ≤ n) (i : Nat) :
    topCoeff (fun x => x i) n = false := by
  obtain ⟨j, hj, hji⟩ : ∃ j, j < n ∧ j ≠ i := by
    by_cases hi : i = 0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, Ne.symm hi⟩
  let v : Point := fun k => decide (k = j)
  have hshift : ∀ x : Point, flipBelow n v x i = xor (x i) false := by
    intro x
    simp [flipBelow, v, Ne.symm hji]
  have h := topCoeff_of_shift n (fun x => x i) v false ⟨j, hj, by simp [v]⟩ hshift
  simpa only [Bool.and_false] using h

/-- XOR gates cannot create odd full parity from even ANDs and affine inputs. -/
theorem output_even_of_ands_even (n : Nat) (hn : 2 ≤ n) (c : Circuit)
    (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hand : ∀ k, k < c.length → ∀ a b cc : Bool,
      (c.getD k GATE_DEFAULT).fn = .andLike a b cc →
      topCoeff (fun x => value c x (.gate k)) n = false) :
    topCoeff (circuitOutput c) n = false := by
  have hgate : ∀ k, k < c.length → topCoeff (fun x => value c x (.gate k)) n = false := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
        intro hk
        have hw : ∀ w, wireRefOk k w → topCoeff (fun x => value c x w) n = false := by
          intro w href
          cases w with
          | inp i => exact topCoeff_input n hn i
          | const b => exact topCoeff_const n (by omega) b
          | gate j =>
              have hj : j < k := href
              exact ih j hj (by omega)
        cases hf : (c.getD k GATE_DEFAULT).fn with
        | andLike a b cc => exact hand k hk a b cc hf
        | xorLike s =>
            have heq : (fun x => value c x (.gate k)) =
                (fun x => xor (xor (value c x (c.getD k GATE_DEFAULT).lhs)
                  (value c x (c.getD k GATE_DEFAULT).rhs)) s) := by
              funext x
              change (runCircuitAux x [] c).getD k false = _
              rw [val_gate hwf hk x]
              simp only [hf, evalGate, value]
            rw [heq, topCoeff_xor, topCoeff_xor,
              hw _ (refOk hwf hk).1, hw _ (refOk hwf hk).2,
              topCoeff_const n (by omega) s]
            rfl
  have heq : circuitOutput c = (fun x => value c x (.gate (c.length - 1))) := by
    funext x
    exact output_eq_getD_last c x hpos
  rw [heq]
  exact hgate _ (by omega)

theorem odd_and_exists (n : Nat) (hn : 2 ≤ n) (c : Circuit)
    (hwf : WFFrom 0 c) (hpos : 0 < c.length)
    (hodd : topCoeff (circuitOutput c) n = true) :
    ∃ k, k < c.length ∧ ∃ a b cc : Bool,
      (c.getD k GATE_DEFAULT).fn = .andLike a b cc ∧
      topCoeff (fun x => value c x (.gate k)) n = true := by
  apply Classical.byContradiction
  intro hnot
  have heven := output_even_of_ands_even n hn c hwf hpos (by
    intro k hk a b cc hfn
    cases h : topCoeff (fun x => value c x (.gate k)) n with
    | false => rfl
    | true => exact (hnot ⟨k, hk, a, b, cc, hfn, h⟩).elim)
  rw [hodd] at heven
  cases heven

def portWire (ports : List Wire) (w : Wire) : Wire :=
  if w ∈ ports then .inp (ports.idxOf w) else w

/-- XOR gates outside the interface become unused zero placeholders. -/
def portGate (ports : List Wire) (gd : GateDef) : GateDef :=
  match gd.fn with
  | .andLike a b cc =>
      { fn := .andLike a b cc, lhs := portWire ports gd.lhs, rhs := portWire ports gd.rhs }
  | .xorLike _ => { fn := .xorLike false, lhs := .const false, rhs := .const false }

def portCircuit (ports : List Wire) (c : Circuit) : Circuit := c.map (portGate ports)

theorem portWire_refOk (ports : List Wire) (off : Nat) (w : Wire)
    (hw : wireRefOk off w) : wireRefOk off (portWire ports w) := by
  by_cases h : w ∈ ports
  · simp only [portWire, ite_eq_left h, wireRefOk]
  · simpa only [portWire, ite_eq_right h] using hw

theorem portCircuit_wf (ports : List Wire) :
    ∀ (c : Circuit) (off : Nat), WFFrom off c → WFFrom off (portCircuit ports c)
  | [], _, _ => trivial
  | gd :: rest, off, hwf => by
      obtain ⟨hl, hr, hrest⟩ := hwf
      have ih := portCircuit_wf ports rest (off + 1) hrest
      cases hf : gd.fn with
      | andLike a b cc =>
          change wireRefOk off (portGate ports gd).lhs ∧
            wireRefOk off (portGate ports gd).rhs ∧ WFFrom (off + 1) (portCircuit ports rest)
          simp only [portGate, hf]
          exact ⟨portWire_refOk ports off gd.lhs hl,
            portWire_refOk ports off gd.rhs hr, ih⟩
      | xorLike s =>
          change wireRefOk off (portGate ports gd).lhs ∧
            wireRefOk off (portGate ports gd).rhs ∧ WFFrom (off + 1) (portCircuit ports rest)
          simp only [portGate, hf, wireRefOk]
          exact ⟨trivial, trivial, ih⟩

theorem portCircuit_getD (ports : List Wire) (c : Circuit) (k : Nat) (hk : k < c.length) :
    (portCircuit ports c).getD k GATE_DEFAULT = portGate ports (c.getD k GATE_DEFAULT) := by
  simp [portCircuit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem portMap_index (c : Circuit) (ports : List Wire) (x : Point)
    (w : Wire) (hw : w ∈ ports) : portMap c ports x (ports.idxOf w) = value c x w := by
  have hi := List.idxOf_lt_length_of_mem hw
  have he : ports[ports.idxOf w] = w := by
    have h := List.findIdx_getElem (p := fun z : Wire => z == w) (xs := ports) (w := hi)
    exact beq_iff_eq.mp h
  rw [portMap_at c ports x _ hi, he]

/-- Every actual AND has the same value in the independent-port circuit. -/
theorem portCircuit_and_value (c : Circuit) (hwf : WFFrom 0 c) (ports : List Wire)
    (hcover : Covers c ports) (x : Point) :
    ∀ k, k < c.length → ∀ a b cc : Bool,
      (c.getD k GATE_DEFAULT).fn = .andLike a b cc →
      value (portCircuit ports c) (portMap c ports x) (.gate k) = value c x (.gate k) := by
  have hqwf := portCircuit_wf ports c 0 hwf
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro hk a b cc hf
      have hkq : k < (portCircuit ports c).length := by simpa [portCircuit] using hk
      have hmem : c.getD k GATE_DEFAULT ∈ c := getD_mem c GATE_DEFAULT k hk
      have hw : ∀ w, wireRefOk k w →
          ((c.getD k GATE_DEFAULT).lhs = w ∨ (c.getD k GATE_DEFAULT).rhs = w) →
          value (portCircuit ports c) (portMap c ports x) (portWire ports w) = value c x w := by
        intro w href harg
        by_cases hp : w ∈ ports
        · simp only [portWire, ite_eq_left hp, value, getWire]
          exact portMap_index c ports x w hp
        · simp only [portWire, ite_eq_right hp]
          cases w with
          | const bit => rfl
          | inp i =>
              exact (hp (hcover _ hmem a b cc hf _ harg (Or.inl ⟨i, rfl⟩))).elim
          | gate j =>
              have hj : j < k := href
              cases hjf : (c.getD j GATE_DEFAULT).fn with
              | andLike u v s => exact ih j hj (by omega) u v s hjf
              | xorLike s =>
                  exact (hp (hcover _ hmem a b cc hf _ harg
                    (Or.inr ⟨j, s, by omega, rfl, hjf⟩))).elim
      have href := refOk hwf hk
      change (runCircuitAux (portMap c ports x) [] (portCircuit ports c)).getD k false =
        (runCircuitAux x [] c).getD k false
      rw [val_gate hqwf hkq, val_gate hwf hk, portCircuit_getD ports c k hk]
      simp only [portGate, hf]
      change evalGate _ (value (portCircuit ports c) (portMap c ports x) (portWire ports _))
        (value (portCircuit ports c) (portMap c ports x) (portWire ports _)) =
          evalGate _ (value c x _) (value c x _)
      rw [hw _ href.1 (Or.inl rfl), hw _ href.2 (Or.inr rfl)]

/-- Parity transport applies separately to every AND, whatever the output kind. -/
theorem portCircuit_and_topCoeff (n : Nat) (c : Circuit) (hwf : WFFrom 0 c)
    (ports : List Wire) (hsize : ports.length = n) (hcover : Covers c ports)
    (hkernel : RawKernelTrivial n c ports) (k : Nat) (hk : k < c.length)
    (a b cc : Bool) (hfn : (c.getD k GATE_DEFAULT).fn = .andLike a b cc) :
    topCoeff (fun y => value (portCircuit ports c) y (.gate k)) n =
      topCoeff (fun x => value c x (.gate k)) n := by
  have h := port_topCoeff n c hwf ports hsize hcover hkernel
    (fun y => value (portCircuit ports c) y (.gate k))
  have heq : (fun x => value (portCircuit ports c) (portMap c ports x) (.gate k)) =
      (fun x => value c x (.gate k)) :=
    funext (fun x => portCircuit_and_value c hwf ports hcover x k hk a b cc hfn)
  rw [heq] at h
  exact h.symm

/-- The port-normal-form seed for either output kind, uniformly in n.
No AND-count, fanout, clean-port or root-return hypothesis is needed. -/
theorem MOD3_port_normal_form_seed (n r : Nat) (hn : 2 ≤ n)
    (hdelta : (n + r) % 3 ≠ 0) (c : Circuit) (hwf : WFFrom 0 c)
    (hpos : 0 < c.length) (hcomp : ∀ x, circuitOutput c x = MOD 3 r n x)
    (ports : List Wire) (hsize : ports.length = n) (hcover : Covers c ports) :
    ∃ k, k < c.length ∧ ∃ a b cc : Bool,
      (c.getD k GATE_DEFAULT).fn = .andLike a b cc ∧
      topCoeff (fun y => value (portCircuit ports c) y (.gate k)) n = true ∧
      ∀ i, i < n → ∃ y,
        value (portCircuit ports c) (updAt y i false) (.gate k) ≠
          value (portCircuit ports c) (updAt y i true) (.gate k) := by
  have hodd : topCoeff (circuitOutput c) n = true := by
    rw [show circuitOutput c = MOD 3 r n from funext hcomp]
    have h := TR_residue n (by omega) r
    change topCoeff (MOD 3 r n) n = decide ((n + r) % 3 ≠ 0) at h
    rw [h, decide_eq_true hdelta]
  obtain ⟨k, hk, a, b, cc, hfn, hkodd⟩ := odd_and_exists n hn c hwf hpos hodd
  have hqodd : topCoeff (fun y => value (portCircuit ports c) y (.gate k)) n = true := by
    rw [portCircuit_and_topCoeff n c hwf ports hsize hcover
      (MOD3_raw_kernel n r hn hdelta c hwf hpos hcomp ports hcover) k hk a b cc hfn]
    exact hkodd
  exact ⟨k, hk, a, b, cc, hfn, hqodd, fun i hi => odd_essential n _ hqodd i hi⟩

end KnuthPortChart
