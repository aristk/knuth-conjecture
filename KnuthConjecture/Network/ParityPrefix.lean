import KnuthConjecture.Network.Compile
import KnuthConjecture.Network.CycleBound

set_option autoImplicit false

/-! # Replacing a linear system by a prefix of XOR gates

For p nonconstant input positions, compute all nonempty subset sums. The p singleton
sums are already available, so this takes 2^p - 1 - p gates. The inverse
of the linear system expresses each auxiliary as one of these sums up to
phase, or as a constant. Repeated positions are harmless.
-/

namespace KnuthNet

open KnuthMatrix

namespace ParityPrefix

variable {c : Circuit} {u t : Sig} {v : Values} {e : Bits → Bits} {I J R : Row}

def Available (c : Circuit) (u : Sig) : Prop :=
  ∃ w, wireRefOk c.length w ∧ Same (fun _ => True) (loaded c w) u

private def add (u t : Sig) : Sig := fun x => xor (u x) (t x)

private theorem add_gate (hc : WFFrom 0 c) (hu : Available c u) (ht : Available c t) :
    ∃ d : Circuit, WFFrom 0 d ∧ d.length = c.length + 1 ∧
      (∀ s, Available c s → Available d s) ∧ Available d (add u t) := by
  obtain ⟨l, hl, el⟩ := hu
  obtain ⟨r, hr, er⟩ := ht
  let g : GateDef := ⟨.xorLike false, l, r⟩
  refine ⟨c ++ [g], WFFrom_append_singleton _ _ _ hc (by simpa [g] using hl)
    (by simpa [g] using hr), by simp, ?_, .gate c.length, by simp [wireRefOk], ?_⟩
  · rintro s ⟨w, hw, ew⟩
    exact ⟨w, (loaded.append hw g).1, (loaded.append hw g).2.symm ▸ ew⟩
  apply Same.trans _ (el.xor er)
  apply Same.of_eq
  intro x _
  rw [(loaded.last c g x).2, (loaded.last c g x).1]
  simp [g, evalGate]

private theorem extend (hc : WFFrom 0 c) (hu : Available c u) (L : List Sig)
    (hl : ∀ t ∈ L, Available c t) :
    ∃ d : Circuit, WFFrom 0 d ∧ d.length = c.length + L.length ∧
      (∀ s, Available c s → Available d s) ∧ ∀ t ∈ L, Available d (add u t) := by
  induction L with
  | nil => exact ⟨c, hc, rfl, fun _ h => h, by simp⟩
  | cons t L ih =>
    obtain ⟨d, hd, he, keep, gen⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    obtain ⟨k, hk, hklen, next, top⟩ := add_gate hd (keep _ hu) (keep _ (hl t List.mem_cons_self))
    refine ⟨k, hk, by simp [hklen, he, Nat.add_assoc], fun _ h => next _ (keep _ h), ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact top
    exact next _ (gen s hs)

private def sums (v : Values) (e : Bits → Bits) : Row → List Sig
  | [] => []
  | i :: I =>
    let L := sums v e I
    let u := wire v i ∘ e
    u :: (L ++ L.map (add u))

private theorem size (v : Values) (e : Bits → Bits) (I : Row) :
    (sums v e I).length + 1 = 2 ^ I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [sums, List.length_cons, List.length_append, List.length_map, Nat.pow_succ]
    omega

private theorem covers (hp : R.Perm (I ++ J)) (hne : I ≠ []) :
    par v I ∘ e ∈ sums v e R := by
  induction R generalizing I J with
  | nil => exact (hne (List.append_eq_nil_iff.mp hp.symm.eq_nil).1).elim
  | cons i R ih =>
    rcases List.mem_append.mp (hp.mem_iff.mp List.mem_cons_self) with hi | hj
    · have h := List.perm_cons_erase hi
      have ht := (hp.trans (h.append_right J)).cons_inv
      have eq : par v I ∘ e = add (wire v i ∘ e) (par v (I.erase i) ∘ e) := by
        funext x
        exact par_perm h (v (e x))
      rw [eq, sums]
      by_cases empty : I.erase i = []
      · rw [empty]
        have e0 : add (wire v i ∘ e) (par v [] ∘ e) = wire v i ∘ e := by
          funext x
          simp [add, par, parityOver]
        rw [e0]
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ih ht empty, rfl⟩))
    have ht := ((hp.trans ((List.perm_cons_erase hj).append_left I)).trans List.perm_middle).cons_inv
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih ht hne))

private theorem build (R : Row) (input : ∀ i ∈ R, Available [] (wire v i ∘ e)) :
    ∃ c : Circuit, WFFrom 0 c ∧ c.length + R.length + 1 = 2 ^ R.length ∧
      (∀ s, Available [] s → Available c s) ∧ ∀ t ∈ sums v e R, Available c t := by
  induction R with
  | nil => exact ⟨[], trivial, rfl, fun _ h => h, by simp [sums]⟩
  | cons i R ih =>
    obtain ⟨c, hc, count, keep, ready⟩ := ih (fun j hj => input j (List.mem_cons_of_mem _ hj))
    have hu := keep _ (input i List.mem_cons_self)
    obtain ⟨d, hd, len, next, gen⟩ := extend hc hu _ ready
    refine ⟨d, hd, ?_, fun _ h => next _ (keep _ h), ?_⟩
    · rw [List.length_cons, Nat.pow_succ]
      have := size v e R
      omega
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact next _ hu
    rcases List.mem_append.mp ht with ht | ht
    · exact next _ (ready _ ht)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact gen f hf


private theorem remove_fixed (I : Row) (q : Nat) (fixed : Fixed (fun _ => True) (wire v q ∘ e)) :
    Same (fun _ => True) (par v I ∘ e) (par v (I.filter (fun i => i != q)) ∘ e) := by
  apply Same.of_diff
  intro x hx y hy
  simp only [Function.comp_apply, par, ← parityOver_xor, par_filter]
  apply par_congr
  intro i _
  by_cases eq : i = q
  · subst i
    have he : v (e x) q = v (e y) q := fixed.eq hx hy
    simp [he]
  simp [eq]

end ParityPrefix

theorem Runs.parity_prefix {D : Domain} {s : Sig} {n : Net} {e : Bits → Bits}
    (h : Runs D s n) (he : ∀ x, D (e x))
    (input : ∀ i ∈ n.X, ParityPrefix.Available [] (n.port i ∘ e))
    (q : Nat) (fixed : Fixed (fun _ => True) (n.port q ∘ e)) :
    let p := ((places n.X n.R).filter (fun i => i != q)).length
    ∃ c : Circuit, WFFrom 0 c ∧ c.length + p + 1 = 2 ^ p ∧
      ∀ i ∈ n.U, ParityPrefix.Available c (n.port i ∘ e) := by
  obtain ⟨c, hc, len, keep, gen⟩ := ParityPrefix.build (v := n.v) (e := e)
    ((places n.X n.R).filter (fun i => i != q))
    (fun i hi => input _ (places.mem.mp (List.mem_filter.mp hi).1).2)
  refine ⟨c, hc, len, ?_⟩
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact keep _ (input i hi)
  obtain ⟨I, J, hp, iso⟩ := h.lin.square.inverse_rows hi
  have ht := (h.lin.isolate h.holds hi hp iso).pull he
  have hp' : (places n.X n.R).Perm (places n.X I ++ places n.X J) := by
    simpa [places] using hp.flatten.filter (fun i => n.X.contains i)
  let P := fun i : Nat => i != q
  have perm : ((places n.X n.R).filter P).Perm
      ((places n.X I).filter P ++ (places n.X J).filter P) := by
    simpa only [List.filter_append] using hp'.filter P
  have ha : ParityPrefix.Available c (par n.v ((places n.X I).filter P) ∘ e) := by
    by_cases hz : (places n.X I).filter P = []
    · rw [hz]
      exact ⟨.const false, trivial, Same.of_eq (fun _ _ => rfl)⟩
    exact gen _ (ParityPrefix.covers perm hz)
  obtain ⟨w, hw, eq⟩ := ha
  exact ⟨w, hw, eq.trans ((ParityPrefix.remove_fixed _ q fixed).symm.trans ht.symm)⟩

#print axioms Runs.parity_prefix

end KnuthNet
