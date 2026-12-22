import KnuthConjecture.LowerBound.CompileX
import KnuthConjecture.LowerBound.ConeX
import KnuthConjecture.LowerBound.One

set_option autoImplicit false
open X11

theorem Min11.linearBound {σ : State145} (h : Min11 σ) {g : Nat}
    (hg : LinGate11 σ.c g) (b : Bool) (hn : b = true → NoReversal11 σ.c g) :
    ports145 σ.c (.gate g) < if b then 2 else 3 := by
  apply Nat.lt_of_not_ge
  intro hp
  have hb : 2 ≤ ports145 σ.c (.gate g) := by split at hp <;> omega
  obtain ⟨x, y, E, L, n, m, flow, hs, he, hx, hy, hpr, _, hl, hlen, ⟨T, _, ho, p, _⟩, hw⟩ :=
    coneX h hg hb b hn
  obtain ⟨τ, ht, hf, j, hj, hc, hd⟩ :=
    root h.inst (allOne n) flow.peel (Nat.le_refl _) hs he hx hy hpr
  have hz := hf _ (.head _)
  have hdim : τ.Fp.length < σ.Fp.length := by
    rcases ht.dim with rfl | e
    · obtain ⟨a, ha⟩ := hz
      exact (h.nonconstant hg.xor.choose a ha).elim
    · exact e
  have fl : ∀ u ∈ vals L, Fixed τ u := by
    intro u hu
    obtain ⟨t, he', rfl⟩ := List.mem_map.mp hu
    obtain ⟨a, ha⟩ := hl _ he'
    obtain ⟨c, hcz⟩ := hz
    exact ⟨xor c a, fun v hv => by rw [ha v (ht.dom v hv), hcz v hv]⟩
  rw [List.map_append] at p
  change T.Perm (vals L ++ vals E) at p
  have hc' : Supply τ T j := hc.copy (fun u hu =>
    (List.mem_append.mp (p.mem_iff.mp hu)).imp (fl u) (fun e => ⟨u, e, phaseId _ _⟩))
  obtain ⟨k, hk, hnet⟩ := hc'
  apply compileX h ht hdim hnet ho 0 (by omega) (by simp)
  have eq : mass τ T = mass τ (vals L) + mass τ (vals E) := by
    unfold mass
    rw [(p.map (wt τ)).sum_nat, List.map_append, List.sum_append]
  rw [eq, massZero fl, p.length_eq, List.length_append, show (vals L).length = L.length from
    List.length_map _]
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hp hd <;> omega

theorem hLinear11 : HLinear11 := by
  apply linear11_iff.mpr
  intro σ h g hg
  have h3 : ports145 σ.c (.gate g) < 3 := h.linearBound hg false (by simp)
  refine ⟨by omega, fun hn => ?_⟩
  have h2 : ports145 σ.c (.gate g) < 2 := h.linearBound hg true (fun _ => hn)
  omega
