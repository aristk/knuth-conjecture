import KnuthConjecture.Network.DeficitRank

set_option autoImplicit false

/-! # Hiding a primary in ranks three and four -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {i j p : Nat} {b : Bool}

theorem Reads.injective (ha : Reads σ n a) (ho : Opt σ.Dom (target σ) (Input σ) n)
    (ht : ¬Fixed σ.Dom (target σ)) (hi : i ∈ n.X) (hj : j ∈ n.X) (he : a i = a j) : i = j := by
  apply ho.distinct ht i hi j hj
  have hs := (ha i hi).2
  rw [he] at hs
  exact hs.trans (ha j hj).2.symm

theorem Blocks.determines (h : Blocks σ n a i j b) (ha : Reads σ n a)
    (hp : Primary σ n i (a i) p) (ht : Isolated σ (a i)) (hv : 0 < phi11 σ) :
    Determines (cut11 σ (input11 (a i)) p b) ((n.X.erase i).erase j) a := by
  have hc := inst11_of_inst37 hp.inst
  have hl : BoolLinearForm (input11 (a i)) := coordinateEvaluation_boolLinear (a i)
  have he := (primary_forms_at hp.inst ht hp.real hp.pivot hp.odd b).1
  have hs := X11.netCutSub hc hl hp.pivot hp.odd b
  constructor
  · intro k hk
    obtain ⟨hne, hk'⟩ := (List.Nodup.mem_erase_iff hp.opt.run.lin.inputs).mp
      (List.mem_of_mem_erase hk)
    exact (he _).mpr ((List.mem_erase_of_ne (fun eq =>
      hne (ha.injective hp.opt (nonconstant hp.inst hv) hk' hp.input eq))).mpr (ha k hk').1)
  intro x y hx hy eq
  have hd := cut_dom11 hc hl hp.pivot hp.odd b
  rw [(restriction_of_sub hc hs x hx).2, (restriction_of_sub hc hs y hy).2]
  exact h x (hs.dom _ hx) y (hs.dom _ hy) ((hd x).mp hx).2 ((hd y).mp hy).2
    (fun k hk hki hkj => eq k ((List.mem_erase_of_ne hkj).mpr ((List.mem_erase_of_ne hki).mpr hk)))

/-- In a read basis of index three, the blocking face cannot accept.
    Its remaining real list has index two. -/
theorem Blocks.rejects (h : Blocks σ n a i j b) (ha : Reads σ n a)
    (hp : Primary σ n i (a i) p) (ht : Isolated σ (a i)) (hj : j ∈ n.X) (hne : i ≠ j)
    (hd : n.X.length = σ.Fp.length) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (hf : σ.Fp.length ≤ 4) : ¬(cut11 σ (input11 (a i)) p b).Accepting := by
  let τ := cut11 σ (input11 (a i)) p b
  have hc := inst11_of_inst37 hp.inst
  have hu : Inst11 τ := cut_inst11 hc _ hp.pivot b
  obtain ⟨_, hz, he⟩ := primary_forms_at hp.inst ht hp.real hp.pivot hp.odd b
  change aux145 τ = 0 at hz
  change phi11 τ = phi11 σ - 4 at he
  have hd' : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ hp.pivot b
  have hl := phi_le hc
  have hq : phi11 σ = 2 * (σ.Fp.length : Int) + 6 := by rw [phi11, hp.inst.noAux]; omega
  have hlen : ((n.X.erase i).erase j).length = n.X.length - 2 := by
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne hne.symm).mpr hj),
      List.length_erase_of_mem hp.input]
    omega
  have hdet : Determines τ ((n.X.erase i).erase j) a := h.determines ha hp ht (by omega)
  intro hacc
  have hi := inst37_of_inst11 hu hacc hz
  have := hdet.two hi (by omega)
  have hb := hdet.balanced hi (by rw [hq, phi11, hz] at he; omega) (by omega)
  have := hdet.three hi hb (by omega)
  omega

theorem lower_twelve (hi : Inst37 σ) (ih : Below Lower σ) (hp : phi11 σ = 12) :
    Lower σ := by
  intro n hn
  left
  apply Int.le_of_not_gt
  intro hv
  obtain ⟨m, a, ho, hb, ha, hs, hl, hk⟩ := hn.deficit_rank hi ih (by omega) (by omega)
  have := hs.length
  have := ho.run.surplus hb
  have := phi_le hn.inst
  have he : σ.Re.length = σ.Fp.length := by rw [phi11, hi.noAux] at hp; omega
  obtain ⟨i, hi', j, hj, hne, ⟨b, hf⟩, _⟩ := hs.blocked_pair hi ha ho hb (by omega) hk
    (by omega) (by omega) (by omega)
  obtain ⟨p, h⟩ := ha.primary hi ho hb hi'
  let τ := cut11 σ (input11 (a i)) p b
  have ht := independent_free hi he
  obtain ⟨_, hz, hc⟩ := primary_forms hi ht h.real h.pivot h.odd b
  have hτ : Inst11 τ := cut_inst11 hn.inst _ h.pivot b
  have hd : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ h.pivot b
  change aux145 τ = 0 at hz
  change phi11 τ = phi11 σ - 4 at hc
  apply hf.rejects ha h (isolated_of_free ht h.real) hj hne (by omega) (by omega) (by omega)
  have hr : τ.Re.length = τ.Fp.length := by rw [hp, phi11, hz] at hc; omega
  exact independent_accepts hτ hz hr (show 4 < phi11 τ by omega)

#print axioms Blocks.rejects
#print axioms lower_twelve

end KnuthNet
