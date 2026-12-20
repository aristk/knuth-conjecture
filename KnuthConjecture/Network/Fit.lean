import KnuthConjecture.Network.Auxiliary
import KnuthConjecture.Network.Joint
import KnuthConjecture.Network.NoPair
import KnuthConjecture.Network.Simple

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthSpectrum KnuthEquality

variable {σ τ ρ : State145} {n m : Net} {v : Values} {i j p : Nat} {s t : Sig}
variable {X Y T Z P Q : List Nat} {R S : Rows} {f : Wiring} {a : Int}

theorem phi_le (h : Inst11 σ) : phi11 σ ≤ 4 * (σ.Fp.length : Int) := by
  have := nodup_length_le145 _ _ h.pre.chart.nodup h.pre.pivotsSub
  unfold phi11 aux145
  omega

#print axioms phi_le

theorem point_spec (σ : State145) (y : List Bool) :
    target σ (σ.point y) = true ↔ spec145 σ.Fp.length (spec σ) y % 3 = 0 :=
  gmod3_iff_spec37 _ _ _ _ _ _ _

#print axioms point_spec

theorem accepts_point (h : Inst11 σ) : σ.Accepting ↔ ∃ x, σ.Dom x ∧ target σ x = true := by
  rw [State145.accepting_dom]
  apply exists_congr
  intro x
  exact and_congr_right (fun hx => by rw [h.pre.output hx]; rfl)

#print axioms accepts_point

/-- This version permits zero groups. -/
theorem varies (h : Inst11 σ) (ha : σ.Accepting) (hp : 0 < phi11 σ) :
    ¬ Fixed σ.Dom (target σ) := by
  intro hf
  obtain ⟨x, hx, ht⟩ := (accepts_point h).mp ha
  have hz := spec_zero145 σ.Fp.length (spec σ) (fun y _ =>
    (point_spec σ y).mp ((hf.eq ⟨y, rfl⟩ hx).trans ht))
  have he : σ.Re = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have hm := (mem_freq h (form σ i)).mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)
    exact ((mem_freqs37 _ _ _).mp hm).2.2 (hz _ (mem_allMasks_iff145.mpr (length_form37 _ _ _)))
  have := nodup_length_le145 _ _ h.pre.chart.nodup h.pre.pivotsSub
  simp only [phi11, aux145, he, List.length_nil] at hp
  omega

#print axioms varies

theorem varies_large (h : Inst11 σ) (hp : 10 < phi11 σ) : ¬Fixed σ.Dom (target σ) :=
  varies h (h.accepts hp) (by omega)

#print axioms varies_large

/-- The measured network computes the target. Its primary names need
    not yet be distinct coordinates after restriction, and some may
    already be fixed. The chart circuit is only a semantic witness. -/
structure Fit (σ : State145) (n : Net) : Prop where
  inst : Inst11 σ
  run : Runs σ.Dom (target σ) n
  atoms : Atoms σ n.v n.X

theorem Opt.fit (h : Opt σ.Dom (target σ) (Input σ) n) (hi : Inst11 σ) : Fit σ n :=
  ⟨hi, h.run, atoms_of_sources h.src⟩

#print axioms Opt.fit

theorem Fit.sub (h : Fit σ n) (k : Sub σ τ) : Fit τ n :=
  ⟨k.inst, (h.run.restrict k.dom).target (sub_target h.inst k), h.atoms.sub k⟩

#print axioms Fit.sub

theorem Fit.rebuilt (h : Fit σ n) (hr : Rebuilt σ.Dom (target σ) n m f) : Fit σ m :=
  ⟨h.inst, hr.run, hr.val.symm ▸ h.atoms.subset hr.inputs⟩

#print axioms Fit.rebuilt

theorem Fit.best (h : Fit σ n) (ho : ¬ Fixed σ.Dom (target σ)) :
    ∃ m : Net, Best σ.Dom (target σ) (Input σ) m ∧ Basic m ∧ m.price ≤ n.price := by
  have hs : Sources σ.Dom (Atom σ) n :=
    ⟨fun i hi => ⟨_, h.atoms i hi, Same.refl _ _⟩⟩
  obtain ⟨m, hm⟩ := best_exists h.run hs
  have ha : Sources σ.Dom (Input σ) m := by
    constructor
    intro i hi
    obtain ⟨t, ht, he⟩ := hm.src.input i hi
    rcases atom_iff.mp ht with hf | ⟨j, hj, hj'⟩
    · exact (hm.nonconstant ho i hi (he.fixed hf)).elim
    exact ⟨_, ⟨j, hj, rfl⟩, he.trans hj'⟩
  have hs' (u : Net) (hs : Sources σ.Dom (Input σ) u) : Sources σ.Dom (Atom σ) u :=
    ⟨fun i hi => ⟨_, atoms_of_sources hs i hi, Same.refl _ _⟩⟩
  exact ⟨m, ⟨⟨hm.run, ha, fun u hu hr => hm.low u hu (hs' u hr)⟩,
    fun u hu hr => hm.gates u hu (hs' u hr), fun u hu hr => hm.rows u hu (hs' u hr)⟩,
    hm.basic ho, hm.low n h.run hs⟩

#print axioms Fit.best

theorem Opt.low_fit (h : Opt σ.Dom (target σ) (Input σ) n) (ho : ¬Fixed σ.Dom (target σ))
    (hm : Fit σ m) : n.price ≤ m.price := by
  obtain ⟨u, hu, _, hl⟩ := hm.best ho
  exact Nat.le_trans (h.low u hu.run hu.src) hl

#print axioms Opt.low_fit

theorem Fit.pay (h : Fit σ n) (hb : Basic n) (ho : ¬ Fixed τ.Dom (target τ))
    (ht : Step σ τ n.v n.X n.Y n.R n.P T Z S Q a) :
    ∃ m f, Fit τ m ∧ Rebuilt τ.Dom (target τ) n m f ∧ m.X = T ∧
      Toll σ τ (n.price + a - m.price - bonus f n.G n.o) := by
  have hr := h.sub ht.sub
  obtain ⟨m, f, hm, hx, hc⟩ := hr.run.move hb ho ht.move
  unfold Net.linearCost at hc
  exact ⟨_, _, hr.rebuilt hm, hm, hx, ht.toll.mono (by omega)⟩

#print axioms Fit.pay

end KnuthNet
