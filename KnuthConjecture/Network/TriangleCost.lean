import KnuthConjecture.Network.DirectBalance

set_option autoImplicit false

/-! # The restriction at a triangle of potential fourteen

At the transmitting phase one sign disappears, along with a gate
reading it. This leaves an ordinary three-input problem. Its exact
lower bound forces the balance equation on the original list.
-/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n : Net} {u i j : Nat} {W : List Nat}

theorem Fit.three_bias (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Fp.length = 3)
    (hm : σ.Re.length = 3) (hv : n.price ≤ 6) : bias σ % 3 = 0 := by
  have hq : phi11 σ = 12 := by rw [phi11, hi.noAux, hd, hm]; rfl
  obtain ⟨m, ho, hb, le⟩ := h.best (nonconstant hi (by omega))
  obtain ⟨a, ha⟩ := ho.src.reads
  have := (ho.toOpt.fit h.inst).two_inputs hi (by omega)
  have := (ha.span ho.run hi (by omega) (.inl (by omega))).length
  have := ho.run.surplus hb
  have low := ho.toOpt.cube_bound hb hi (by omega) (by omega) (by omega)
    (hd.symm ▸ KnuthMenu.kLower_three)
  change m.gates + m.X.length ≤ n.price at le
  exact (low.2 (by omega)).1

theorem trace_triangle (hi : Inst37 σ) (hp : 12 < phi11 σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (hi' : i ∈ n.X) (hd : Direct σ u (a i) (a j)) (hu : u ∉ n.X.map a)
    (hw : σ.Re.Perm (u :: a i :: a j :: W))
    (hs : Slice σ τ W u (a i) (a j) (triple σ u (a i) (a j))) :
    ∃ m f, InputTrace τ.Dom (target τ) n m [i] f ∧ Reads τ m a := by
  have nc := nonconstant hi (by omega)
  have ht := hs.price
  have run := (ho.run.restrict hs.view.sub).target
    (Same.of_eq (fun _ hx => hs.answer hi hd.rel hw hx))
  have fixed : Fixed τ.Dom (n.port i) := by
    apply ((ha i hi').2.restrict hs.view.sub).fixed
    refine ⟨xor (σ.sign (a i)) (triple σ u (a i) (a j)),fun v hv => ?_⟩
    rw [← ((hs.dom _).mp hv).2]
    simp [coord,signBit,xorDir]
  obtain ⟨m,f,proj⟩ := run.trace_inputs hb.live (nonconstant hs.clean (by omega))
    (M := [i]) (by simp [hi']) (by simp) (by simpa) (fun _ hm => (single_width hb i _ hm).1)
  have read : Reads τ m a := by
    intro l hl
    rw [proj.inputs] at hl
    obtain ⟨hl,ne⟩ := mem_omit.mp hl
    have hh := hw.mem_iff.mp (real_of_mem hi (ha _ hl).1)
    have he : a l ≠ a i := fun e => ne (List.mem_singleton.mpr (ha.injective ho nc hl hi' e))
    refine ⟨hs.clean.normal.realSub _ ?_,?_⟩
    · rw [hs.real]
      exact (List.mem_cons.mp ((List.mem_cons.mp hh).resolve_left (fun e => hu
        (List.mem_map.mpr ⟨_,hl,e⟩)))).resolve_left he
    rw [Net.port,proj.val]
    exact (ha _ hl).2.restrict hs.view.sub
  exact ⟨m, f, proj, read⟩

theorem triangle_bias (hi : Inst37 σ) (hd : σ.Fp.length = 4) (hm : σ.Re.length = 5)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (hv : n.price ≤ 8) (hp : σ.Re.Perm (u :: n.X.map a))
    (hr : Relates σ [u, i, j]) : (bias σ + signZ (triple σ u i j)) % 3 = 0 := by
  have hq : phi11 σ = 14 := by rw [phi11, hi.noAux, hd, hm]; rfl
  have he := hr.direct_one hi (by omega)
  have hu := (List.nodup_cons.mp (hp.nodup_iff.mp hi.normal.Renodup)).1
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (hr.sub hp i (by simp))
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp (hr.sub hp j (by simp))
  obtain ⟨W, hw⟩ := hr.remainder
  obtain ⟨τ, hs⟩ := he.slice hi (by omega) hw (triple σ u (a k) (a l))
  obtain ⟨m, f, proj, read⟩ := trace_triangle hi (by omega) ho hb ha hk he hu hw hs
  have fit := read.fit (inst11_of_inst37 hs.clean) proj.run
  have price := proj.price
  simp at price
  have : 0 < n.d k := List.count_pos_iff.mpr (hb.used _ hk)
  have := hs.rank
  have len := hw.length_eq
  simp only [List.length_cons] at len
  exact hs.constant.symm.trans (fit.three_bias hs.clean (by omega)
    (by rw [hs.real, List.length_cons]; omega) (by omega))

#print axioms triangle_bias

end KnuthNet
