import KnuthConjecture.Network.SixFrame
import KnuthConjecture.Network.TriangleLabels

set_option autoImplicit false

/-! # The transmitting restriction for a relation of length three

One read disappears. If the third sign was also read, it is now
the second sign up to phase and is an admissible input. -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}

theorem Frame.member (h : Frame σ n a q A V) {j : Nat} (m : j ∈ A ++ V) :
    j ∈ n.X.map a := by
  rcases h.ports with w|w
  · exact w.mem_iff.mpr m
  exact w.mem_iff.mpr (List.mem_cons_of_mem _ m)

theorem Frame.triangle (h : Frame σ n a q A V) (size : A.length = 2)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a) :
    12 ≤ n.price := by
  obtain ⟨j,k,rfl⟩ : ∃ j k, A = [j,k] := by
    match A with
    | [j,k] => exact ⟨_,_,rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at size
  have card := h.card
  rw [size] at card
  have pm : σ.Re.Perm (q :: j :: k :: V) := h.perm
  have dim := h.dim
  have len := pm.length_eq
  simp only [List.length_cons] at len
  have hi := h.inst
  have hd := h.rel.direct_one hi (by omega)
  have pe : phi11 σ = 18 := by rw [phi11,hi.noAux];omega
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp (h.member (j := j) (by simp))
  obtain ⟨τ,hs⟩ := hd.slice hi (by omega) pm (triple σ q (a i) k)
  have ht := hs.price
  have run := (ho.run.restrict hs.view.sub).target
    (Same.of_eq (fun _ hx => hs.answer hi hd.rel pm hx))
  have fixed : Fixed τ.Dom (n.port i) := by
    apply ((ha i hi').2.restrict hs.view.sub).fixed
    refine ⟨xor (σ.sign (a i)) (triple σ q (a i) k),fun u hu => ?_⟩
    rw [← ((hs.dom _).mp hu).2]
    simp [coord,signBit,xorDir]
  obtain ⟨m,f,proj⟩ := run.trace_inputs hb.live (nonconstant hs.clean (by omega))
    (M := [i]) (by simp [hi']) (by simp) (by simpa) (fun _ hm => (single_width hb i _ hm).1)
  have collide : Same τ.Dom (coord q) (coord k) := by
    obtain ⟨p,hp⟩ := hd.rel.fixed
    refine ⟨xor p (xor (σ.sign (a i)) (triple σ q (a i) k)),fun x hx => ?_⟩
    rw [← hp x (hs.view.sub _ hx),← ((hs.dom _).mp hx).2]
    simp [coord,signBit,xorDir,parityOver,Bool.xor_left_comm,Bool.xor_comm]
  have fit : Fit τ m := by
    refine ⟨inst11_of_inst37 hs.clean,proj.run,?_⟩
    intro l hl
    rw [proj.inputs] at hl
    obtain ⟨hl,ne⟩ := mem_omit.mp hl
    have read := (ha _ hl).2.restrict hs.view.sub
    have he : a l ≠ a i := fun e => ne (List.mem_singleton.mpr
      (ha.injective ho (nonconstant hi (by omega)) hl hi' e))
    apply atom_iff.mpr
    right
    rw [proj.val]
    have mem := pm.mem_iff.mp (real_of_mem hi (ha _ hl).1)
    rcases List.mem_cons.mp mem with e|e
    · rw [e] at read
      exact ⟨k,hs.clean.normal.realSub _ (by rw [hs.real];simp),read.trans collide⟩
    exact ⟨_,hs.clean.normal.realSub _ (by rw [hs.real];exact (List.mem_cons.mp e).resolve_left he),read⟩
  have rank := hs.rank
  have low := (fit.cube_price hs.clean (by rw [hs.real,List.length_cons];omega)
    (by omega) (by omega)).1
  have price := proj.price
  simp at price
  have : 0 < n.d i := List.count_pos_iff.mpr (hb.used _ hi')
  omega

end KnuthNet.Six
