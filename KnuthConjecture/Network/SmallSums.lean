import KnuthConjecture.Network.ParallelPrice

set_option autoImplicit false

/-! # The residual tests on three and five signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

open TableSearch

namespace Five

set_option maxHeartbeats 1500000 in
theorem product (p c : Bool) (h : search 4 p c = true) : p = false ∧ c = true := by
  cases p <;> cases c <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (Bool.false_ne_true
    ((by decide +kernel : _ = false).symm.trans h))

def three := [0,1,2].map column

theorem three_cost : possible (goal true three) 3 three = false := by decide +kernel

end Five

private theorem odd_five (L : List Nat) (hl : L.length = 5) (b : Bool) :
    parityOver L (fun _ => b) = b := by
  match L,hl with
  | [_,_,_,_,_], _ => cases b <;> rfl

theorem Fit.five_bias (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Fp.length = 4)
    (hm : σ.Re.length = 5) (hr : Relates σ σ.Re) (hv : n.price ≤ 8) :
    bias σ % 3 = signZ (parityOver σ.Re (signBit σ σ.x0)) % 3 := by
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11,hi.noAux,hd,hm]; decide)
  obtain ⟨m,ho,hb,le⟩ := h.best nc
  obtain ⟨a,ha⟩ := ho.src.reads
  obtain ⟨_,_,u,hp⟩ := four_reads hi hd hm ho.toOpt hb ha (by omega)
  obtain ⟨b,c,hc⟩ := orientation σ
  have hh := five_check hi hd hm ho.toOpt hb ha hp (hr.perm hp) (by omega) hc
  have he := hp.length_eq
  rw [List.length_cons] at he
  rw [show (m.X.map a).length = 4 by omega,← par_perm hp] at hh
  obtain ⟨ep,rfl⟩ := Five.product _ _ hh
  unfold oriented at ep
  rw [parityOver_xor σ.Re (fun _ => b),odd_five _ hm] at ep
  rw [← bxor_false145 ep]
  cases b <;> simp [Oriented,signZ] at hc ⊢ <;> omega

theorem Fit.three_bias (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Fp.length = 3)
    (hm : σ.Re.length = 3) (hv : n.price ≤ 6) : bias σ % 3 = 0 := by
  obtain ⟨b,c,hc⟩ := orientation σ
  cases c
  · exact hc.zero
  have hq : phi11 σ = 12 := by rw [phi11,hi.noAux,hd,hm];rfl
  have nc := nonconstant hi (by omega)
  obtain ⟨m,ho,hb,le⟩ := h.best nc
  obtain ⟨a,ha⟩ := ho.src.reads
  have ht := ho.toOpt.fit h.inst
  have hs := ha.span ho.run hi (by have := ht.two_inputs hi (by omega); omega) (.inl (by omega))
  have := hs.length
  have := ho.run.surplus hb
  have len : (m.X.map a).length = 3 := by rw [List.length_map]; omega
  have nd := ha.nd ho.toOpt nc
  have hp := perm_of_nodup_subset145 _ σ.Re nd (by
    intro y hy
    obtain ⟨i,ei,rfl⟩ := List.mem_map.mp hy
    exact real_of_mem hi (ha i ei).1) (by omega)
  have free := freeOn_of_ann (B := m.X.map a) (σ := σ)
    (by simpa only [List.map_map,Function.comp_def,Spans] using hs) (by omega)
  obtain ⟨f,hf⟩ := Six.label_list nd (V := Five.three) (by rw [len];rfl)
  have eq : Five.three.Perm (σ.Re.map f) := hf ▸ hp.map f
  obtain ⟨e,he⟩ := hc.table h.inst f eq (by
    intro i _
    obtain ⟨x,hx,hx'⟩ := free.oriented b (fun j => (f j).testBit i)
    exact ⟨x,hx,fun j hj => hx' j (hp.mem_iff.mpr hj)⟩)
  obtain ⟨g,G,w,o,act,hlen,hw⟩ := ho.toOpt.active hb nc
    (by unfold Net.surplus; unfold Net.price at hv le; omega) (by omega)
  have disp : Displays e w m.X (f ∘ a) := by
    intro i hi'
    rw [hw _ hi']
    exact (he _ (real_of_mem hi (ha _ hi').1)).same (ha _ hi').2
  have emp := adequate e 3 act disp (L := Five.three) (by unfold Net.price at *;omega)
    (by rw [← List.map_map,hf])
  exact (Bool.false_ne_true (Five.three_cost.symm.trans emp)).elim


end KnuthNet
