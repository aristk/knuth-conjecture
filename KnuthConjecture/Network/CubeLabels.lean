import KnuthConjecture.Network.CubeTerminal

set_option autoImplicit false

/-! # Labeling a critical network on three or four independent signs

Unfold the auxiliary linear system. The set of AND gates and both
operands of each AND are unchanged. This lets us transport the
symmetry back to the original network.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality KnuthMenu

variable {σ : State145} {n m : Net} {a : Nat → Nat}

theorem LA.symmetry (h : LA n) (hi : Inst37 σ) (ha : Reads σ n a) (hb : Balanced σ)
    (len : 0 < σ.Re.length) : Symmetry σ n a := by
  obtain ⟨z,hz,flip⟩ := balanced_flip (inst11_of_inst37 hi) hb
  obtain ⟨w,hw,all,_⟩ := h
  refine ⟨z,hz,?_,w,hw,fun i hm => (all _ hm).trans (flip _ (real_of_mem hi (ha _ hm).1)).symm⟩
  obtain ⟨i,hm⟩ := List.exists_mem_of_ne_nil σ.Re (List.ne_nil_of_length_pos len)
  intro e
  have := flip i hm
  rw [e] at this
  contradiction

theorem Opt.expose_small (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (ha : Reads σ n a) (nc : ¬Fixed σ.Dom (target σ)) (hs : n.surplus ≤ 3) :
    ∃ m, Opt σ.Dom (target σ) (Input σ) m ∧ Basic m ∧ Reads σ m a ∧
      m.price = n.price ∧ m.Y = [] ∧ SameAnd n m ∧ m.X = n.X ∧ ∀ i ∈ n.X, m.d i = n.d i := by
  obtain ⟨m,run,hx,hy,hr,hp,hv,hd,hand⟩ := ho.run.expose_and hb.normal
    (ho.no_pair nc hb.normal) (by
      have := ho.run.beta hb; unfold Net.surplus at hs; omega)
  have opt : Opt σ.Dom (target σ) (Input σ) m := by
    refine ⟨run,⟨?_⟩,fun t ht ht' => Nat.le_trans (Nat.le_of_eq hp) (ho.low t ht ht')⟩
    intro i hi
    rw [hx] at hi
    change ∃ t, Input σ t ∧ Same σ.Dom (m.port i) t
    rw [hv i hi]
    exact ho.src.input i hi
  have basic : Basic m := ⟨⟨by simp [hr],run.wide,opt.paid,by simp [hy]⟩,opt.used,opt.live⟩
  refine ⟨m,opt,basic,?_,hp,hy,hand,hx,hd⟩
  · intro i hi
    rw [hx] at hi
    rw [hv i hi]
    exact ha _ hi

theorem Opt.cube_labels (ho : Opt σ.Dom (target σ) (Input σ) n)
    (hi : Inst37 σ) (ha : Reads σ n a) (hd : σ.Re.length = σ.Fp.length) (hb : Balanced σ)
    (lo : 3 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 4) (fee : (n.price : Int) + 6 ≤ phi11 σ) :
    LA n := by
  have price : phi11 σ = 4 * (σ.Fp.length : Int) := by
    rw [phi11,hi.noAux,hd]; omega
  have nc := KnuthNet.nonconstant hi (by omega)
  obtain ⟨t,ot,bt,pt,xt,vt,gt,_⟩ := ho.tidy nc
  have read : Reads σ t a := by
    intro j hj
    rw [xt] at hj
    unfold Net.port
    rw [vt]
    exact ha j hj
  have span := (ha.span ho.run hi (by
    have := (ho.fit (inst11_of_inst37 hi)).two_inputs hi (by omega)
    omega) (.inl (by omega))).length
  obtain ⟨m,om,bm,am,pm,hy,hand,_⟩ := ot.expose_small bt read nc
    (by have := ot.run.surplus bt; rw [xt] at this; omega)
  have la := cube_ordinary hi am om bm hd hb hy lo up (by omega)
  have same : SameAnd n t := ⟨by rw [gt],fun _ _ _ => by simp [Net.port,vt]⟩
  have sym := (la.symmetry hi am hb (by omega)).transfer ho.run om.run ha am (same.trans hand)
  exact ((sym.classify ho.run ha hi (by omega)).resolve_left (cube_no_anti hi hd hb lo)).2

#print axioms Opt.cube_labels

end KnuthNet
