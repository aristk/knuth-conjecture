import KnuthConjecture.Network.SevenCover

set_option autoImplicit false

/-! # Equality in rank five with seven signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145}

namespace Seven

theorem Basis.shape {B A C : List Nat} {u v : Nat} (b : Basis σ B u v A C)
    (sp : Split (bias σ) B (productOn σ u A) (productOn σ v C)) : SevenShape σ B := by
  obtain ⟨i,j,k,l,t,perm,left,right,bal⟩ := sp
  change A.Perm [i,j] at left
  change C.Perm [k,l] at right
  refine ⟨_,_,_,_,_,_,_,b.names,perm,b.left.perm (left.cons _),b.right.perm (right.cons _),?_⟩
  rw [← par_perm (left.cons u),← par_perm (right.cons v)]
  exact bal

theorem classify {n : Net} {a : Nat → Nat} (hi : Inst37 σ) (hm : σ.Re.length = 7)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (ha : Reads σ n a) (hs : Spans σ n a) (hl : n.X.length = 5)
    (hd : σ.Fp.length = 5) (hv : n.price ≤ 10) :
    SevenShape σ (n.X.map a) ∧ ¬TriangleFree σ ∧ Few σ 10 := by
  let B := n.X.map a
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11, hi.noAux, hd, hm]; decide)
  have hn := ha.nd ho nc
  have len : B.length = 5 := by simp [B,hl]
  obtain ⟨u,v,A,C,b⟩ := basis hi (by omega) ha hs hn (len.trans hd.symm)
  have f := b.fast hi ho hb ha nc hl hv
  have shape := b.shape ((b.problem hi f).split (b.moves hi len hd))
  refine ⟨shape,?_,shape.few (inst11_of_inst37 hi) ?_⟩
  · intro ht
    obtain ⟨_,_,_,_,_,_,_,_,_,rel,_⟩ := shape
    exact Nat.not_succ_le_self 3 (rel.four_le hi ht (by simp))
  intro x hx y hy eq
  apply (ha.separates_iff (inst11_of_inst37 hi)).mpr hs x hx y hy
  intro i hi'
  apply (ha i hi').2.agree hx hy
  simpa [signBit,xorDir,coord] using eq _ (List.mem_map.mpr ⟨i,hi',rfl⟩)

end Seven

theorem seven_equality (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 7)
    {t : Net} (h : Fit σ t) (bad : t.price ≤ 10) : ¬TriangleFree σ ∧ Few σ 10 := by
  have pe : phi11 σ = 16 := by rw [phi11, hi.noAux, hd, hm]; rfl
  obtain ⟨n, ho, hb, hv⟩ := h.best (nonconstant hi (by omega))
  obtain ⟨a, ha⟩ := ho.src.reads
  have := (ho.toOpt.fit h.inst).two_inputs hi (by omega)
  have hs := ha.span ho.run hi (by omega) (.inl (by omega))
  have := hs.length
  have := ho.run.surplus hb
  exact (Seven.classify hi hm ho.toOpt hb ha hs (by omega) hd (by omega)).2

theorem seven_signs (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 7) :
    Sharp σ := by
  intro _ ht _ t h
  have pe : phi11 σ = 16 := by rw [phi11, hi.noAux, hd, hm]; rfl
  exact Int.le_of_not_gt (fun hn => (seven_equality hi hd hm h (by omega)).1 ht)

#print axioms seven_signs

end KnuthNet
