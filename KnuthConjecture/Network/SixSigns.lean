import KnuthConjecture.Network.SixFour

set_option autoImplicit false

/-! # Price bounds for six signs with one relation -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145}

/-- The two assertions hold in rank five with six signs, independently
    of the induction hypotheses on smaller ranks. -/
theorem six_signs (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6) :
    Lower σ ∧ Sharp σ := by
  have hp : phi11 σ = 18 := by rw [phi11, hi.noAux, hd, hm]; rfl
  have bound (t : Net) (ht : Fit σ t)
      (bad : t.price ≤ 11 ∨ t.price ≤ 12 ∧ TriangleFree σ ∧ ¬Balanced σ) : False := by
    obtain ⟨n, ho, hb, hv⟩ := ht.best (nonconstant hi (by omega))
    have opt := ho.toOpt
    have var := nonconstant hi (by omega)
    have len := (opt.fit (inst11_of_inst37 hi)).two_inputs hi (by omega)
    obtain ⟨a,ha⟩ := opt.src.reads
    have rank := (ha.span opt.run hi (by omega : 0 < n.X.length) (.inl (by omega))).length
    have := opt.run.surplus hb
    obtain ⟨m,best,basic,_,hy,_,price,_⟩ :=
      opt.ordinary hb (opt.no_pair var hb.normal) (by rcases bad with h|⟨h,_⟩ <;> omega)
    obtain ⟨f,read⟩ := best.src.reads
    have w : Six.Ordinary σ m f := ⟨hi,hd,hm,best,basic,read,hy⟩
    rcases w.bounds with l|⟨l,cases⟩
    · rcases bad with h|⟨h,_⟩ <;> omega
    rcases bad with h|⟨_,free,unbalanced⟩
    · omega
    exact unbalanced (cases.resolve_left (fun e => e free))
  constructor
  · intro n hn
    have hh : ¬n.price ≤ 11 := fun h => bound n hn (.inl h)
    exact .inl (by omega)
  intro _ ht hu n hn
  have hh : ¬n.price ≤ 12 := fun h => bound n hn (.inr ⟨h, ht, hu⟩)
  omega

#print axioms six_signs

end KnuthNet
