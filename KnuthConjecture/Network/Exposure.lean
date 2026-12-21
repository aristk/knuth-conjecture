import KnuthConjecture.Network.HeavyControl

set_option autoImplicit false

/-! # Detecting a pair by a single independent character -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

theorem Steady.zero (σ : State145) (n : Net) (l : Nat) : Steady σ n (fun _ => false) l := by
  intro w _
  rw [show xorDir w (fun _ => false) = w by funext; simp [xorDir]]

theorem Steady.add (a : Steady σ n x i) (b : Steady σ n y i) (hx : Shift σ x) :
    Steady σ n (xorDir x y) i := by
  intro v hv
  rw [a v hv,b _ (dom_translate hv hx),
    show xorDir (xorDir v x) y = xorDir v (xorDir x y) by funext; simp [xorDir]]

theorem ClearAt.zero (σ τ : State145) (n : Net) (f : Wiring) :
    ClearAt σ τ n f (fun _ => false) := by
  have he := Steady.zero σ n
  exact ⟨Shift.origin τ,fun _ _ _ => he _,fun _ _ _ _ _ => he _⟩

theorem ClearAt.add (h : ClearAt σ τ n f x) (h' : ClearAt σ τ n f y)
    (sub : ∀ v, τ.Dom v → σ.Dom v) : ClearAt σ τ n f (xorDir x y) := by
  have both {l} (a : Steady σ n x l) (b : Steady σ n y l) := a.add b (h.shift.lift sub)
  exact ⟨h.shift.add h'.shift,fun _ e hf => both (h.initial _ e hf) (h'.initial _ e hf),
    fun _ e hf _ hl => both (h.block _ e hf _ hl) (h'.block _ e hf _ hl)⟩

def ExteriorShift (σ τ : State145) (n : Net) (f : Wiring) (B : List Nat) (z : Bits) : Prop :=
  ClearAt σ τ n f z ∧ ∀ l ∈ B, z l = false

structure IndependentSign (σ : State145) (D : Domain) (p : Nat) : Prop where
  mem : p ∈ σ.Re
  active : ∃ z, D z ∧ z p = true
  sep : ∀ l ∈ σ.Re, l ≠ p → ∃ z, D z ∧ z p ≠ z l

theorem IndependentSign.vary {D : Domain} (h : IndependentSign σ D p)
    (hi : Inst37 σ) (hz : D (fun _ => false)) (ha : ∀ v, D v → ∀ w, D w → D (xorDir v w))
    (v : Bits) (b : Int) : ∃ z, D z ∧ score σ (xorDir v z) % 3 ≠ b % 3 := by
  apply Classical.byContradiction
  intro hn
  let k := signZ (signBit σ v p)
  let entry (i : Nat) : Mode := (signZ (signBit σ v i),[i])
  let L : List Mode := (bias σ - b,[]) :: (σ.Re.erase p).map entry
  have eq (z) (he : D z) : spectrumAt ((k,[p])::L) z % 3 = 0 := by
    have hh : score σ (xorDir v z) % 3 = b % 3 :=
      Classical.byContradiction (fun h' => hn ⟨_,he,h'⟩)
    have val (i) : rootSign (entry i) z = term σ (xorDir v z) i := by
      simp [rootSign,entry,term,signBit,xorDir,parityOver,signZ_xor,Int.mul_assoc]
    rw [score,sum_map_perm_int145 _ (List.perm_cons_erase h.mem),List.map_cons,List.sum_cons] at hh
    change spectrumAt (entry p::L) z % 3 = 0
    simp only [spectrumAt,L,total,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,val]
    rw [show rootSign (bias σ - b,[]) z = bias σ - b by simp [rootSign,parityOver,signZ]]
    change (term σ (xorDir v z) p + (bias σ - b + ((σ.Re.erase p).map (term σ (xorDir v z))).sum)) % 3 = 0
    omega
  have ne : k % 3 ≠ 0 := by unfold k;cases signBit σ v p <;> decide
  obtain ⟨m,hm,hu⟩ := spectrum_match (.inl rfl) hz ha eq ne
  rcases List.mem_cons.mp hm with rfl | hm
  · obtain ⟨z,he,hv⟩ := h.active
    exact Bool.false_ne_true ((hu _ he).symm.trans hv)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ne,hl⟩ := hi.normal.Renodup.mem_erase_iff.mp hl
  obtain ⟨z,hz,hv⟩ := h.sep _ hl ne
  exact hv (by simpa [entry,parityOver] using hu z hz)

def TestShift (σ τ : State145) (n : Net) (e c : Nat) (W : List Nat) (z : Bits) : Prop :=
  Shift τ z ∧ Steady σ n z e ∧ Steady σ n z c ∧ ∀ l ∈ W, z l = false

theorem exposed (hi : Inst37 σ) (sub : ∀ z, τ.Dom z → σ.Dom z)
    (hm : Mobile σ (fun _ => false) u i j) (hx : Motion σ (fun _ => false) i u x)
    (hk : IndependentSign σ (TestShift σ τ n e c [u,i,j]) p) :
    Exposes σ τ n e c u i j x := by
  have zero : TestShift σ τ n e c [u,i,j] (fun _ => false) :=
    ⟨Shift.origin τ,Steady.zero _ _ _,Steady.zero _ _ _,fun _ _ => rfl⟩
  have add : ∀ z, TestShift σ τ n e c [u,i,j] z → ∀ w, TestShift σ τ n e c [u,i,j] w →
      TestShift σ τ n e c [u,i,j] (xorDir z w) :=
    fun _ h _ g => ⟨h.1.add g.1,h.2.1.add g.2.1 (h.1.lift sub),
      h.2.2.1.add g.2.2.1 (h.1.lift sub),fun _ he => by simp [xorDir,h.2.2.2 _ he,g.2.2.2 _ he]⟩
  intro v _ he _
  obtain ⟨w,hw,ne⟩ := hk.vary hi zero add v (-signZ (signBit σ v i))
  have ei := hw.2.2.2 i (by simp)
  have eu := hw.2.2.2 u (by simp)
  have eq : signBit σ (xorDir v w) i = signBit σ v i := (signBit_eq _ _).mpr (by simp [xorDir,ei])
  have eq' : signBit σ (xorDir v w) u = signBit σ v u := (signBit_eq _ _).mpr (by simp [xorDir,eu])
  refine ⟨_,hw.1,hw.2.1,hw.2.2.1,fun hn => ne ?_⟩
  rw [← eq]
  exact hx.test hi hm.real.2.1 hm.real.1 hm.distinct.1 (eq.trans (he.trans eq'.symm)) hn

end KnuthNet
