import KnuthConjecture.Network.SwitchBoundary

set_option autoImplicit false

/-! # Distinguishing quartet sums in the presence of one affine bit -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {m k : Net} {x : Bits} {q i j p u : Nat} {l t : Sig} {b : Bool}
    {W : List Nat} {E : Sig} {d r s h : Bool} {F G : Bool → CodeBit}

private theorem signed_difference (s x z : Bits) (W : List Nat) :
    (W.map (signed s x)).sum - (W.map (signed s (xorDir x z))).sum =
      2 * ((W.filter z).map (signed s x)).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    have eq : signed s (xorDir x z) i = signed s x i * signZ (z i) := by
      simp only [signed,xorDir,← Bool.xor_assoc,signZ_xor]
    cases he : z i <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,he,eq,signZ] <;> simp <;> omega

private theorem varying_shift (hi : Inst37 σ) (hs : W ⊆ σ.Re) (nd : W.Nodup)
    (len : 2 ≤ W.length) (hl : BoolLinearForm l) :
    ∃ z, Shift σ z ∧ l z = false ∧ W.filter z ≠ [] := by
  obtain _|⟨i,_|⟨j,W⟩⟩ := W <;> simp at len
  have mi := hi.normal.realSub i (hs (by simp))
  have mj := hi.normal.realSub j (hs (by simp))
  have inst := inst11_of_inst37 hi
  obtain ⟨p,hp,pi⟩ := inst.nonzero _ mi
  obtain ⟨q,hq,qij⟩ := inst.distinct _ mi _ mj (by simp at nd;grind)
  have pick (z) (hz : Shift σ z) (eq : l z = false) (ne : z i = true ∨ z i ≠ z j) :
      ∃ z, Shift σ z ∧ l z = false ∧ (i::j::W).filter z ≠ [] := by
    refine ⟨_,hz,eq,?_⟩
    cases e : z i <;> cases f : z j <;> simp [e,f] at ne ⊢
  cases eq : l (σ.dir p)
  · exact pick _ (generator σ hp) eq (.inl pi)
  cases eq' : l (σ.dir q)
  · exact pick _ (generator σ hq) eq' (.inr qij)
  by_cases same : σ.dir p i = σ.dir p j
  · apply pick _ (Shift.add (generator σ hp) (generator σ hq)) (by simp [hl.map_xor,eq,eq'])
    right
    simp [xorDir,same,qij]
  obtain ⟨r,hr,rj⟩ := inst.nonzero _ mj
  cases er : l (σ.dir r)
  · apply pick _ (generator σ hr) er
    simp [rj]
  apply pick _ (Shift.add (generator σ hp) (generator σ hr)) (by simp [hl.map_xor,eq,er])
  simp [pi] at same
  simp [xorDir,pi,same,rj]

theorem signs_same_phase (hi : Inst37 σ) (hs : W ⊆ σ.Re) (nd : W.Nodup)
    (len : 2 ≤ W.length) (s : Bits) (ht : Affine σ.Dom t) :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧ t x = t y ∧
      (W.map (signed s x)).sum % 3 ≠ (W.map (signed s y)).sum % 3 := by
  obtain ⟨l,hl,same⟩ := ht
  obtain ⟨z,hz,eq,ne⟩ := varying_shift hi hs nd len hl
  obtain ⟨x,hx,nz⟩ := signs_vary hi (show W.filter z ⊆ σ.Re from fun _ h => hs (List.mem_filter.mp h).1)
    (nd.filter z) ne s 0
  have hv := dom_translate hx hz
  obtain ⟨_,ph⟩ := same.phase
  refine ⟨_,_,hx,hv,by rw [ph _ hx,ph _ hv,hl.map_xor,eq,Bool.xor_false],?_⟩
  have := signed_difference s x z W
  omega

/-! ## Free assignment in a quartet with an additional affine observation -/

def phaseBit (σ : State145) (d : Bool) (i : Nat) : Sig :=
  fun x => xor d (signBit σ x i)

def cubic (r s h e : Bool) : CodeBit :=
  fun x a b => xor e (xor (r && x) (xor (s && a) (h && b)))

def offset3 (σ : State145) (i j q : Nat) (d : Bool) (E : Sig) (r s h : Bool) : Sig :=
  fun x => cubic r s h (E x) (phaseBit σ d i x) (phaseBit σ d j x) (phaseBit σ d q x)

theorem phaseBit.move (σ : State145) (d : Bool) (i : Nat) (x z : Bits) :
    phaseBit σ d i (xorDir x z) = xor (phaseBit σ d i x) (z i) := by
  simp [phaseBit,signBit,xorDir]

theorem phaseBit.affine (σ : State145) (d : Bool) (i : Nat) :
    Affine σ.Dom (phaseBit σ d i) :=
  ⟨_,coordinateEvaluation_boolLinear i,Same.of_phase (b := xor d (σ.sign i))
    (fun _ _ => by simp [phaseBit,signBit,xorDir])⟩

private theorem scale_affine (h : Affine σ.Dom t) (b : Bool) :
    Affine σ.Dom (fun x => b && t x) := by
  cases b
  · exact ⟨fun _ => false,⟨rfl,fun _ _ => rfl⟩,Same.refl _ _⟩
  simpa

theorem offset3.affine (he : Affine σ.Dom E) :
    Affine σ.Dom (offset3 σ i j q d E r s h) :=
  he.xor ((scale_affine (phaseBit.affine _ _ _) _).xor
    ((scale_affine (phaseBit.affine _ _ _) _).xor (scale_affine (phaseBit.affine _ _ _) _)))

theorem offset3.decode (σ : State145) (i j q : Nat) (d : Bool) (E : Sig) (r s h : Bool) (x : Bits) :
    E x = cubic r s h (offset3 σ i j q d E r s h x)
      (phaseBit σ d i x) (phaseBit σ d j x) (phaseBit σ d q x) := by
  simp [offset3,cubic]

def CubeWeights (σ : State145) (t : Sig) (u i j q : Nat) (d : Bool) (E : Sig)
    (r s h : Bool) : Prop :=
  ∀ x, σ.Dom x → ∀ A B C : Bool, ∃ y, σ.Dom y ∧ t y = t x ∧
    (∀ l ∈ σ.Re, l ∉ [u,i,j,q] → y l = x l) ∧
    phaseBit σ d i y = A ∧ phaseBit σ d j y = B ∧ phaseBit σ d q y = C ∧
    E y = cubic r s h (offset3 σ i j q d E r s h x) A B C

private theorem weighted (hf : FlipPair τ i u) (hl : BoolLinearForm l) :
    ∃ r : Bool, ∀ b : Bool, ∃ w, Shift τ w ∧ w i = b ∧ l w = (r && b) ∧
      ∀ t ∈ τ.Re, t ≠ i → t ≠ u → w t = false := by
  obtain ⟨z,hz,zi,_,rest⟩ := hf
  refine ⟨l z,?_⟩
  rintro (_|_)
  · exact ⟨fun _ => false,⟨[],by funext t; simp [spanShift_nil_right37]⟩,rfl,
      by simp [hl.zero],fun _ _ _ _ => rfl⟩
  exact ⟨_,hz,zi,by simp,rest⟩

theorem FullFace.weights (f : FullFace σ τ t b) (ht : BoolLinearForm t)
    (hf : IndependentFour τ u i j q) (he : Affine σ.Dom E) (d : Bool) :
    ∃ r s h, CubeWeights σ t u i j q d E r s h := by
  obtain ⟨l,hl,el⟩ := he
  obtain ⟨r,rr⟩ := weighted hf.left hl
  obtain ⟨s,rs⟩ := weighted hf.right hl
  obtain ⟨h,rh⟩ := weighted hf.third hl
  obtain ⟨W,hw⟩ := hf.group
  have hn := hw.nodup_iff.mp f.clean.normal.Renodup
  have mi : i ∈ τ.Re := hw.mem_iff.mpr (by simp)
  have mj : j ∈ τ.Re := hw.mem_iff.mpr (by simp)
  have mq : q ∈ τ.Re := hw.mem_iff.mpr (by simp)
  simp at hn
  refine ⟨r,s,h,?_⟩
  intro v hv A B C
  obtain ⟨x,hx,xi,lx,rx⟩ := rr (xor (phaseBit σ d i v) A)
  obtain ⟨y,hy,yj,ly,ry⟩ := rs (xor (phaseBit σ d j v) B)
  obtain ⟨z,hz,zq,lz,rz⟩ := rh (xor (phaseBit σ d q v) C)
  have shift := hx.add (hy.add hz)
  have dom := dom_translate hv (shift.lift f.sub.dom)
  refine ⟨_,dom,by rw [ht.map_xor,f.zero shift,Bool.xor_false],?_,?_,?_,?_,?_⟩
  · intro l hl nl
    have old := f.perm.mem_iff.mp hl
    simp at nl
    simp [xorDir,rx l old nl.2.1 nl.1,ry l old nl.2.2.1 nl.1,rz l old nl.2.2.2 nl.1]
  · simp [phaseBit.move,xorDir,xi,ry _ mi (by grind) (by grind),rz _ mi (by grind) (by grind)]
  · simp [phaseBit.move,xorDir,yj,rx _ mj (by grind) (by grind),rz _ mj (by grind) (by grind)]
  · simp [phaseBit.move,xorDir,zq,rx _ mq (by grind) (by grind),ry _ mq (by grind) (by grind)]
  obtain ⟨e,ph⟩ := el.phase
  have id (r s h A B C X Y Z D : Bool) :
      xor D (xor (r && xor X A) (xor (s && xor Y B) (h && xor Z C))) =
        cubic r s h (cubic r s h D X Y Z) A B C := by
    cases r <;> cases s <;> cases h <;> simp [cubic,Bool.xor_left_comm,Bool.xor_comm]
  rw [offset3,ph _ dom,ph _ hv,hl.map_xor,hl.map_xor,hl.map_xor,lx,ly,lz,← Bool.xor_assoc]
  exact id _ _ _ _ _ _ _ _ _ _

/-! ## Quartet sums on the other side of a full face -/

namespace FullFace
variable (f : FullFace σ τ t b)
include f

omit f in
theorem transit (ht : BoolLinearForm t) (hp : p ∈ σ.Fp) (ho : t (σ.dir p) = true)
    (hx : σ.Dom x) : σ.Dom (xorDir x (σ.dir p)) ∧ t (xorDir x (σ.dir p)) = !t x :=
  ⟨dom_translate hx (generator σ hp),by rw [ht.map_xor,ho,Bool.xor_true]⟩

theorem opposite_fourth (ht : BoolLinearForm t) (hp : p ∈ σ.Fp) (ho : t (σ.dir p) = true)
    (hf : IndependentFour τ u i j q) (hx : σ.Dom x) (bx : t x = !b) :
    signBit σ x u = fourth (Comparison.reversed σ p u i j q)
      (signBit σ x i) (signBit σ x j) (signBit σ x q) := by
  obtain ⟨hy,by'⟩ := transit ht hp ho hx
  have hh := hf.fourth_eq ((f.dom _).mpr ⟨hy,by rw [by',bx,Bool.not_not]⟩)
  obtain ⟨W,hw⟩ := hf.group
  have step (l) (hl : l ∈ u::i::j::q::W) :
      signBit τ (xorDir x (σ.dir p)) l = xor (signBit σ x l) (σ.dir p l) := by
    simp [signBit,xorDir,f.signs _ (hw.mem_iff.mpr hl)]
  rw [step u (by simp),step i (by simp),step j (by simp),step q (by simp)] at hh
  have id (a b c d e f g h : Bool)
      (he : xor a e = fourth true (xor b f) (xor c g) (xor d h)) :
      a = fourth (!(xor e (xor f (xor g h)))) b c d := by
    rw [← fourth.shift, ← he]
    simp
  exact id _ _ _ _ _ _ _ _ hh

theorem opposite_sum (ht : BoolLinearForm t) (hp : p ∈ σ.Fp) (ho : t (σ.dir p) = true)
    (hf : IndependentFour τ u i j q) (perm : σ.Re.Perm (u::i::j::q::W))
    (hx : σ.Dom x) (bx : t x = !b) (d : Bool) :
    target σ x = true ↔
      (fourSum (Comparison.reversed σ p u i j q) (phaseBit σ d i x) (phaseBit σ d j x)
        (phaseBit σ d q x) + signZ d * (bias σ + (W.map (term σ x)).sum)) % 3 = 0 := by
  rw [target_iff (inst11_of_inst37 f.inst),sum_map_perm_int145 _ perm]
  have sum : term σ x u + (term σ x i + (term σ x j + term σ x q)) =
      fourSum (Comparison.reversed σ p u i j q) (signBit σ x i) (signBit σ x j) (signBit σ x q) := by
    simp only [term,f.opposite_fourth ht hp ho hf hx bx,fourSum]
  simp only [List.map_cons,List.sum_cons,phaseBit,fourSum.flip,← sum]
  rcases signZ_pm d with hh|hh <;> rw [hh] <;> omega

theorem common_phase (ht : BoolLinearForm t) (hp : p ∈ σ.Fp) (ho : t (σ.dir p) = true)
    (hs : W ⊆ σ.Re) (nd : W.Nodup) (len : 2 ≤ W.length) (he : Affine σ.Dom E) :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧ t x = !b ∧ t y = !b ∧ E x = E y ∧
      (W.map (term σ x)).sum % 3 ≠ (W.map (term σ y)).sum % 3 := by
  have move (x) (hx : τ.Dom x) : σ.Dom (xorDir x (σ.dir p)) ∧ t (xorDir x (σ.dir p)) = !b := by
    obtain ⟨hv,eq⟩ := (f.dom _).mp hx
    rw [← eq];exact transit ht hp ho hv
  have aff : Affine τ.Dom (fun x => E (xorDir x (σ.dir p))) := by
    obtain ⟨l,hl,same⟩ := he
    obtain ⟨d,hd⟩ := same.phase
    refine ⟨_,hl,Same.of_phase (b := xor d (l (σ.dir p))) ?_⟩
    intro x hx
    rw [hd _ (move _ hx).1,hl.map_xor]
    simp [Bool.xor_comm,Bool.xor_left_comm]
  obtain ⟨x,y,hx,hy,eq,ne⟩ := signs_same_phase f.clean (W := W)
    (fun _ hw => f.perm.mem_iff.mp (hs hw)) nd len (xorDir σ.sign (σ.dir p)) aff
  have id (v) : term σ (xorDir v (σ.dir p)) = signed (xorDir σ.sign (σ.dir p)) v := by
    funext l
    simp [term,signBit,signed,xorDir,Bool.xor_left_comm,Bool.xor_comm]
  exact ⟨_,_,(move _ hx).1,(move _ hy).1,(move _ hx).2,(move _ hy).2,eq,by rwa [id,id]⟩

end FullFace

/-! ## Two visible outputs must separate all contributions at one phase -/

def inCube (F : Bool → CodeBit) (r s h e : Bool) : CodeBit :=
  fun x a b => F (cubic r s h e x a b) x a b

def readsResidue (k : Int) (s : Bool) (F G : CodeBit) : Prop :=
  ∀ i j q x y z, F i j q = F x y z → G i j q = G x y z →
    ((fourSum s i j q + k) % 3 = 0 ↔ (fourSum s x y z + k) % 3 = 0)

def codeLine (σ : State145) (i j q : Nat) (d : Bool) (E : Sig) (F : Bool → CodeBit) : Sig :=
  fun x => F (E x) (phaseBit σ d i x) (phaseBit σ d j x) (phaseBit σ d q x)

def CubeCode (σ : State145) (t : Sig) (b : Bool) (u i j q : Nat)
    (d : Bool) (E : Sig) (F G : Bool → CodeBit) : Prop :=
  ∀ x y, σ.Dom x → σ.Dom y → t x = !b → t y = !b →
    (∀ l ∈ σ.Re, l ∉ [u,i,j,q] → x l = y l) →
    codeLine σ i j q d E F x = codeLine σ i j q d E F y →
    codeLine σ i j q d E G x = codeLine σ i j q d E G y → target σ x = target σ y

theorem readsResidue.both {k m : Int} {J K : CodeBit}
    (hk : readsResidue k s J K) (hm : readsResidue m s J K) (ne : k % 3 ≠ m % 3) :
    Distinguishes s J K := by
  intro i j q x y z he hf
  apply fourSum.mod_eq
  by_cases eq : k % 3 = (fourSum s i j q + fourSum s x y z - 0) % 3
  · apply separate_residues _ _ 0 m (by rwa [← eq,ne_comm])
    simpa using hm i j q x y z he hf
  apply separate_residues _ _ 0 k eq
  simpa using hk i j q x y z he hf

namespace CubeCode
variable (hc : CubeCode σ t b u i j q d E F G)
include hc

theorem observes (f : FullFace σ τ t b) (ht : BoolLinearForm t) (hp : p ∈ σ.Fp)
    (ho : t (σ.dir p) = true) (hf : IndependentFour τ u i j q)
    (perm : σ.Re.Perm (u::i::j::q::W)) (wt : CubeWeights σ t u i j q d E r s h)
    (hx : σ.Dom x) (bx : t x = !b) :
    let e := offset3 σ i j q d E r s h x
    readsResidue (signZ d * (bias σ + (W.map (term σ x)).sum))
      (Comparison.reversed σ p u i j q) (inCube F r s h e) (inCube G r s h e) := by
  intro e A B C D L M he hf'
  obtain ⟨y,hy,ty,ry,iy,jy,qy,ey⟩ := wt x hx A B C
  obtain ⟨z,hz,tz,rz,iz,jz,qz,ez⟩ := wt x hx D L M
  have eq := hc y z hy hz (ty.trans bx) (tz.trans bx)
    (fun l hl ne => (ry l hl ne).trans (rz l hl ne).symm)
    (by simpa only [inCube,e,codeLine,iy,jy,qy,ey,iz,jz,qz,ez] using he)
    (by simpa only [inCube,e,codeLine,iy,jy,qy,ey,iz,jz,qz,ez] using hf')
  have nd := List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from perm.nodup_iff.mp f.inst.normal.Renodup)
  have rest (v : Bits) (rv : ∀ l ∈ σ.Re, l ∉ [u,i,j,q] → v l = x l) :
      W.map (term σ v) = W.map (term σ x) := by
    apply List.map_congr_left
    intro l hl
    have old := perm.mem_iff.mpr (show l ∈ u::i::j::q::W by simp [hl])
    exact congrArg signZ ((signBit_eq σ l).mpr (rv l old (fun e => nd.2.2 _ e _ hl rfl)))
  rw [Bool.eq_iff_iff,f.opposite_sum ht hp ho hf perm hy (ty.trans bx) d,
    f.opposite_sum ht hp ho hf perm hz (tz.trans bx) d,iy,jy,qy,iz,jz,qz,rest y ry,rest z rz] at eq
  exact eq

theorem common (f : FullFace σ τ t b) (ht : BoolLinearForm t) (hp : p ∈ σ.Fp)
    (ho : t (σ.dir p) = true) (hf : IndependentFour τ u i j q)
    (len : 6 ≤ σ.Re.length) (he : Affine σ.Dom E) (wt : CubeWeights σ t u i j q d E r s h) :
    ∃ e, Distinguishes (Comparison.reversed σ p u i j q)
      (inCube F r s h e) (inCube G r s h e) := by
  obtain ⟨W,hw⟩ := hf.group
  have perm := f.perm.trans hw
  have nd := List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from perm.nodup_iff.mp f.inst.normal.Renodup)
  obtain ⟨x,y,hx,hy,bx,by',eq,ne⟩ := f.common_phase ht hp ho (W := W)
    (fun _ hw => perm.mem_iff.mpr (by simp [hw])) nd.2.1
    (by rw [perm.length_eq] at len;simp at len;omega)
    (offset3.affine (i := i) (j := j) (q := q) (d := d) (r := r) (s := s) (h := h) he)
  have ry := hc.observes f ht hp ho hf perm wt hy by'
  dsimp only at ry
  rw [← eq] at ry
  refine ⟨_,(hc.observes f ht hp ho hf perm wt hx bx).both ry ?_⟩
  rcases signZ_pm d with hh|hh <;> rw [hh] <;> omega

end CubeCode

end KnuthChart
