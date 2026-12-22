import KnuthConjecture.Network.ThreeMatching
import KnuthConjecture.Network.ThreeTable

set_option autoImplicit false

/-! # The common gate of each pair and balance at index three -/

namespace KnuthNet.Three

open KnuthMatrix KnuthChart TableSearch

variable {σ : State145} {n : Net} {a : Nat → Nat} {G : Program}
  {o i j r s d t u v w : Nat} {b c : Bool} {V : Values}

private theorem balance (hc : Oriented σ b c) {p q r : Bool}
    (h : ((if c then 1 else 0) + signZ (xor b p) + signZ (xor b q) + signZ (xor b r)) % 3 = 0) :
    (bias σ + signZ p + signZ q + signZ r) % 3 = 0 := by
  cases b <;> cases c <;> cases p <;> cases q <;> cases r <;>
    simp [Oriented, signZ] at h hc ⊢ <;> omega

theorem Reading.five_match (h : Reading σ n a G V o)
    (hp : σ.Re.Perm (u :: v :: n.X.map a)) (hb : (n.X.map a).Perm [i,j,r,s,t])
    (hu : Relates σ [u,i,j]) (hv : Relates σ [v,r,s]) :
    Together n.X a G o i j := by
  have he := hp.trans ((hb.cons _).cons _)
  have hd : n.X.length = 5 := by simpa using hb.length_eq
  have hn : i ≠ j := (List.nodup_cons.mp (List.nodup_cons.mp hu.nd).2).1 ∘
    fun e => List.mem_singleton.mpr e
  obtain ⟨b, c, hc⟩ := orientation σ
  let p := xor b (triple σ u i j)
  let q := xor b (triple σ v r s)
  let A := neg p (column 0 ^^^ column 1)
  let C := neg q (column 2 ^^^ column 3)
  obtain ⟨f, hf⟩ := Restriction.index_list (he.nodup_iff.mp h.inst.normal.Renodup)
    (V := A :: C :: Seven.five) rfl
  have hr : (Seven.signs 0 2 2 p q).Perm (σ.Re.map f) := by
    apply List.Perm.trans _ (he.map f).symm
    rw [hf]
    have pair (x y : Nat) : codeXor [x,y] = x ^^^ y := by simp [codeXor]
    change (neg p (codeXor [column 0, column 1]) ::
      neg q (codeXor [column 2, column 3]) :: Seven.five).Perm _
    rw [pair,pair]
  have ht := hf
  simp only [List.map_cons, List.cons.injEq] at ht
  obtain ⟨fu,fv,ht⟩ := ht
  have ht' : Seven.five.Perm ((n.X.map a).map f) := by
    apply List.Perm.trans _ (hb.map f).symm
    rw [← ht]
    exact .refl _
  simp only [Seven.five, List.map_cons, List.map_nil, List.cons.injEq] at ht
  obtain ⟨fi,fj,fr,fs,_⟩ := ht
  refine (h.check hc hr ht' ?_ hn fi fj hd).2 (five_checked p q c)
  intro k hk x hx hs y hy
  rcases List.mem_cons.mp (hp.mem_iff.mp hy) with rfl | hy
  · exact code_pair hu hx hk hs (hb.mem_iff.mpr (by simp)) (hb.mem_iff.mpr (by simp))
      (by rw [fu,fi,fj])
  rcases List.mem_cons.mp hy with rfl | hy
  · exact code_pair hv hx hk hs (hb.mem_iff.mpr (by simp)) (hb.mem_iff.mpr (by simp))
      (by rw [fv,fr,fs])
  exact hs _ hy

theorem Reading.six_match (h : Reading σ n a G V o)
    (hp : σ.Re.Perm (u :: v :: w :: n.X.map a)) (hb : (n.X.map a).Perm [i,j,r,s,d,t])
    (hu : Relates σ [u,i,j]) (hv : Relates σ [v,r,s]) (hw : Relates σ [w,d,t]) :
    (bias σ + signZ (triple σ u i j) + signZ (triple σ v r s) +
      signZ (triple σ w d t)) % 3 = 0 ∧ Together n.X a G o i j := by
  have he := hp.trans (((hb.cons _).cons _).cons _)
  have hd : n.X.length = 6 := by simpa using hb.length_eq
  have hn : i ≠ j := (List.nodup_cons.mp (List.nodup_cons.mp hu.nd).2).1 ∘
    fun e => List.mem_singleton.mpr e
  obtain ⟨b, c, hc⟩ := orientation σ
  let p := xor b (triple σ u i j)
  let q := xor b (triple σ v r s)
  let z := xor b (triple σ w d t)
  obtain ⟨f, hf⟩ := Restriction.index_list (he.nodup_iff.mp h.inst.normal.Renodup)
    (V := signs p q z) rfl
  have hr : (signs p q z).Perm (σ.Re.map f) := by
    apply List.Perm.trans _ (he.map f).symm
    rw [hf]
  simp only [signs, List.map_cons, List.cons.injEq] at hf
  obtain ⟨fu,fv,fw,ht⟩ := hf
  have ht' : six.Perm ((n.X.map a).map f) := by
    apply List.Perm.trans _ (hb.map f).symm
    rw [← ht]
    exact .refl _
  simp only [six, List.map_cons, List.map_nil, List.cons.injEq] at ht
  obtain ⟨fi,fj,fr,fs,fd,ft,_⟩ := ht
  have row (k) (hk : k < 2048) (x) (hx : σ.Dom x)
      (hs : ∀ l ∈ n.X.map a, oriented σ b x l = (f l).testBit k) :
      ∀ y ∈ σ.Re, oriented σ b x y = (f y).testBit k := by
    intro y hy
    rcases List.mem_cons.mp (hp.mem_iff.mp hy) with rfl | hy
    · exact code_pair hu hx hk hs (hb.mem_iff.mpr (by simp)) (hb.mem_iff.mpr (by simp))
        (by rw [fu,fi,fj])
    rcases List.mem_cons.mp hy with rfl | hy
    · exact code_pair hv hx hk hs (hb.mem_iff.mpr (by simp)) (hb.mem_iff.mpr (by simp))
        (by rw [fv,fr,fs])
    rcases List.mem_cons.mp hy with rfl | hy
    · exact code_pair hw hx hk hs (hb.mem_iff.mpr (by simp)) (hb.mem_iff.mpr (by simp))
        (by rw [fw,fd,ft])
    exact hs _ hy
  obtain ⟨ok, hs⟩ := h.check hc hr ht' row hn fi fj hd
  obtain ⟨hbal, hp'⟩ := six_checked p q z c ok
  exact ⟨balance hc hbal, hs hp'⟩

#print axioms Reading.five_match
#print axioms Reading.six_match

end KnuthNet.Three
