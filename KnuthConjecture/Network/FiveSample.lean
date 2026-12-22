import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.BinaryTest

set_option autoImplicit false

/-! # Sampling two assignments of five signs -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {x z : Bits} {q i j u : Nat} {W X P T : List Nat} {e c : Nat}
    {d : Bool} {α : Int} {χ : Bits → Bits}

theorem IndependentFour.assign (hf : IndependentFour σ u i j q) (hi : Inst37 σ)
    (hx : σ.Dom x) (eq : parityOver [u,i,j,q] z = true) :
    ∃ y, σ.Dom y ∧ (∀ t ∈ [u,i,j,q], signBit σ y t = z t) ∧
      ∀ t ∈ σ.Re, t ∉ [u,i,j,q] → y t = x t := by
  obtain ⟨y,hy,yi,yj,yq,rest⟩ := hf.choose hi hx (z i) (z j) (z q)
  have he := hf.fourth_eq hy
  rw [yi,yj,yq] at he
  refine ⟨y,hy,?_,rest⟩
  have id : ∀ a b c d : Bool, xor a (xor b (xor c d)) = true → fourth true b c d = a := by
    intro a b c d h
    rw [Bool.xor_comm a] at h
    rw [fourth, Bool.xor_comm true]
    exact (xor_move _ _ _).mp h.symm
  simp only [parityOver,List.foldr_cons,List.foldr_nil,Bool.xor_false] at eq
  have yu := he.trans (id _ _ _ _ eq)
  intro t ht
  simp at ht
  rcases ht with rfl|rfl|rfl|rfl <;> assumption

structure FiveSigns (σ τ : State145) (X W : List Nat) (q i : Nat) (d : Bool) : Prop where
  inst : Inst37 σ
  clean : Inst37 τ
  section_perm : τ.Re.Perm (X ++ W)
  perm : σ.Re.Perm (q :: (X ++ W))
  four : ∃ u v w c, X = [u,v,w,c] ∧ IndependentFour τ u v w c
  member : i ∈ X
  face : SignCut σ τ q (!d)
  pair : FlipPair σ q i
  signs : ∀ l ∈ τ.Re, τ.sign l = σ.sign l
  bias_eq : (bias σ + signZ (!d)) % 3 = 0
  balanced : Balanced τ
  price : phi11 τ = phi11 σ - 4
  big : 18 ≤ phi11 τ
  index : τ.Re.length + 4 ≤ 2 * τ.Fp.length
  large : 4 < τ.Re.length
  ih : Below Sharp τ

namespace FiveSigns
variable (h : FiveSigns σ τ X W q i d)
include h

theorem nd : ((q::X) ++ W).Nodup := h.perm.nodup_iff.mp h.inst.normal.Renodup

theorem names : (q::X).Nodup := (List.nodup_append.mp h.nd).1

theorem size : X.length = 4 := by
  obtain ⟨_,_,_,_,rfl,_⟩ := h.four
  rfl

theorem nonempty : W ≠ [] := by
  have := h.large
  rw [h.section_perm.length_eq,List.length_append,h.size] at this
  intro e;rw [e] at this;simp at this

theorem rest (hl : e ∈ W) : e ∈ τ.Re ∧ e ∉ q::X :=
  ⟨h.section_perm.mem_iff.mpr (List.mem_append_right _ hl),
    fun he => (List.nodup_append.mp h.nd).2.2 _ he _ hl rfl⟩

theorem ix (hl : e ∈ X) : e ∈ τ.Re ∧ e ≠ q :=
  ⟨h.section_perm.mem_iff.mpr (List.mem_append_left _ hl),
    fun eq => (List.nodup_cons.mp h.names).1 (eq ▸ hl)⟩

theorem split (hl : e ∈ σ.Re) : e ∈ q::X ∨ e ∈ W :=
  List.mem_append.mp (show e ∈ (q::X) ++ W from h.perm.mem_iff.mp hl)

theorem section_point (hx : τ.Dom x) (hz : parityOver X z = true) :
    ∃ y, τ.Dom y ∧ (∀ t ∈ X, signBit σ y t = z t) ∧ ∀ t ∈ W, y t = x t := by
  obtain ⟨u,v,w,c,rfl,hf⟩ := h.four
  obtain ⟨y,hy,eq,rest⟩ := hf.assign h.clean hx hz
  refine ⟨y,hy,fun l hl => ?_,fun l hl => rest _ (h.rest hl).1
    (fun e => (h.rest hl).2 (List.mem_cons_of_mem q e))⟩
  simpa only [signBit,xorDir,h.signs l (h.ix hl).1] using eq _ hl

theorem point (hx : τ.Dom x) (hz : parityOver (q::X) z = d) :
    ∃ y, σ.Dom y ∧ (∀ t ∈ q::X, signBit σ y t = z t) ∧ ∀ t ∈ W, y t = x t := by
  change xor (z q) (parityOver X z) = d at hz
  by_cases eq : z q = !d
  · have one : parityOver X z = true := by rw [eq] at hz;cases d <;> simpa using hz
    obtain ⟨y,hy,vals,rest⟩ := h.section_point hx one
    obtain ⟨hy,hq⟩ := (h.face _).mp hy
    refine ⟨_,hy,?_,rest⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl|e
    · exact hq.trans eq.symm
    exact vals _ e
  have on : z q = d := by cases d <;> simpa using eq
  have zero : parityOver X z = false := Bool.xor_right_inj.mp (hz.trans (by simp [on]))
  have nd := (List.nodup_cons.mp h.names).2
  have unit : parityOver X (unitDir i) = true := by
    rw [par_perm (List.perm_cons_erase h.member)]
    change xor (unitDir i i) (parityOver (X.erase i) (unitDir i)) = true
    rw [parityOver_unitDir_not_mem _ _ nd.not_mem_erase,unitDir_self];rfl
  have he : parityOver X (xorDir z (unitDir i)) = true := by
    unfold xorDir
    rw [parityOver_xor,zero,unit];rfl
  obtain ⟨y,hy,vals,rest⟩ := h.section_point hx he
  obtain ⟨hy,hq⟩ := (h.face _).mp hy
  obtain ⟨v,hv,vq,vi,other⟩ := h.pair
  have tr (t) : signBit σ (xorDir y v) t = xor (signBit σ y t) (v t) := by
    simp [signBit,xorDir]
  refine ⟨_,dom_translate hy hv,?_,?_⟩
  · intro l hl
    rw [tr]
    rcases List.mem_cons.mp hl with rfl|e
    · simp [hq,vq,on]
    rw [vals _ e]
    by_cases ne : l = i
    · simp [ne,xorDir,vi,unitDir]
    have old := h.perm.mem_iff.mpr (List.mem_cons_of_mem q (List.mem_append_left W e))
    simp [xorDir,unitDir,ne,other _ old (h.ix e).2 ne]
  intro l hl
  have old := h.perm.mem_iff.mpr (List.mem_cons_of_mem q (List.mem_append_right X hl))
  have no := (h.rest hl).2
  have ni : l ≠ i := fun e => no (List.mem_cons_of_mem q (e.symm ▸ h.member))
  simp [xorDir,other _ old (fun e => no (List.mem_cons.mpr (.inl e))) ni,rest _ hl]

theorem test (hne : α % 3 ≠ 0) : ∃ c ρ, BinaryTest τ ρ W c α := by
  obtain ⟨u,v,w,c,rfl,hf⟩ := h.four
  obtain ⟨ρ,ht⟩ := hf.binary h.clean h.section_perm h.balanced h.big h.index h.ih hne
  exact ⟨_,_,ht⟩

end FiveSigns

/-! ## The three possible residues of a five-sign block -/

def paint (d : Bool) (P : List Nat) : Bits := fun l => if l ∈ P then !d else d

def AtPattern (σ : State145) (V : List Nat) (d : Bool) (P : List Nat) (x : Bits) : Prop :=
  σ.Dom x ∧ ∀ l ∈ V, signBit σ x l = paint d P l

structure Pattern (V P : List Nat) : Prop where
  nd : P.Nodup
  sub : P ⊆ V
  even : P.length = 0 ∨ P.length = 2 ∨ P.length = 4

def patternShift (d : Bool) (P : List Nat) : Int := -(P.length : Int) * (2 * signZ d)

theorem Pattern.nil (V : List Nat) : Pattern V [] := ⟨by simp,by simp,.inl rfl⟩

theorem Pattern.two (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j) : Pattern X [i,j] :=
  ⟨by simp [ne],by simp [hi,hj],.inr (.inl rfl)⟩

theorem Pattern.nonzero (hp : Pattern X P) (ne : P ≠ []) (d : Bool) : patternShift d P % 3 ≠ 0 := by
  have := hp.even
  have : P.length ≠ 0 := by simpa
  cases d <;> simp [patternShift,signZ] <;> omega

private theorem monochrome (V : List Nat) (d : Bool) :
    parityOver V (fun _ => d) = (decide (V.length % 2 = 1) && d) ∧
    (V.map (fun _ => signZ d)).sum = (V.length : Int) * signZ d := by
  induction V with
  | nil => simp [parityOver]
  | cons a V ih =>
    change xor d (parityOver V _) = _ ∧ _
    rw [ih.1,List.map_cons,List.sum_cons,ih.2,List.length_cons]
    refine ⟨?_,by rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_comm]⟩
    cases d <;> simp
    rw [Bool.eq_iff_iff];simp;omega

theorem Pattern.count (hp : Pattern X P) (hx : X.Nodup) (size : X.length = 5) (d : Bool) :
    parityOver X (paint d P) = d ∧
    (X.map (fun l => signZ (paint d P l))).sum = 5 * signZ d + patternShift d P := by
  obtain ⟨V,hv⟩ := split_subset hx hp.nd hp.sub
  have left (l) (hl : l ∈ P) : paint d P l = !d := ite_eq_left hl
  have right (l) (hl : l ∈ V) : paint d P l = d := ite_eq_right fun e =>
    (List.nodup_append.mp (hv.nodup_iff.mp hx)).2.2 _ e _ hl rfl
  have plen := hp.even
  rw [hv.length_eq,List.length_append] at size
  have odd : V.length % 2 = 1 := by omega
  have even : P.length % 2 ≠ 1 := by omega
  have eq (L : List Nat) (c : Bool) (e : ∀ l ∈ L, paint d P l = c) :
      parityOver L (paint d P) = (decide (L.length % 2 = 1) && c) ∧
      (L.map (fun l => signZ (paint d P l))).sum = (L.length : Int) * signZ c :=
    ⟨(par_congr e).trans (monochrome L c).1,
      (congrArg List.sum (List.map_congr_left (fun l hl => congrArg signZ (e l hl)))).trans
        (monochrome L c).2⟩
  rw [par_perm hv,par_append,(eq _ _ left).1,(eq _ _ right).1,
    sum_map_perm_int145 _ hv,List.map_append,List.sum_append,(eq _ _ left).2,(eq _ _ right).2]
  refine ⟨by simp [odd,even],?_⟩
  cases d <;> simp [signZ,patternShift] <;> omega

/-! ## Sampling the two assignments and recovering the strict test -/

structure FiveSample (σ ρ : State145) (X W : List Nat) (d : Bool)
    (P : List Nat) (c : Nat) (χ : Bits → Bits) : Prop where
  inst : Inst37 ρ
  price : phi11 ρ = phi11 σ - 10
  names : ρ.S = c :: W
  strict : Strict ρ
  point : ∀ x, ρ.Dom x → AtPattern σ X d (if x c then P else []) (χ x)
  rest : ∀ x, ρ.Dom x → ∀ t ∈ W, χ x t = x t
  target_eq : ∀ x, ρ.Dom x → target ρ x = target σ (χ x)

namespace FiveSigns
variable (h : FiveSigns σ τ X W q i d)
include h

theorem pattern (hp : Pattern (q::X) P) (hx : τ.Dom x) :
    ∃ z, AtPattern σ (q::X) d P z ∧ ∀ t ∈ W, z t = x t := by
  obtain ⟨z,hz,eq,rest⟩ := h.point hx (hp.count h.names (by simp [h.size]) d).1
  exact ⟨_,⟨hz,eq⟩,rest⟩

theorem answer (hp : Pattern (q::X) P) (hz : AtPattern σ (q::X) d P z)
    (rest : ∀ t ∈ W, z t = x t) :
    target σ z = true ↔ (patternShift d P + (W.map (term τ x)).sum) % 3 = 0 := by
  have eq : (q::X).map (term σ z) = (q::X).map (fun l => signZ (paint d P l)) :=
    List.map_congr_left (fun l hl => congrArg signZ (hz.2 l hl))
  have er : W.map (term σ z) = W.map (term τ x) :=
    List.map_congr_left (fun l hl => by
      simp [term,signBit,xorDir,h.signs _ (h.rest hl).1,rest _ hl])
  have per : σ.Re.Perm ((q::X) ++ W) := h.perm
  rw [target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ per,
    List.map_append,List.sum_append,eq,er,(hp.count h.names (by simp [h.size]) d).2]
  have hb := h.bias_eq
  cases d <;> simp only [signZ,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]
    at hb ⊢ <;> omega

theorem separates (hp : Pattern (q::X) P) (ht : Pattern (q::X) T)
    (ne : patternShift d P % 3 ≠ patternShift d T % 3) :
    ∃ x y, AtPattern σ (q::X) d P x ∧ AtPattern σ (q::X) d T y ∧
      (∀ l ∈ W, x l = y l) ∧ target σ x ≠ target σ y := by
  have sub : W ⊆ τ.Re := fun _ e => (h.rest e).1
  obtain ⟨z,hz,nz⟩ := signs_vary h.clean sub (List.nodup_append.mp h.nd).2.1
    h.nonempty τ.sign (patternShift d P + patternShift d T)
  change (W.map (term τ z)).sum % 3 ≠ _ at nz
  obtain ⟨x,hx,rx⟩ := h.pattern hp hz
  obtain ⟨y,hy,ry⟩ := h.pattern ht hz
  refine ⟨x,y,hx,hy,fun l hl => (rx _ hl).trans (ry _ hl).symm,?_⟩
  intro e
  have hh := Bool.eq_iff_iff.mp e
  rw [h.answer hp hx rx,h.answer ht hy ry] at hh
  exact ne (separate_residues _ _ 0 _ (by simpa using nz) (by simpa using hh))

theorem sample (hp : Pattern (q::X) P) (ne : P ≠ []) :
    ∃ ρ c χ, FiveSample σ ρ (q::X) W d P c χ := by
  obtain ⟨c,ρ,ht⟩ := h.test (hp.nonzero ne d)
  let f (x : Bits) : List Nat := if x c then P else []
  have ok (x) : Pattern (q::X) (f x) := by
    unfold f;split
    · exact hp
    exact .nil _
  have ex (x : Bits) : ∃ z, ρ.Dom x →
      AtPattern σ (q::X) d (f x) z ∧ ∀ t ∈ W, z t = x t := by
    by_cases hx : ρ.Dom x
    · obtain ⟨z,hz⟩ := h.pattern (ok x) (ht.sub _ hx)
      exact ⟨z,fun _ => hz⟩
    exact ⟨x,fun e => (hx e).elim⟩
  let χ (x : Bits) := Classical.choose (ex x)
  have spec (x) (hx : ρ.Dom x) := Classical.choose_spec (ex x) hx
  refine ⟨ρ,c,χ,ht.clean,by rw [ht.price,h.price];omega,ht.names,ht.strict,
    fun x e => (spec x e).1,fun x e => (spec x e).2,?_⟩
  intro x hx
  rw [Bool.eq_iff_iff,ht.answer,h.answer (ok x) (spec _ hx).1 (spec _ hx).2]
  cases e : x c <;> simp [f,e,patternShift]

end FiveSigns

end KnuthChart
