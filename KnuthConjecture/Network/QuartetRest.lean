import KnuthConjecture.Network.SwitchPositive

set_option autoImplicit false

/-! # Removing an independent negative quartet -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {q i j u : Nat} {W : List Nat} {d : Bool}

namespace IndependentFour
variable (hf : IndependentFour σ u i j q)
include hf

theorem restrict_three (hi : Inst37 σ) (d : Bool) :
    ∃ τ, Inst11 τ ∧ τ.Fp.length + 3 = σ.Fp.length ∧
      ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = d ∧ signBit σ x j = d ∧ signBit σ x q = d := by
  obtain ⟨W,hw⟩ := hf.group
  have hn := hw.nodup_iff.mp hi.normal.Renodup
  have mi : i ∈ σ.Re := hw.mem_iff.mpr (by simp)
  have mj : j ∈ σ.Re := hw.mem_iff.mpr (by simp)
  simp at hn
  obtain ⟨x,hx,xi,_,_⟩ := hf.left
  obtain ⟨y,hy,yj,_,ry⟩ := hf.right
  obtain ⟨z,hz,zq,_,rz⟩ := hf.third
  obtain ⟨η,he,de,ee,se⟩ := impose (inst11_of_inst37 hi) hx (coordinateEvaluation_boolLinear i)
    xi (xor (σ.sign i) d)
  have hy' := (se _).mpr ⟨hy,ry _ mi (by grind) (by grind)⟩
  have hz' := (se _).mpr ⟨hz,rz _ mi (by grind) (by grind)⟩
  obtain ⟨ρ,hr,dr,er,sr⟩ := impose he hy' (coordinateEvaluation_boolLinear j) yj (xor (σ.sign j) d)
  have hz'' := (sr _).mpr ⟨hz',rz _ mj (by grind) (by grind)⟩
  obtain ⟨τ,ht,dt,et,_⟩ := impose hr hz'' (coordinateEvaluation_boolLinear q) zq (xor (σ.sign q) d)
  refine ⟨_,ht,by omega,fun x => ?_⟩
  have id (a b c : Bool) : b = xor a c ↔ xor a b = c := by decide +revert
  rw [et,er,ee,id (σ.sign i),id (σ.sign j),id (σ.sign q),and_assoc,and_assoc]
  rfl

theorem restrict_extend (hi : Inst37 σ) (hw : σ.Re.Perm (u::i::j::q::W))
    (dom : ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = d ∧ signBit σ x j = d ∧ signBit σ x q = d)
    (z : Bits) (hz : Shift σ z) : ∃ w, Shift τ w ∧ ∀ l ∈ W, w l = z l := by
  have hx := ((dom _).mp (base τ)).1
  obtain ⟨y,hy,yi,yj,yq,rest⟩ := hf.choose hi (dom_translate hx hz) d d d
  have nd := List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from hw.nodup_iff.mp hi.normal.Renodup)
  refine ⟨_,difference_direction (base τ) ((dom y).mpr ⟨hy,yi,yj,yq⟩),?_⟩
  intro l hl
  have old := hw.mem_iff.mpr (show l ∈ u::i::j::q::W by simp [hl])
  simp [xorDir,rest _ old (fun e => nd.2.2 _ e _ hl rfl)]

theorem restrict_span (hi : Inst37 σ) (hw : σ.Re.Perm (u::i::j::q::W))
    (dom : ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = d ∧ signBit σ x j = d ∧ signBit σ x q = d)
    (z : Bits) (hz : Shift τ z) (zero : ∀ l ∈ W, z l = false) : z = fun _ => false := by
  obtain ⟨hx,xi,xj,xq⟩ := (dom _).mp (base τ)
  obtain ⟨hy,yi,yj,yq⟩ := (dom _).mp (dom_translate (base τ) hz)
  have zu := hf.fourth_eq hx
  have zv := hf.fourth_eq hy
  rw [xi,xj,xq] at zu
  rw [yi,yj,yq] at zv
  have fixed (l) (eq : signBit σ τ.x0 l = signBit σ (xorDir τ.x0 z) l) : z l = false := by
    have := (signBit_eq σ _).mp eq
    cases he : z l <;> simp [xorDir,he] at this ⊢
  apply (hz.lift (fun _ hx => ((dom _).mp hx).1)).zero_of_real hi
  intro l hl
  have := hw.mem_iff.mp hl
  simp at this
  rcases this with rfl|rfl|rfl|rfl|hw
  · exact fixed _ (zu.trans zv.symm)
  · exact fixed _ (xi.trans yi.symm)
  · exact fixed _ (xj.trans yj.symm)
  · exact fixed _ (xq.trans yq.symm)
  exact zero _ hw

end IndependentFour

/-! ## The residual test after removing an independent negative quartet -/

structure QuartetRest (σ τ : State145) (u i j q : Nat) (d : Bool) : Prop where
  clean : Inst37 τ
  rank : τ.Fp.length + 3 = σ.Fp.length
  price : phi11 τ = phi11 σ - 10
  perm : σ.Re.Perm (u::i::j::q::τ.Re)
  dom : ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = d ∧ signBit σ x j = d ∧ signBit σ x q = d
  answer : ∀ x, τ.Dom x → target τ x = target σ x
  change : ∃ z, Shift τ z ∧ ∀ l ∈ τ.Re, z l = true
  biased : ¬Balanced τ

theorem IndependentFour.rest (hf : IndependentFour σ u i j q) (hi : Inst37 σ)
    (hp : 22 ≤ phi11 σ) (hb : Balanced σ) (d : Bool) : ∃ τ, QuartetRest σ τ u i j q d := by
  obtain ⟨W,hw⟩ := hf.group
  have nd := List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from hw.nodup_iff.mp hi.normal.Renodup)
  have old : W ⊆ σ.Re := fun _ h => hw.mem_iff.mpr (by simp [h])
  obtain ⟨η,he,rank,dom⟩ := hf.restrict_three hi d
  have extend := hf.restrict_extend hi hw dom
  have co : Coordinates η W :=
    Coordinates.of_extension hi nd.2.1 old (hf.restrict_span hi hw dom) extend
  obtain ⟨τ,ht⟩ := co.present he σ.sign (bias σ + 2 * signZ d)
  have price : phi11 τ = phi11 σ - 10 := by
    rw [ht.phi,phi11,hi.noAux,hw.length_eq]
    simp;omega
  refine ⟨_,ht.clean (by omega),by rw [ht.rank];exact rank,price,by rw [ht.real];exact hw,
    fun x => (ht.points _).trans (dom _),?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx',xi,xj,xq⟩ := (dom _).mp ((ht.points _).mp hx)
    have sum := hf.total hx'
    simp [sides,xi,xj,xq,major] at sum
    rw [Bool.eq_iff_iff,ht.test,target_iff (inst11_of_inst37 hi),sum_map_perm_int145 _ hw]
    simp only [List.map_cons,List.sum_cons]
    change (bias σ + 2 * signZ d + (W.map (term σ x)).sum) % 3 = 0 ↔ _
    omega
  · obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 hi) hb
    obtain ⟨w,hh,eq⟩ := extend _ hz
    rw [ht.real]
    exact ⟨_,ht.shift.mpr hh,fun l hl => (eq l hl).trans (hf _ (old hl))⟩
  intro bal
  have hc := ht.constant
  have hs : bias σ % 3 = 0 := hb.1
  have hy : bias τ % 3 = 0 := bal.1
  rcases signZ_pm d with eq|eq <;> omega

theorem QuartetRest.strict (h : QuartetRest σ τ u i j q d) (ih : Below Sharp σ)
    (big : 22 ≤ phi11 σ) (index : σ.Re.length + 5 ≤ 2 * σ.Fp.length) : Strict τ := by
  obtain ⟨z,hz,flip⟩ := h.change
  have free := free_of_flip hz flip
  have := h.price
  have := h.rank
  by_cases high : 16 ≤ phi11 τ
  · exact ih _ h.clean (by omega) high free h.biased
  rw [h.perm.length_eq] at index
  simp only [List.length_cons] at index
  have eq := phi_le (inst11_of_inst37 h.clean)
  have ep : phi11 τ = 6 * (τ.Fp.length : Int) - 2 * τ.Re.length := by
    rw [phi11,h.clean.noAux];omega
  by_cases small : τ.Fp.length = 3
  · exact three_independent h.clean small (by omega) h.biased
  have len : τ.Re.length = 5 := by omega
  have no : ¬Relates τ τ.Re := by
    intro rel
    have hh := rel.direction hz
    have all (L : List Nat) (le : L.length = 5) (eq : ∀ t ∈ L, z t = true) :
        parityOver L z = true := by
      match L with
      | [a,b,c,d,e] => simp [parityOver,eq a (by simp),eq b (by simp),eq c (by simp),
          eq d (by simp),eq e (by simp)]
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at le
    exact Bool.false_ne_true (hh.symm.trans (all _ len flip))
  exact Classical.byContradiction fun hn =>
    h.biased ((aligned_fourteen h.clean (by omega) len no hn).balanced h.clean free)

end KnuthChart
