import KnuthConjecture.Network.PrivateBypass

set_option autoImplicit false

/-! # The strict bound for a binary choice on the remaining signs -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {q i j u : Nat} {b : Bool} {W : List Nat} {α : Int}

namespace IndependentFour
variable (hf : IndependentFour σ u i j q)
include hf

theorem keep_one (hi : Inst37 σ) (hw : σ.Re.Perm (u::i::j::q::W)) :
    ∃ τ, Inst11 τ ∧ τ.Fp.length + 2 = σ.Fp.length ∧ Coordinates τ (q::W) ∧
      (∀ x, τ.Dom x → σ.Dom x) ∧
      ∀ z, Shift σ z → ∃ w, Shift τ w ∧ ∀ t ∈ q::W, w t = z t := by
  have hn := hw.nodup_iff.mp hi.normal.Renodup
  have mi : i ∈ σ.Re := hw.mem_iff.mpr (by simp)
  have old : q::W ⊆ σ.Re := fun _ h => hw.mem_iff.mpr (by simp [h])
  have nd := List.nodup_append.mp
    (show ([u,i,j,q] ++ W).Nodup from hn)
  have sub := (List.nodup_append.mp (show ([u,i,j] ++ (q::W)).Nodup from hn)).2.1
  simp at hn
  obtain ⟨x,hx,xi,_,_⟩ := hf.left
  obtain ⟨y,hy,yj,_,ry⟩ := hf.right
  obtain ⟨η,he,de,ee,se⟩ := impose (inst11_of_inst37 hi) hx (coordinateEvaluation_boolLinear i)
    xi (σ.sign i)
  have hy' := (se _).mpr ⟨hy,ry _ mi (by grind) (by grind)⟩
  obtain ⟨τ,ht,dt,et,_⟩ := impose he hy' (coordinateEvaluation_boolLinear j) yj (σ.sign j)
  have dom (x) : τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = false ∧ signBit σ x j = false := by
    rw [et,ee];simp [signBit,xorDir,and_assoc];grind
  have ext (z) (hz : Shift σ z) : ∃ w, Shift τ w ∧ ∀ t ∈ q::W, w t = z t := by
    have hc := dom_translate ((dom _).mp (base τ)).1 hz
    obtain ⟨v,hv,vi,vj,vq,rest⟩ := hf.choose hi hc false false (signBit σ (xorDir τ.x0 z) q)
    refine ⟨_,difference_direction (base τ) ((dom v).mpr ⟨hv,vi,vj⟩),?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl|e
    · simp [xorDir,(signBit_eq σ _).mp vq]
    simp [xorDir,rest _ (old hl) (fun d => nd.2.2 _ d _ e rfl)]
  refine ⟨τ,ht,by omega,Coordinates.of_extension hi sub old ?_ ext,
    fun x e => ((dom _).mp e).1,ext⟩
  intro z hz zero
  obtain ⟨hx,xi,xj⟩ := (dom _).mp (base τ)
  obtain ⟨hy,yi,yj⟩ := (dom _).mp (dom_translate (base τ) hz)
  have zu := hf.fourth_eq hx
  have zv := hf.fourth_eq hy
  rw [xi,xj] at zu
  rw [yi,yj,show signBit σ (xorDir τ.x0 z) q = signBit σ τ.x0 q by
    simp [signBit,xorDir,zero q List.mem_cons_self]] at zv
  have fixed (l) (eq : signBit σ τ.x0 l = signBit σ (xorDir τ.x0 z) l) : z l = false := by
    have := (signBit_eq σ _).mp eq
    cases e : z l <;> simp [xorDir,e] at this ⊢
  apply (hz.lift (fun _ hx => ((dom _).mp hx).1)).zero_of_real hi
  intro l hl
  rcases List.mem_cons.mp (hw.mem_iff.mp hl) with rfl|hm
  · exact fixed _ (zu.trans zv.symm)
  rcases List.mem_cons.mp hm with rfl|hm
  · exact fixed _ (xi.trans yi.symm)
  rcases List.mem_cons.mp hm with rfl|hm
  · exact fixed _ (xj.trans yj.symm)
  exact zero _ hm

end IndependentFour

/-! ## The strict price for a two-way choice on the remaining signs -/

structure BinaryTest (σ τ : State145) (W : List Nat) (q : Nat) (α : Int) : Prop where
  clean : Inst37 τ
  price : phi11 τ = phi11 σ - 6
  names : τ.S = q :: W
  sub : ∀ x, τ.Dom x → σ.Dom x
  answer : ∀ x, target τ x = true ↔
    ((if x q then α else 0) + (W.map (term σ x)).sum) % 3 = 0
  strict : Strict τ

theorem IndependentFour.binary (hf : IndependentFour σ u i j q)
    (hi : Inst37 σ) (hw : σ.Re.Perm (u::i::j::q::W)) (hb : Balanced σ)
    (big : 18 ≤ phi11 σ) (index : σ.Re.length + 4 ≤ 2 * σ.Fp.length)
    (ih : Below Sharp σ) (ne : α % 3 ≠ 0) : ∃ τ, BinaryTest σ τ W q α := by
  obtain ⟨ρ,hr,rank,co,sub,ext⟩ := hf.keep_one hi hw
  obtain ⟨d,hd⟩ : ∃ d, signZ d % 3 = α % 3 := by
    by_cases h : α % 3 = 1
    · exact ⟨false,h.symm⟩
    exact ⟨true,by simp [signZ];omega⟩
  let s : Bits := fun i => if i = q then d else σ.sign i
  obtain ⟨τ,pr⟩ := co.present hr s (-α)
  have size := hw.length_eq
  simp only [List.length_cons] at size
  have hp : phi11 τ = phi11 σ - 6 := by
    rw [pr.phi,phi11,hi.noAux,List.length_cons];omega
  have ht := pr.clean (by omega)
  refine ⟨τ,ht,hp,pr.names,fun x e => sub _ ((pr.points _).mp e),?_,?_⟩
  · intro x
    have same : W.map (fun i => signZ (xor (s i) (x i))) = W.map (term σ x) :=
      List.map_congr_left fun i h => by
        simp [term,signBit,xorDir,s,show i ≠ q from fun e => (List.nodup_cons.mp co.nd).1 (e ▸ h)]
    rw [pr.test,List.map_cons,List.sum_cons,same,show s q = d from ite_eq_left rfl]
    cases he : x q <;> cases d <;> simp [signZ] at hd ⊢ <;> omega
  obtain ⟨y,hy,comp⟩ := balanced_flip (inst11_of_inst37 hi) hb
  obtain ⟨z,hz,eq⟩ := ext y hy
  have hz := pr.shift.mpr hz
  have flip (l) (hl : l ∈ τ.Re) : z l = true := by
    rw [pr.real] at hl
    exact (eq _ hl).trans (comp _ (hw.mem_iff.mpr (by simp [hl])))
  have free := free_of_flip hz flip
  have bias : ¬Balanced τ := fun h => by
    have := pr.constant
    have : bias τ % 3 = 0 := h.1
    omega
  have := pr.rank
  by_cases high : 16 ≤ phi11 τ
  · exact ih _ ht (by omega) high free bias
  have := pr.real
  have : τ.Re.length = W.length + 1 := by rw [pr.real,List.length_cons]
  have eq := phi_le (inst11_of_inst37 ht)
  have ep : phi11 τ = 6 * (τ.Fp.length : Int) - 2 * τ.Re.length := by
    rw [phi11,ht.noAux];omega
  by_cases small : τ.Fp.length = 3
  · exact three_independent ht small (by omega) bias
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
    bias ((aligned_fourteen ht (by omega) len no hn).balanced ht free)

end KnuthChart
