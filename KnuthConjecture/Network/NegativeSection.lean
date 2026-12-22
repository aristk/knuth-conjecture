import KnuthConjecture.Network.TwoRelays

set_option autoImplicit false

/-! # A freely assignable sign in a negative quartet

Making i agree with t gives opposite signs at u and j. They cancel,
so j can be chosen independently. The coefficient at t changes sign.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {W : List Nat} {t u i j : Nat}

structure NegativeSection (σ ρ : State145) (W : List Nat) (i j t : Nat) : Prop where
  clean : Inst37 ρ
  real : ρ.Re = W
  rank : ρ.Fp.length + 2 = σ.Fp.length
  price : phi11 ρ = phi11 σ - 6
  free : TriangleFree ρ
  unbalanced : ¬Balanced ρ
  choose : ∀ x, ρ.Dom x → ∀ d : Bool, ∃ y, σ.Dom y ∧ target ρ x = target σ y ∧
    (∀ l ∈ W, y l = x l) ∧ signBit σ y i = signBit σ y t ∧ y j = d

namespace Quartet

variable (h : Quartet σ W u i j t)
include h

theorem equalize (hp : 16 < phi11 σ) : ∃ η, EqualTriple σ η W u i j := by
  apply h.mobile.equalize h.inst hp h.perm
  intro z hz ho
  simpa [ho _ h.main] using h.relation _ hz

theorem prescribe (x : Bits) (hx : σ.Dom x) (d : Bool) :
    ∃ y, σ.Dom y ∧ (∀ l ∈ W, y l = x l) ∧ signBit σ y i = signBit σ y t ∧ y j = d := by
  obtain ⟨v,hv⟩ := h.mobile.left
  obtain ⟨w,hw⟩ := h.mobile.right
  let c := xor (signBit σ x i) (signBit σ x t)
  let e := xor (x j) d
  obtain ⟨a,ha,hi,_,h1⟩ := FlipPair.select (σ := σ) (i := i) (u := u)
    ⟨_,hv.shift,hv.first,hv.second,hv.rest⟩ c
  obtain ⟨b,hb,hj,_,h2⟩ := FlipPair.select (σ := σ) (i := j) (u := u)
    ⟨_,hw.shift,hw.first,hw.second,hw.rest⟩ e
  have rest (l) (hl : l ∈ W) : xorDir x (xorDir a b) l = x l := by
    obtain ⟨nu,ni,nj⟩ := h.disjoint hl
    simp [xorDir,h1 _ (h.old hl) ni nu,h2 _ (h.old hl) nj nu]
  refine ⟨_,dom_translate hx (ha.add hb),rest,?_,?_⟩
  · rw [(signBit_eq σ t).mpr (rest _ h.main)]
    have hi' := h2 i h.mobile.real.2.1 h.mobile.distinct.2.2 h.mobile.distinct.1
    have eq (s u v : Bool) : xor s (xor u (xor (xor s u) v)) = v := by decide +revert
    simp only [signBit,xorDir,hi,hi',Bool.xor_false,c]
    exact eq _ _ _
  have hj' := h1 j h.mobile.real.2.2 h.mobile.distinct.2.2.symm h.mobile.distinct.2.1
  simp [xorDir,hj,hj',e]

theorem cancel (hp : 16 < phi11 σ) (hu : ¬Balanced σ) (hn : NegativeFour σ u i j t) :
    ∃ ρ, NegativeSection σ ρ W i j t := by
  obtain ⟨η,he⟩ := h.equalize hp
  have coords : Coordinates η W := by
    refine Coordinates.of_extension h.inst (List.nodup_append.mp h.nd).2.1
      (fun _ hl => h.old hl) ?_ he.extend
    intro z hz ho
    exact hz.zero_of_real he.clean (fun l hl => ho _ (he.real ▸ hl))
  let s (l : Nat) := if l = t then !σ.sign l else σ.sign l
  obtain ⟨ρ,pr⟩ := coords.present (inst11_of_inst37 he.clean) s (bias σ)
  have size : phi11 ρ = phi11 σ - 6 := by
    rw [pr.phi,← he.real,← he.price,phi11,he.clean.noAux]
    omega
  have ht := pr.clean (by omega)
  refine ⟨ρ,ht,pr.real,by rw [pr.rank]; exact he.rank,size,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hnt
    obtain ⟨a,b,c,hr⟩ := exists_triple ht hnt
    have old (k) (hk : k ∈ ρ.Re) : k ∈ η.Re := he.real.symm ▸ (pr.real ▸ hk : k ∈ W)
    obtain ⟨p,hp',ne⟩ := he.free he.clean h.free h.perm _ (old _ hr.pair.left) _
      (old _ hr.pair.right) _ (old _ (hr.real _ List.mem_cons_self))
    exact ne (hr.pair.dir (coordinateEvaluation_boolLinear _) (pr.shift.mpr (generator η hp')))
  · intro hb
    obtain ⟨z,hz,hf⟩ := balanced_flip pr.inst hb
    have hz' := pr.shift.mp hz
    have hon := ((he.dom _).mp (dom_translate (base η) hz')).2
    have off := ((he.dom _).mp (base η)).2
    have same {l : Nat} (e1 : signBit σ (xorDir η.x0 z) l = signBit σ (xorDir η.x0 z) u)
        (e2 : signBit σ η.x0 l = signBit σ η.x0 u) : z l = z u := by
      change xor (σ.sign l) (xor (η.x0 l) (z l)) = xor (σ.sign u) (xor (η.x0 u) (z u)) at e1
      rw [← Bool.xor_assoc,← Bool.xor_assoc,show xor (σ.sign l) (η.x0 l) = _ from e2] at e1
      exact Bool.xor_right_inj.mp e1
    have ei := same hon.1 off.1
    have ej := same hon.2 off.2
    have hw := Shift.lift hz' he.sub
    have et := h.relation _ hw
    rw [pr.real] at hf
    have eu : z u = true := by simpa [ei,ej,hf _ h.main] using et
    apply hu
    apply balanced_of_shift (inst11_of_inst37 h.inst) (pr.constant.symm.trans hb.1) hw
    intro l hl
    have := h.perm.mem_iff.mp hl
    simp only [List.mem_cons] at this
    rcases this with rfl | rfl | rfl | hl
    · exact eu
    · exact ei.trans eu
    · exact ej.trans eu
    exact hf _ hl
  intro x hx d
  obtain ⟨y,hy,rest,eq,ej⟩ := h.prescribe x (he.sub _ ((pr.points x).mp hx)) d
  refine ⟨_,hy,?_,rest,eq,ej⟩
  have no : signBit σ y u = !signBit σ y j := by
    have e := hn _ hy
    rw [eq] at e
    have flip (a b c : Bool) : xor a b = xor c (!a) → c = !b := by decide +revert
    exact flip _ _ _ e
  have neg (l) (hl : l ∈ W.erase t) : signZ (xor (s l) (x l)) = term σ y l := by
    obtain ⟨ne,hl⟩ := (List.Nodup.mem_erase_iff (List.nodup_append.mp h.nd).2.1).mp hl
    simp [term,signBit,xorDir,rest _ hl,s,ne]
  have first : signZ (xor (s t) (x t)) = -term σ y t := by
    simp only [term,signBit,xorDir,rest _ h.main,s,ite_eq_left rfl]
    cases σ.sign t <;> cases x t <;> decide
  have contra : term σ y u = -term σ y j := by
    unfold term
    rw [no]
    cases signBit σ y j <;> decide
  apply Bool.eq_iff_iff.mpr
  rw [pr.test,target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ h.perm]
  simp only [List.map_cons,List.sum_cons,sum_map_perm_int145 _ (List.perm_cons_erase h.main),
    List.map_congr_left neg,first,contra,show term σ y i = term σ y t from congrArg signZ eq]
  omega

end Quartet

#print axioms Quartet.cancel

end KnuthChart
