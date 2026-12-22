import KnuthConjecture.Network.SevenMoveBasis
import KnuthConjecture.Network.SixReduction

set_option autoImplicit false

/-! # Reading the two additional signs in the original network -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

open TableSearch

variable {σ : State145} {B A C : List Nat} {u v : Nat} {x : Bits}
variable {n : Net} {a : Nat → Nat}

private theorem remaining (hi : Inst37 σ)
    (hn : B.Nodup) (hs : ∀ i ∈ B, i ∈ σ.Re) (hl : σ.Re.length = B.length + 2) :
    ∃ u v, σ.Re.Perm (u :: v :: B) := by
  have pick (L : List Nat) (h : L.length < σ.Re.length) : ∃ i ∈ σ.Re, i ∉ L := by
    apply Classical.byContradiction
    intro ht
    have := nodup_length_le145 _ L hi.normal.Renodup
      (fun i he => Classical.byContradiction fun e => ht ⟨i, he, e⟩)
    omega
  obtain ⟨v, hv, hv'⟩ := pick B (by omega)
  obtain ⟨u, hu, hu'⟩ := pick (v :: B) (by rw [List.length_cons];omega)
  refine ⟨u, v, (perm_of_nodup_subset145 _ _ (List.nodup_cons.mpr
    ⟨hu', List.nodup_cons.mpr ⟨hv', hn⟩⟩) ?_ (by simp [hl])).symm⟩
  intro i he
  simp only [List.mem_cons] at he
  rcases he with rfl | rfl | he
  · exact hu
  · exact hv
  exact hs i he

theorem basis (hi : Inst37 σ) (hm : σ.Re.length = σ.Fp.length + 2)
    (ha : Reads σ n a) (hs : Spans σ n a)
    (hn : (n.X.map a).Nodup) (len : (n.X.map a).length = σ.Fp.length) :
    ∃ u v A C, Basis σ (n.X.map a) u v A C := by
  let B := n.X.map a
  have sub (j) (hj : j ∈ B) : j ∈ σ.Re := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  have free : FreeOn σ B := freeOn_of_ann
    (by simpa only [B, List.map_map, Function.comp_def, Spans] using hs) len
  have hz (z) (h : Shift σ z) (hf : ∀ i ∈ B, z i = false) : z = fun _ => false :=
    ha.invisible_iff.mp ((ha.separates_iff (inst11_of_inst37 hi)).mpr hs) z
      ⟨h, fun q hq => hf _ (List.mem_map.mpr ⟨q, hq, rfl⟩)⟩
  obtain ⟨u, v, hp⟩ := remaining hi hn sub (by rw [len,hm])
  obtain ⟨hu, hrest⟩ := List.nodup_cons.mp (hp.nodup_iff.mp hi.normal.Renodup)
  obtain ⟨A, hA, sa⟩ := free.expansion hn sub hz (hp.mem_iff.mpr List.mem_cons_self)
    (fun h => hu (List.mem_cons_of_mem _ h))
  obtain ⟨C, hC, sc⟩ := free.expansion hn sub hz
    (hp.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)) (List.nodup_cons.mp hrest).1
  exact ⟨u,v,A,C,hp,free,hA,hC,fun {_} => sa _,fun {_} => sc _⟩

theorem Basis.fast (b : Basis σ (n.X.map a) u v A C) (hi : Inst37 σ)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (nc : ¬Fixed σ.Dom (target σ)) (len : n.X.length = 5) (sm : n.price ≤ 10) :
    Fast (answer (bias σ) (n.X.map a) (productOn σ u A) (productOn σ v C)) (n.X.map a) := by
  have := ho.run.surplus hb
  obtain ⟨g,G,w,o,act,le,read⟩ := ho.active hb nc (by omega) (by omega)
  have pick (t : Bits) : ∃ x, σ.Dom x ∧ ∀ j ∈ n.X.map a, signBit σ x j = t j := by
    obtain ⟨x,hx,eq⟩ := b.free.oriented false t
    exact ⟨x,hx,fun j hj => by simpa [oriented] using eq _ hj⟩
  let row t := (pick t).choose
  have val (t) := (pick t).choose_spec
  refine ⟨by rw [List.length_map,len],_,_,_,_,_,_,act,
    ⟨row,fun t => (val t).1,coord ∘ a,?_,?_,?_⟩,by unfold Net.price at sm;omega⟩
  · rw [List.map_map]
  · intro i hi'
    obtain ⟨p,hp⟩ := (ha i hi').2.phase
    refine ⟨xor p (σ.sign (a i)),fun t => ?_⟩
    have e : signBit σ (row t) (a i) = t (a i) :=
      (val t).2 _ (List.mem_map.mpr ⟨_,hi',rfl⟩)
    change wire w i (row t) = xor _ (t (a i))
    rw [read i hi',hp _ (val t).1,← e]
    simp [coord,signBit,xorDir]
    rfl
  refine ⟨false,fun t => ?_⟩
  rw [Bool.false_xor]
  exact b.evaluate (inst11_of_inst37 hi) (val t).1 (val t).2

theorem Basis.problem (b : Basis σ B u v A C) (hi : Inst37 σ)
    (hf : Fast (answer (bias σ) B (productOn σ u A) (productOn σ v C)) B) :
    Problem (bias σ) B (productOn σ u A) (productOn σ v C) := by
  have fit {i T} (r : Relates σ (i :: T)) (sub : T ⊆ B) : Fits (productOn σ i T) B := by
    have l := r.three_le hi (by simp)
    rw [List.length_cons] at l
    exact ⟨(List.nodup_cons.mp r.nd).2,sub,show 2 ≤ T.length by omega⟩
  exact ⟨b.nd hi,fit b.left b.sub,fit b.right b.rest,b.diff hi,hf⟩

#print axioms Basis.problem

end KnuthNet.Seven
