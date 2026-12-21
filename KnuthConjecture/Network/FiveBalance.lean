import KnuthConjecture.Network.DirectBalance
import KnuthConjecture.Network.FiveTable

set_option autoImplicit false

/-! # The exterior case at potential fourteen -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {u i j : Nat}

theorem independent_balanced (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length)
    (hc : bias σ % 3 = 0) : Balanced σ := by
  let y := pt145 σ.Fp σ.dir σ.x0 (fun _ => true)
  have hy : σ.Dom y := pt145_mem _ _ _ _
  apply balanced_of_shift (inst11_of_inst37 hi) hc (difference_direction (base σ) hy)
  intro i hm
  have hp := independent_pivot (inst11_of_inst37 hi) hi.noAux hd (hi.normal.realSub i hm)
  simp [xorDir,y,pt145,lin145_pivot _ _ hi.normal.chart _ _ hp]

theorem Relates.aligned_one (hr : Relates σ [u,i,j]) (hi : Inst37 σ) (hv : 12 < phi11 σ)
    (hd : σ.Re.length = σ.Fp.length + 1) (hc : (bias σ + signZ (triple σ u i j)) % 3 = 0) :
    Aligned σ := by
  obtain ⟨W,hw⟩ := hr.remainder
  have hf := hr.direct_one hi hd
  obtain ⟨τ,ht⟩ := hf.slice hi hv hw (triple σ u i j)
  refine ht.aligned hi hf hw (aligned_of_balanced ht.clean (independent_balanced ht.clean ?_
    (ht.constant.trans hc)))
  have := ht.rank
  rw [hw.length_eq] at hd
  rw [ht.real]
  simp only [List.length_cons] at *
  omega

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix KnuthEquality TableSearch

variable {σ : State145} {n : Net} {a : Nat → Nat} {B L : List Nat} {u : Nat}

theorem split_subset (hb : B.Nodup) (hl : L.Nodup) (hs : L ⊆ B) :
    ∃ R, B.Perm (L ++ R) := by
  have he : L.Perm (B.filter L.contains) :=
    perm_of_nodup_subset145 _ _ hl (fun _ hi => List.mem_filter.mpr
      ⟨hs hi,List.contains_iff_mem.mpr hi⟩)
      (nodup_length_le145 _ _ (hb.filter _) (fun _ hi =>
        List.contains_iff_mem.mp (List.mem_filter.mp hi).2))
  exact ⟨_,(List.filter_append_perm L.contains B).symm.trans (he.symm.append_right _)⟩

theorem five_check (hi : Inst37 σ) (hd : σ.Fp.length = 4) (hm : σ.Re.length = 5)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (hp : σ.Re.Perm (u :: n.X.map a)) (hr : Relates σ (u :: L))
    (hv : n.price ≤ 8) {b c : Bool} (hc : Oriented σ b c) :
    Five.search L.length (parityOver (u :: L) (oriented σ b σ.x0)) c = true := by
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11,hi.noAux,hd,hm]; decide)
  obtain ⟨R,he⟩ := split_subset (ha.nd ho nc) (List.nodup_cons.mp hr.nd).2
    (fun _ => hr.sub hp _)
  have perm := hp.trans (he.cons u)
  have len := hp.length_eq
  rw [List.length_cons,List.length_map] at len
  let p := parityOver (u :: L) (oriented σ b σ.x0)
  let t := neg p (codeXor (Five.four.take L.length))
  obtain ⟨f,hf⟩ := Six.label_list (perm.nodup_iff.mp hi.normal.Renodup)
    (V := t :: Five.four) (by rw [← perm.length_eq,hm]; rfl)
  have hw : (t :: Five.four).Perm (σ.Re.map f) := hf ▸ (perm.map f).symm
  obtain ⟨hu,hl⟩ := List.cons.inj hf
  have hL : L.map f = Five.four.take L.length := by
    rw [← hl,← List.map_take,List.take_left]
  obtain ⟨e,he'⟩ := hc.table (inst11_of_inst37 hi) f hw (by
    intro k hk
    obtain ⟨x,hx,eq⟩ := (hr.basis hi hp (by rw [List.length_map]; omega)).oriented b
      (fun r => (f r).testBit k)
    refine ⟨x,hx,fun j hj => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mp hj) with rfl | hj
    · rw [hr.value b hx,hu,show t = neg p _ from rfl,neg_bit _ _ _ hk,← hL,codeXor_bit]
      exact congrArg (xor p) (par_congr (fun t ht => eq t (hr.sub hp t ht)))
    exact eq j hj)
  have hg : n.gates ≤ 4 := by unfold Net.price at hv; omega
  obtain ⟨g,G,w,o,h,hlen,hw'⟩ := ho.active hb nc (by unfold Net.surplus; omega) (by omega)
  have disp : Displays e w n.X (f ∘ a) := by
    intro i hi'
    rw [hw' _ hi']
    exact (he' _ (real_of_mem hi (ha _ hi').1)).same (ha _ hi').2
  exact adequate e 4 h disp (by omega) (by rw [← List.map_map,← hl]; exact (he.map _).symm)

private theorem pair_list (L : List Nat) (hl : L.length = 2) : ∃ i j, L = [i,j] := by
  match L,hl with
  | [i,j],_ => exact ⟨_,_,rfl⟩

theorem four_reads {n : Net} {a : Nat → Nat} (hi : Inst37 σ) (hd : σ.Fp.length = 4)
    (hm : σ.Re.length = 5)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a) (hv : n.price ≤ 8) :
    Spans σ n a ∧ FreeOn σ (n.X.map a) ∧ ∃ u, σ.Re.Perm (u :: n.X.map a) := by
  have hq : phi11 σ = 14 := by rw [phi11,hi.noAux,hd,hm]; rfl
  have nc := nonconstant hi (by omega)
  have ht := ho.fit (inst11_of_inst37 hi)
  have hs := ha.span ho.run hi (by have := (ho.fit ht.inst).two_inputs hi (by omega); omega)
    (.inl (by omega))
  have := hs.length
  have := ho.run.surplus hb
  have len : (n.X.map a).length = 4 := by rw [List.length_map]; omega
  have free := freeOn_of_ann (B := n.X.map a) (σ := σ)
    (by simpa only [List.map_map,Function.comp_def,Spans] using hs) (by omega)
  have sub (j) (hj : j ∈ n.X.map a) : j ∈ σ.Re := by
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  obtain ⟨U,hu⟩ := split_subset hi.normal.Renodup (ha.nd ho nc) (fun _ => sub _)
  have hl := hu.length_eq
  rw [List.length_append] at hl
  obtain ⟨u,eu⟩ := List.length_eq_one_iff.mp (show U.length = 1 by omega)
  rw [eu] at hu
  have hp : σ.Re.Perm (u :: n.X.map a) := hu.trans List.perm_append_comm
  exact ⟨hs,free,u,hp⟩

theorem five_witness {n : Net} {a : Nat → Nat} (hi : Inst37 σ) (hd : σ.Fp.length = 4)
    (hm : σ.Re.length = 5) (hn : ¬Relates σ σ.Re)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a) (hv : n.price ≤ 8) :
    Aligned σ ∧ Spans σ n a ∧ ∃ u i j, Relates σ [u,i,j] ∧ σ.Re.Perm (u :: n.X.map a) := by
  have hq : phi11 σ = 14 := by rw [phi11,hi.noAux,hd,hm]; rfl
  have nc := nonconstant hi (by omega)
  have ht := ho.fit (inst11_of_inst37 hi)
  obtain ⟨hs,free,u,hp⟩ := four_reads hi hd hm ho hb ha hv
  have len := hp.length_eq
  rw [List.length_cons] at len
  have sub (j) (hj : j ∈ n.X.map a) : j ∈ σ.Re :=
    hp.mem_iff.mpr (List.mem_cons_of_mem u hj)
  have hu' := List.nodup_cons.mp (hp.nodup_iff.mp hi.normal.Renodup)
  obtain ⟨L,hr,_⟩ := free.expansion hu'.2 sub
    (fun _ hz hf => ha.invisible_iff.mp ((ha.separates_iff ht.inst).mpr hs) _
      ⟨hz,fun _ hi' => hf _ (List.mem_map_of_mem hi')⟩)
    (hp.mem_iff.mpr List.mem_cons_self) hu'.1
  have small := hr.three_le hi (by simp)
  have big := nodup_length_le145 _ _ hr.nd hr.real
  rw [List.length_cons] at small big
  have ne : L.length ≠ 4 := fun h => hn (hr.perm (perm_of_nodup_subset145 _ _ hr.nd hr.real (by
    rw [List.length_cons]; omega)))
  obtain ⟨b,c,hc⟩ := orientation σ
  have ok := five_check hi hd hm ho hb ha hp hr (by omega) hc
  by_cases two : L.length = 2
  · obtain ⟨i,j,rfl⟩ : ∃ i j, L = [i,j] := by
      exact pair_list L two
    obtain ⟨ep,ec⟩ := Five.pair _ _ ok
    refine ⟨?_,hs,u,i,j,hr,hp⟩
    apply hr.aligned_one hi (by omega) (by omega)
    rw [triple_phase] at ep
    subst c
    cases b <;> cases e : triple σ u i j <;> simp [e,signZ,Oriented] at ep hc ⊢ <;> omega
  have three : L.length = 3 := by omega
  rw [three] at ok
  exact (Five.no_triple _ _ ok).elim

theorem triangle_fourteen (hi : Inst37 σ) (hd : σ.Fp.length = 4) (hm : σ.Re.length = 5)
    (hn : ¬Relates σ σ.Re) (hv : ¬Strict σ) :
    Aligned σ ∧ ∃ u i j, Relates σ [u,i,j] := by
  have hq : phi11 σ = 14 := by rw [phi11,hi.noAux,hd,hm]; rfl
  obtain ⟨t,ht,ht'⟩ : ∃ t, Fit σ t ∧ t.price ≤ 8 := by
    apply Classical.byContradiction
    intro he
    exact hv fun t ht => by have : ¬t.price ≤ 8 := fun h => he ⟨_,ht,h⟩; omega
  have nc := nonconstant hi (by omega)
  obtain ⟨n,ho,hb,le⟩ := ht.best nc
  obtain ⟨a,ha⟩ := ho.src.reads
  obtain ⟨hl,_,u,i,j,hr,_⟩ := five_witness hi hd hm hn ho.toOpt hb ha (by omega)
  exact ⟨hl,u,i,j,hr⟩

theorem aligned_fourteen (hi : Inst37 σ) (hd : σ.Fp.length = 4) (hm : σ.Re.length = 5)
    (hn : ¬Relates σ σ.Re) (hv : ¬Strict σ) : Aligned σ :=
  (triangle_fourteen hi hd hm hn hv).1

#print axioms triangle_fourteen
#print axioms aligned_fourteen

end KnuthNet
