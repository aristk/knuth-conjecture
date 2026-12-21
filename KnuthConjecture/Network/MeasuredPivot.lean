import KnuthConjecture.Network.PivotColors

set_option autoImplicit false

/-! # Loss of at most one class at a direct pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem Toll.six (ht : Toll σ τ 6) (hi : Inst11 σ) (he : bill σ τ = 6)
    (hc : aux145 τ = 0) : σ.S.Perm τ.S := by
  obtain ⟨h0,_⟩ := (ht.trail.weaken (fun _ : True => he)).clean hi hc
  have hm := nodup_length_le145 _ _ hi.pre.Renodup hi.pre.realSub
  have hn := nodup_length_le145 _ _ ht.sub.inst.pre.Renodup ht.sub.inst.pre.realSub
  have hr := ht.rank
  rw [he] at hr
  rw [bill,phi11,phi11,h0,hc] at he
  unfold drop at hr
  unfold aux145 at h0 hc
  exact (perm_of_nodup_subset145 _ _ ht.sub.inst.pre.Snodup ht.trail.subset (by omega)).symm

theorem Lin.private_pair (h : Lin X Y R P) (hn : Normal Y R P) (hv : Holds τ.Dom v R)
    (hr : r ∈ R) (hq : q ∈ Y) (hp : 2 ≤ P.count q) (hf : Fixed τ.Dom (wire v q))
    (he : directPrice X R P q r ≤ 5) (hi : i ∈ privateInputs X R P r)
    (hj : j ∈ privateInputs X R P r) : Same τ.Dom (wire v i) (wire v j) := by
  by_cases ne : i = j
  · subst j
    exact .refl _ _
  have hl := nodup_length_le145 [i,j] _ (by simp [ne])
    (show ∀ l ∈ [i,j], l ∈ privateInputs X R P r by simp [hi,hj])
  have hd := List.count_pos_iff.mpr (h.square.det.mem hq)
  have hc : r.count q ≤ 1 := by
    by_cases hm : q ∈ r
    · exact Nat.le_of_eq (count_once (hn.distinct _ hr) hm)
    rw [List.count_eq_zero.mpr hm]
    decide
  have hw := hn.wide _ hr
  unfold directPrice at he
  rw [List.count_append] at he
  change 2 ≤ _ at hl
  have hm : q ∈ r := List.count_pos_iff.mp (by omega)
  obtain ⟨ir,ix,_⟩ := privateInputs.mem.mp hi
  obtain ⟨jr,jx,_⟩ := privateInputs.mem.mp hj
  have perm : [q,i,j].Perm r := perm_of_nodup_subset145 _ _
    (by simp [ne,(h.sep ix hq).symm,(h.sep jx hq).symm])
    (by simp [hm,ir,jr]) (by simp; omega)
  have hx := hv _ hr
  rw [show par v r = par v [q,i,j] from funext (fun x => par_perm perm.symm (v x))] at hx
  change Fixed τ.Dom (fun x => xor (v x q) (xor (v x i) (xor (v x j) false))) at hx
  simp only [Bool.xor_false] at hx
  exact (show Same τ.Dom (wire v q) (fun x => xor (v x i) (v x j)) from hx).symm.fixed hf

theorem Lin.pivot_limited (h : Lin X Y R P) (hn : Normal Y R P) (hv : Holds τ.Dom v R)
    (hr : r ∈ R) (hq : q ∈ Y) (hp : 2 ≤ P.count q) (hf : Fixed τ.Dom (wire v q))
    (he : directPrice X R P q r ≤ 5) (ht : Toll σ τ 6) (hi : Inst11 σ)
    (hb : bill σ τ = 6) (hc : aux145 τ = 0) :
    Limited σ τ v X (omitNames (privateInputs X R P r) X) 1 := by
  have perm := ht.six hi hb hc
  have single (p) (hs : p ∈ τ.S) (u) (hu : u ∈ σ.S) (eq : Same τ.Dom (coord u) (coord p)) :
      u = p := eq.name ht.sub.inst (perm.mem_iff.mp hu) hs
  by_cases lost : ∃ i ∈ privateInputs X R P r, ∃ p ∈ τ.S, Same σ.Dom (wire v i) (coord p)
  · obtain ⟨i,hi',p,hs,eq⟩ := lost
    refine ⟨[p],by simp,fun l hl ne => ⟨single _ hl,?_⟩⟩
    intro j hj ej
    simp [omitNames,hj]
    intro hj'
    have hm := h.private_pair hn hv hr hq hp hf he hj' hi'
    exact ne (List.mem_singleton.mpr (((ej.symm.restrict ht.sub.dom).trans
      (hm.trans (eq.restrict ht.sub.dom))).name ht.sub.inst hl hs))
  refine ⟨[],by simp,fun p hl _ => ⟨single _ hl,?_⟩⟩
  intro i hx eq
  have ne : i ∉ privateInputs X R P r := fun hm => lost ⟨_,hm,_,hl,eq⟩
  simp [omitNames,hx,ne]

theorem Lin.measured_pivot (h : Lin X Y (I ++ J) P) (hn : Normal Y (I ++ J) P)
    (hv : Holds σ.Dom v (I ++ J)) (hi : Inst11 σ) (ha : Atoms σ v X)
    (hs : Isolates Y I q) (hq : q ∈ Y) (hp : 2 ≤ P.count q)
    (hr : r ∈ I) (he : 5 ≤ directPrice X (I ++ J) P q r) :
    ∃ τ T Z S Q, Measured σ τ v X Y (I ++ J) P T Z S Q 1 1 ∧ Fixed τ.Dom (wire v q) := by
  obtain ⟨τ,ht,hf⟩ := parityToll hi (ha.affine h hv q (List.mem_append_right _ hq))
  have hm : r ∈ I ++ J := List.mem_append_left _ hr
  have perm := List.perm_cons_erase hm
  let L := (I ++ J).erase r
  let M := privateInputs X (I ++ J) P r
  have me : M = privateInputs X (r :: L) P r := by
    unfold M privateInputs
    simp only [(perm.flatten.append_right P).count_eq]
    rfl
  have vf := hv.restrict ht.sub.dom
  have hs' := (Simplifies.refl h vf).perm perm
  have sq := h.square.pivot_erase hq (.refl _) hs hr
  obtain ⟨hl,paid,hd⟩ := hs'.lin.direct (hn.perm perm) hq sq
  have hu : M.Nodup := (hn.distinct _ hm).sublist List.filter_sublist
  have sub : ∀ i ∈ M, i ∈ X := fun _ h => (privateInputs.mem.mp h).2.1
  obtain ⟨hb,hc⟩ := hl.drop_inputs hu sub (by
    intro i hi
    rw [flat_filter_names, ← List.filter_append]
    exact fun hm => privateInputs.unused X r L P i (me ▸ hi) (List.mem_filter.mp hm).1)
  have tail : Holds τ.Dom v L := hs'.holds.subset (fun _ hr => List.mem_cons_of_mem _ hr)
  have hm' : Move τ.Dom v X Y (I ++ J) P (omitNames M X) (Y.erase q) _ _ :=
    ⟨hb,tail.fix hf,fun _ hu => (List.mem_filter.mp hu).1,
      fun _ hu => List.mem_of_mem_erase hu,Routes.fix hf P⟩
  have price := directPrice.front (X := X) (q := q) (P := P) perm
  have eq : cost X Y (I ++ J) P = cost X Y (r :: L) P := charge_perm (perm.flatten.append_right P)
  change cost (omitNames M X) _ _ _ + M.length = _ at hc
  change _ + _ + (L.flatten ++ P).count q = cost X Y (r :: L) P at hd
  rw [← me] at price
  dsimp only [L] at hd eq
  by_cases small : (r.filter (fun i => i != q)).length ≤ 3
  · refine ⟨_,_,_,_,_,⟨⟨hm',ht.mono ?_⟩,?_⟩,hf⟩
    · omega
    intro eb clean
    have := ht.price
    have cap := h.pivot_limited hn vf hm hq hp hf (by omega) ht hi (by omega) clean
    exact .ordinary cap (fun _ => paid)
      ((RowTest.perm perm).colors.trans (hs'.lin.short_pivot sq (hn.distinct _ hm)
        (vf _ hm) hf small) (fun _ e => e) (List.Subset.refl _))
  have fee := ht.price
  by_cases high : 5 < directPrice X (I ++ J) P q r
  · exact ⟨_,_,_,_,_,⟨⟨hm',ht.mono (by omega)⟩,fun _ _ => by omega⟩,hf⟩
  have count := filtered_count r q
  have met := h.square.det.mem hq
  have ct := List.count_pos_iff.mpr met
  rw [perm.flatten.count_eq,List.flatten_cons,List.count_append] at ct
  rw [List.count_append] at price hd
  unfold omitNames at hc
  have short : L.flatten.count q ≤ 1 := by unfold L;omega
  have no : M = [] := List.eq_nil_of_length_eq_zero (by omega)
  have keep : omitNames M X = X := by simp [no,omitNames]
  have low := (hn.perm perm).one_short (fun _ h => List.mem_cons_of_mem _ h) short
  obtain ⟨Z,S,Q,hk,normal,back⟩ := hb.few_colors (tail.fix hf) paid low
  have le := hk.cost_le
  refine ⟨_,_,_,_,_,⟨⟨hm'.trans hk.move,ht.mono (by omega)⟩,?_⟩,hf⟩
  intro eb clean
  obtain ⟨test,one⟩ := back (by omega)
  have part := ht.six hi (by omega) clean
  have all' : Limited σ τ v X (omitNames M X) 0 := by
    rw [keep]
    exact ⟨[],by simp,fun _ hp _ => ⟨fun _ hu he => he.name ht.sub.inst
      (part.mem_iff.mp hu) hp,fun _ e _ => e⟩⟩
  refine ⟨all'.mono (by decide),fun _ _ => ⟨normal.paid,.inr ⟨rfl,⟨q,hq,
    fun e => h.square.cols.not_mem_erase (hk.names _ e)⟩,normal.wide,all',?_⟩⟩⟩
  have c := test.colors
  unfold omitNames at keep
  rw [keep] at c
  have long := hs'.lin.long_pivot sq (hn.distinct _ hm) (vf _ hm) hf c one
  exact fun _ _ _ a b c e f g t =>
    (RowTest.perm perm).colors a b c e (long a b c e f g t)

end KnuthNet
