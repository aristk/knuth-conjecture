import KnuthConjecture.Network.PaidFront
import KnuthConjecture.Network.RowPair

set_option autoImplicit false

/-! # The two phases of a pair of ordinary inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat} {l : Sig}

theorem Extra.injective (h : Extra σ n a q l) (hi : i ∈ n.X.erase q)
    (hj : j ∈ n.X.erase q) (e : a i = a j) : i = j :=
  h.opt.distinct h.varies i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj)
    ((h.reads _ hi).2.trans (by rw [e];exact (h.reads _ hj).2.symm))

theorem Extra.ordinary (h : Extra σ n a q l) (ext : q ∉ n.R.flatten)
    {r : Row} (hr : r ∈ n.R) (hi : i ∈ r) (hx : i ∈ n.X) : i ∈ n.X.erase q :=
  h.opt.run.lin.inputs.mem_erase_iff.mpr ⟨fun e => ext (List.mem_flatten.mpr ⟨_,hr,e ▸ hi⟩),hx⟩

structure PaidPair (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig)
    (i j p : Nat) : Prop extends Extra σ n a q l where
  left : i ∈ n.X.erase q
  right : j ∈ n.X.erase q
  pivot : p ∈ σ.Fp
  different : σ.dir p (a i) ≠ σ.dir p (a j)

theorem Extra.pair (h : Extra σ n a q l) (hi : i ∈ n.X.erase q)
    (hj : j ∈ n.X.erase q) (ne : i ≠ j) : ∃ p, PaidPair σ n a q l i j p := by
  obtain ⟨p,hp,ho⟩ := h.grant.inst.distinct _ (h.primary hi) _ (h.primary hj)
    (fun e => ne (h.injective hi hj e))
  exact ⟨_,h,hi,hj,hp,ho⟩

namespace PaidPair

open RowPair

variable (h : PaidPair σ n a q l i j p)
include h

theorem ne : i ≠ j := by rintro rfl; exact h.different rfl

theorem li : i ∈ n.X := List.mem_of_mem_erase h.left
theorem rj : j ∈ n.X := List.mem_of_mem_erase h.right

theorem odd : xor11 (a i) (a j) (σ.dir p) = true := bne_iff_ne.mpr h.different

theorem sub (b) : Sub σ (side σ a i j p b) :=
  X11.netCutSub h.grant.inst (boolLinear_pair114 _ _) h.pivot h.odd b

theorem rank (b) : (side σ a i j p b).Fp.length + 1 = σ.Fp.length :=
  cut_dim11 _ h.pivot b

theorem clash (b) : Same (side σ a i j p b).Dom (n.port i) (n.port j) := by
  have sub := h.sub b
  exact ((h.reads _ h.left).2.restrict sub.dom).trans
    ((same_of_col sub.inst (xor11_colEq h.different b)).trans
      ((h.reads _ h.right).2.restrict sub.dom).symm)

theorem cancel :
    ∃ b, ∃ t ∈ (side σ a i j p b).S, t ∉ (side σ a i j p b).Re ∧
      Same (side σ a i j p b).Dom (n.port i) (coord t) ∧
      ∀ k ∈ n.X.erase q, Same (side σ a i j p b).Dom (n.port k) (coord t) → k = i ∨ k = j := by
  have hi := (h.reads _ h.left).1
  have hj := (h.reads _ h.right).1
  have ne : a i ≠ a j := fun e => h.ne (h.injective h.left h.right e)
  obtain ⟨b,hm,hn,_,hc⟩ := cancelling_phase h.inst h.pivot hi hj ne
    (pair_survives h.inst hi hj h.different) (xor11_colEq h.different false)
  refine ⟨b,_,hm,hn,((h.reads _ h.left).2.restrict (h.sub b).dom).trans
    (same_of_col (h.sub b).inst (rep_colEq145 (sect145 σ _ p b) (h.primary h.left)).2),?_⟩
  intro k hk he
  have eq := coord_equal (h.sub b).inst (he.symm.trans ((h.reads _ hk).2.restrict (h.sub b).dom))
  exact (hc _ ((mem_cls145 _ _ _).mpr ⟨h.primary hk,eq⟩)).imp
    (h.injective hk h.left) (h.injective hk h.right)

theorem costs (hl : ∀ b, bill σ (side σ a i j p b) ≤ 4 → False) (b) :
    bill σ (side σ a i j p b) = 6 := by
  have low (b) : 6 ≤ bill σ (side σ a i j p b) := by
    have := Int.lt_of_not_ge (hl b)
    have he := cost_even11 σ (xor11 (a i) (a j)) p b
    change 6 ≤ cost11 σ (xor11 (a i) (a j)) p b
    change 4 < cost11 σ (xor11 (a i) (a j)) p b at this
    omega
  have := cost_avg11 h.grant.inst (xor11 (a i) (a j)) h.pivot b
  have h1 := low b
  have h2 := low (!b)
  unfold bill side at *
  unfold cost11 at this
  omega

theorem separate (b) (hf : ∀ d, Runs (side σ a i j p d).Dom
    (target σ) (n.freeze i j)) (hx : m.X = omitNames [i,j] n.X)
    (hv : m.v = (n.freeze i j).v) : Separates (side σ a i j p b).Dom m := by
  intro x hx' y hy' eq
  have sx := (h.sub b).dom _ hx'
  have sy := (h.sub b).dom _ hy'
  let z := xorDir x y
  have hz : Shift σ z := difference_direction sx sy
  have lin : BoolLinearForm (xor11 (a i) (a j)) := boolLinear_pair114 (a i) (a j)
  have cut := cut_dom11 h.grant.inst lin h.pivot h.odd
  have zero : xor11 (a i) (a j) z = false := by
    unfold z
    rw [lin.map_xor,((cut b x).mp hx').2,((cut b y).mp hy').2,Bool.xor_self]
  have fixed (k) (hk : k ∈ n.X) (hu : k ∉ [i,j]) (w) (hw : σ.Dom w) :
      n.v w k = n.v (xorDir w z) k := by
    have mem : k ∈ m.X := hx.symm ▸ mem_omit.mpr ⟨hk,hu⟩
    have eq' : (n.freeze i j).port k x = (n.freeze i j).port k y := by
      rw [hv] at eq
      exact eq _ mem
    rw [n.freeze_eq (fun e => hu (by simp [e])) (fun e => hu (by simp [e]))] at eq'
    obtain ⟨t,hl,hs⟩ := h.grant.affine _ (List.mem_append_left _ hk)
    have ht : t z = false := by
      unfold z;rw [hl.map_xor,hs.symm.agree sx sy eq',Bool.xor_self]
    exact hs.agree hw (dom_translate hw hz) (by rw [hl.map_xor,ht,Bool.xor_false])
  have per (w) (hw : σ.Dom w) : target σ w = target σ (xorDir w z) := by
    let d := xor11 (a i) (a j) w
    apply (hf d).agree ((cut d _).mpr ⟨hw,rfl⟩) ((cut d _).mpr
      ⟨dom_translate hw hz,by rw [lin.map_xor,zero,Bool.xor_false]⟩)
    intro k hk
    change (if k = i ∨ k = j then false else n.v w k) =
      (if k = i ∨ k = j then false else n.v (xorDir w z) k)
    split
    · rfl
    rename_i e
    exact fixed k hk (by simpa using e) w hw
  by_cases hn : z = fun _ => false
  · exact funext fun k => bxor_false145 (congrFun hn k)
  obtain ⟨_,all⟩ := period_all h.inst (by have := h.index; omega) hz hn per
  have hlen := h.length
  have hl := h.port_count
  have hp := phi_le h.grant.inst
  have hb := h.big
  rw [List.length_map] at hl
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ n.X.erase q, k ∉ [i,j] := by
    apply Classical.byContradiction
    intro hn
    have := nodup_length_le145 _ [i,j] (h.opt.run.lin.inputs.erase q)
      (fun k he => Classical.byContradiction (fun u => hn ⟨k,he,u⟩))
    simp only [List.length_cons,List.length_nil] at this
    omega
  have hh : x (a k) = xorDir x z (a k) := (h.reads _ hk).2.symm.agree sx (dom_translate sx hz)
    (fixed _ (List.mem_of_mem_erase hk) hk' _ sx)
  simp [xorDir,all _ (h.primary hk)] at hh

#print axioms separate



theorem private_row {r : Row} (hr : r ∈ n.R)
    (hi : i ∈ privateInputs n.X n.R n.P r) (hj : j ∈ privateInputs n.X n.R n.P r) : False := by
  have hf (d) := (h.opt.run.restrict (h.sub d).dom).freeze hr hi hj h.ne (h.clash d)
  have hp := h.big
  have drop (b) (hc : bill σ (side σ a i j p b) ≤ 6) :
      let τ := side σ a i j p b
      ∃ m, Grant τ m l ∧ Separates τ.Dom m ∧ m.price + 4 ≤ n.price ∧
        m.X = omitNames [i,j] n.X ∧ ∀ t ∈ m.X, m.port t = n.port t := by
    intro τ
    have hu : 10 < phi11 τ := by unfold bill at hc;unfold τ;omega
    have run := (hf b).target (sub_target h.grant.inst (h.sub b))
    obtain ⟨m,hm,hx,hv,fee⟩ := run.remove_inputs
      ⟨h.basic.normal,h.basic.used,h.basic.live⟩ (varies_large (h.sub b).inst hu)
      (M := [i,j]) (by simp [Net.freeze,h.li,h.rj]) (by simp [h.ne]) (by
        intro t ht
        refine ⟨false,fun x _ => ?_⟩
        rcases (show t = i ∨ t = j by simpa using ht) with rfl | rfl <;> simp [Net.port,wire,Net.freeze])
    change m.X = omitNames [i,j] n.X at hx
    have keep (t) (ht : t ∈ m.X) : m.port t = n.port t := by
      rw [Net.port,hv]
      have ne := (mem_omit.mp (hx ▸ ht)).2
      exact n.freeze_eq (fun e => ne (by simp [e])) (fun e => ne (by simp [e]))
    refine ⟨m,(h.grant.sub (h.sub b)).keep hm (fun _ e => (mem_omit.mp (hx ▸ e)).1)
      keep,h.separate b hf hx hv,?_,hx,keep⟩
    have h1 := (h.degree h.left).1
    have h2 := (h.degree h.right).1
    simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at fee
    change m.price + 2 + (n.d i + n.d j) ≤ n.price at fee
    omega
  have both := h.costs (by
    intro b hb
    obtain ⟨m,ht,_,hl,_⟩ := drop b (by omega)
    have hd := h.rank b
    have := h.limit ht (by unfold bill at hb; omega) (by omega)
    omega)
  obtain ⟨b,t,ht,hn,_,hk⟩ := h.cancel
  obtain ⟨m,hm,sep,le,hx,keep⟩ := drop b (by rw [both];exact Int.le_refl _)
  have hc := both b
  unfold bill at hc
  have := h.bad
  have := h.rank b
  obtain ⟨u,hu,hu',no⟩ := h.zero hm sep (by omega) (by omega) (by omega) ht hn
  rw [keep u hu] at hu' no
  rw [hx] at hu
  obtain ⟨mem,ne⟩ := mem_omit.mp hu
  have nu : u ≠ q := by rintro rfl; exact no (h.value.restrict (h.sub b).dom)
  exact ne (by simpa using hk u ((List.mem_erase_of_ne nu).mpr mem) hu')



end PaidPair

theorem PaidFront.no_private (h : PaidFront σ n a q l) {r : Row} (hr : r ∈ n.R)
    (hi : i ∈ privateInputs n.X n.R n.P r) (hj : j ∈ privateInputs n.X n.R n.P r) :
    i = j := by
  apply Classical.byContradiction
  intro hn
  have mem (t) (ht : t ∈ privateInputs n.X n.R n.P r) := h.ordinary h.external hr
    (privateInputs.mem.mp ht).1 (privateInputs.mem.mp ht).2.1
  obtain ⟨_,hp⟩ := h.pair (mem _ hi) (mem _ hj) hn
  exact hp.private_row hr hi hj

#print axioms PaidFront.no_private

end KnuthNet
