import KnuthConjecture.Network.TurnRow

set_option autoImplicit false

/-! # Price of setting the XOR of two read inputs in a row -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {q i j p : Nat}
  {r : Row} {b : Bool}

structure RowPair (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) : Prop extends MainCase σ n a where
  turn : PivotRow n q r
  left : i ∈ n.X
  right : j ∈ n.X
  row : r.Perm [q,i,j]
  pivot : p ∈ σ.Fp
  different : σ.dir p (a i) ≠ σ.dir p (a j)

theorem MainCase.row_pair (h : MainCase σ n a) (hr : PairRow n i j)
    (hl : i ∈ n.X) (hm : j ∈ n.X) (ne : i ≠ j) :
    ∃ q r p, RowPair σ n a q i j r p := by
  obtain ⟨r,hr,len,ir,jr⟩ := hr
  obtain ⟨q,hq,hp⟩ := h.opt.run.row_pivot hr
  have hn := h.opt.run.lin.out hp.aux
  have nd : [q,i,j].Nodup := by
    simp [ne,show q ≠ i by rintro rfl; contradiction,show q ≠ j by rintro rfl; contradiction]
  have he : [q,i,j].Perm r := perm_of_nodup_subset145 _ _ nd
    (by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl <;> assumption)
    (by rw [len]; exact Nat.le_refl _)
  have no := nonconstant h.inst (by have := h.big; omega)
  obtain ⟨p,hp',ho⟩ := h.fit.inst.distinct _ (h.reads _ hl).1 _ (h.reads _ hm).1
    (fun e => ne (h.reads.injective h.opt no hl hm e))
  exact ⟨q,r,p,h,hp,hl,hm,he.symm,hp',ho⟩

namespace RowPair

abbrev side (σ : State145) (a : Nat → Nat) (i j p : Nat) (b : Bool) :=
  cut11 σ (xor11 (a i) (a j)) p b

variable (h : RowPair σ n a q i j r p)
include h

theorem ne : i ≠ j := by rintro rfl; exact h.different rfl

theorem pair : PairAt σ (xor11 (a i) (a j)) (a i) (a j) :=
  ⟨h.read_real (List.mem_map_of_mem h.left),h.read_real (List.mem_map_of_mem h.right),
    fun _ _ => rfl⟩

theorem odd : xor11 (a i) (a j) (σ.dir p) = true := bne_iff_ne.mpr h.different

theorem sub (b) : Sub σ (side σ a i j p b) :=
  X11.netCutSub h.fit.inst (boolLinear_pair114 _ _) h.pivot h.odd b

theorem rank (b) : (side σ a i j p b).Fp.length + 1 = σ.Fp.length :=
  cut_dim11 _ h.pivot b

theorem clash (b) : Same (side σ a i j p b).Dom (n.port i) (n.port j) := by
  have sub := h.sub b
  exact ((h.reads _ h.left).2.restrict sub.dom).trans
    ((same_of_col sub.inst (h.pair.equal h.pivot h.odd)).trans
      ((h.reads _ h.right).2.restrict sub.dom).symm)

theorem signal : Same σ.Dom (n.port q) (fun x => xor (n.v x i) (n.v x j)) := by
  have hx := h.opt.run.holds _ h.turn.row
  rw [show par n.v r = par n.v [q,i,j] from funext (fun x => par_perm h.row (n.v x))] at hx
  change Fixed σ.Dom (fun x => xor (n.v x q) (xor (n.v x i) (xor (n.v x j) false))) at hx
  simp only [Bool.xor_false] at hx
  exact hx

theorem fixed (b) : Fixed (side σ a i j p b).Dom (n.port q) :=
  (h.signal.restrict (h.sub b).dom).fixed (h.clash b)

theorem qr : q ∈ r := h.row.mem_iff.mpr (by simp)

theorem ir : i ∈ r := h.row.mem_iff.mpr (by simp)

theorem jr : j ∈ r := h.row.mem_iff.mpr (by simp)

theorem repeat_one : n.d i = 2 ∨ n.d j = 2 :=
  h.row_repeat h.turn.row h.left h.right h.ir h.jr h.ne

theorem turn_price : (n.turn q r).price = n.price := by
  have := h.turn.price h.opt.run
  have : r.length = 3 := h.row.length_eq
  omega

theorem width (M : List Nat) (hm : M ⊆ [q,i,j]) :
    ∀ u ∈ (n.turn q r).R, 2 ≤ (omitNames M u).length :=
  h.turn.width h.basic (h.opt.no_pair (nonconstant h.inst (by have := h.big; omega)) h.basic.normal)
    h.opt.run M (hm.trans h.row.symm.subset)

theorem trace (b) (hp : 10 < phi11 (side σ a i j p b)) :
    let τ := side σ a i j p b
    ∃ m f, InputTrace τ.Dom (target τ) (n.turn q r) m [q] f ∧
      m.X = n.X ∧ Fit τ m ∧ m.price + n.d q + bonus f n.G n.o ≤ n.price := by
  intro τ
  have ht := h.fit.sub (h.sub b)
  obtain ⟨m,f,hm⟩ := (h.turn.run ht.run).trace_inputs h.basic.live (varies_large ht.inst hp)
    (M := [q]) (by simp [Net.turn]) (by simp) (by simpa [Net.turn,Net.port] using h.fixed b)
    (h.width _ (by simp))
  have hx : m.X = n.X := by
    rw [hm.inputs]
    change omitNames [q] (q :: n.X) = _
    simp only [omitNames,List.filter_cons,List.contains_cons,beq_self_eq_true,
      Bool.true_or,Bool.not_true,ite_false,Bool.false_eq_true]
    exact List.filter_eq_self.mpr fun k hk => by
      simp [show k ≠ q from h.opt.run.lin.sep hk h.turn.aux]
  refine ⟨_,_,hm,hx,⟨ht.inst,hm.run,?_⟩,?_⟩
  · intro t hmem
    rw [hm.val]
    exact ht.atoms _ (hx ▸ hmem)
  have he := hm.price
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero, h.turn_price] at he
  rw [h.turn.one h.basic q (List.mem_append_right _ h.turn.aux) h.qr]
  change m.price + 1 + (n.turn q r).d q + bonus f n.G n.o ≤ n.price at he
  omega

end RowPair

#print axioms MainCase.row_pair
#print axioms RowPair.trace

end KnuthNet
