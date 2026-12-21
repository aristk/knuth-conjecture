import KnuthConjecture.Network.LiftExpense

set_option autoImplicit false

/-! # Distinct linear wires in an optimal normalized network -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

theorem _root_.KnuthMatrix.Square.substitute_pair (h : Square Y R) (hq : q ∈ Y) (ne : q ≠ p) :
    ∃ r S, R.Perm (r::S) ∧ Square Y ([q,p]::S) := by
  let f := fun r : Row => r.map (fun i => if i = q then p else i)
  obtain ⟨I,J,hp,hi⟩ := (h.identify hq ne).extract (h.cols.erase q)
  have hj : J.length = 1 := by
    have := hp.length_eq
    rw [List.length_map,List.length_append,hi.size,List.length_erase_of_mem hq,h.size] at this
    have := List.length_pos_of_mem hq
    omega
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp hj
  have pm : (R.map f).Perm (l::I) := hp.trans (List.perm_append_comm)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (pm.mem_iff.mpr List.mem_cons_self)
  have hw := List.perm_cons_erase hr
  have he : Square (Y.erase q) ((R.erase r).map f) :=
    hi.perm ((pm.symm.trans (hw.map f)).cons_inv)
  refine ⟨_,_,hw,h.cols,hw.length_eq.symm.trans h.size,?_⟩
  intro z hz h0 t
  have eq : z q = z p := by
    have ee : xor (z q) (xor (z p) false) = false := h0 _ List.mem_cons_self
    exact bxor_false145 (by simpa only [Bool.xor_false] using ee)
  let w := fun i => if i = q then false else z i
  have hh : ∀ i, w i = false := by
    apply he.det
    · intro i hn
      unfold w
      split
      · rfl
      exact hz _ (fun e => hn ((List.mem_erase_of_ne (by assumption)).mpr e))
    intro a ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    unfold f
    rw [par_map]
    refine Eq.trans (par_congr (y := z) ?_) (h0 _ (List.mem_cons_of_mem _ hs))
    intro k _
    by_cases hn : k = q
    · simp [hn,w,ne.symm,eq]
    simp [hn,w]
  by_cases hn : t = q
  · rw [hn,eq]
    simpa [w,ne.symm] using hh p
  simpa [w,hn] using hh t

variable {D : Domain} {A₀ : Sig → Prop}

theorem Opt.aux_distinct (h : Opt D t A₀ n) (ho : ¬Fixed D t) (hb : Basic n)
    (hq : q ∈ n.Y) (hp : p ∈ n.U) (he : Same D (n.port q) (n.port p)) : q = p := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨r,S,perm,sq⟩ := h.run.lin.square.substitute_pair hq ne
  have hr := perm.mem_iff.mpr List.mem_cons_self
  have sub : S ⊆ n.R := fun _ e => perm.mem_iff.mpr (List.mem_cons_of_mem _ e)
  have lin : Lin n.X n.Y ([q,p]::S) n.P := by
    refine ⟨h.run.lin.names,?_,h.run.lin.ports,sq⟩
    intro l hl
    simp only [List.flatten_cons,List.cons_append,List.nil_append,List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · exact List.mem_append_right _ hq
    · exact hp
    obtain ⟨s,hs,hm⟩ := List.mem_flatten.mp hl
    exact h.run.lin.rows _ (List.mem_flatten.mpr ⟨_,sub hs,hm⟩)
  have holds : Holds D n.v ([q,p]::S) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · change Fixed D (fun x => xor (n.v x q) (xor (n.v x p) false))
      simp only [Bool.xor_false]
      exact he
    exact h.run.holds _ (sub ha)
  have paid : Solvent n.Y ([q,p]::S) n.P := by
    intro i hi
    have old := h.paid _ hi
    have le : r.count i ≤ 1 := by rw [(hb.normal.distinct _ hr).count];split <;> decide
    rw [List.count_append,perm.flatten.count_eq,List.flatten_cons,List.count_append] at old
    have inc := List.count_pos_iff.mpr (sq.det.mem hi)
    rw [List.count_append,List.flatten_cons,List.count_append]
    by_cases eq : 2 ≤ n.R.flatten.count i
    · have br := hb.normal.branch _ hi eq
      rw [List.count_append,perm.flatten.count_eq,List.flatten_cons,List.count_append] at br
      omega
    rw [perm.flatten.count_eq,List.flatten_cons,List.count_append] at eq
    rw [List.flatten_cons,List.count_append] at inc
    omega
  have hl := h.linear_le ho lin holds (fun _ e => h.run.chain.sep e)
  have old := h.run.lin.formula h.paid
  have hm := lin.formula paid
  have := h.run.wide _ hr
  rw [perm.flatten.length_eq,List.flatten_cons,List.length_append,perm.length_eq,List.length_cons] at old
  rw [List.flatten_cons,List.length_append,List.length_cons,show [q,p].length = 2 from rfl] at hm
  unfold Net.linearCost at hl
  omega

theorem Opt.distinct_wires (h : Opt D t A₀ n) (ho : ¬Fixed D t) (hb : Basic n)
    (hq : q ∈ n.U) (hp : p ∈ n.U) (he : Same D (n.port q) (n.port p)) : q = p := by
  rcases List.mem_append.mp hq with hx | hy
  · rcases List.mem_append.mp hp with hi | hj
    · exact h.distinct ho _ hx _ hi he
    exact (h.aux_distinct ho hb hj hq he.symm).symm
  exact h.aux_distinct ho hb hy hp he

end KnuthNet
