import KnuthConjecture.Network.CornerExit

set_option autoImplicit false

/-! # Counting the outside uses of the common bit -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n m k : Net} {z : Bits} {r : Row} {q i j p : Nat}
    {b : Bool} {g : Box} {e : Nat} {W : List Nat} {D : Domain} {s : Sig} {l : Net} {s₁ : Row}

/-- A tie on gates allows rows to be glued and unused inputs to be
    dropped. All ordinary gates and all positive primary counts survive. -/
theorem Runs.tidy_inputs (h : Runs D s n) (ho : ¬Fixed D s) :
    ∃ m, Runs D s m ∧ Basic m ∧ m.X ⊆ n.X ∧ m.v = n.v ∧ m.gates ≤ n.gates ∧
      (m.gates = n.gates → m.G = n.G ∧ m.o = n.o ∧
        ∀ i ∈ n.X, m.d i = n.d i ∧ (0 < n.d i → i ∈ m.X)) := by
  let P (t : Net) := Runs D s t ∧ t.X ⊆ n.X ∧ t.v = n.v
  let keep (t : Net) := t.gates = n.gates → t.G = n.G ∧ t.o = n.o ∧
    ∀ i ∈ n.X, t.d i = n.d i ∧ (0 < n.d i → i ∈ t.X)
  obtain ⟨k,pk,low⟩ := minimize P Net.gates n ⟨h,List.Subset.refl _,rfl⟩
  let Q (t : Net) := P t ∧ t.gates = k.gates ∧ keep t
  have bound := low n ⟨h,List.Subset.refl _,rfl⟩
  have ex : ∃ t, Q t := by
    by_cases eq : k.gates = n.gates
    · exact ⟨n,⟨h,List.Subset.refl _,rfl⟩,eq.symm,fun _ => ⟨rfl,rfl,fun _ e => ⟨rfl,fun _ => e⟩⟩⟩
    exact ⟨k,pk,rfl,fun he => (eq he).elim⟩
  obtain ⟨t,ht⟩ := ex
  obtain ⟨m,⟨⟨hm,sub,hv⟩,eq,kept⟩,small⟩ := minimize Q (fun m => m.X.length + m.R.length) t ht
  have same {t} (hr : Runs D s t) (hx : t.X = m.X) (hw : t.v = m.v) : m.gates ≤ t.gates :=
    eq.symm ▸ low t ⟨hr,fun _ e => sub (hx ▸ e),hw.trans hv⟩
  have no : ¬∃ t, Runs D s t ∧ t.X = m.X ∧ t.v = m.v ∧ t.gates < m.gates := by
    rintro ⟨_,hr,hx,hw,hg⟩
    exact Nat.not_lt_of_ge (same hr hx hw) hg
  have live := Classical.byContradiction fun e => no (hm.dead e)
  have paid := Classical.byContradiction fun e => no (hm.single e)
  have nd := hm.distinct_min live paid ho (fun t hr hx hw => by
    rw [Net.price,Net.price,hx];exact Nat.add_le_add_right (same hr hx hw) _)
  refine ⟨m,hm,⟨hm.normal_of_program nd paid hm.holds ?_,?_,live⟩,sub,hv,by omega,kept⟩
  · intro l run hx val pr G o _ gl
    have gates : l.gates = m.gates := by
      have := same run hx val
      rw [Net.price,Net.price,hx] at pr
      omega
    have le := small l ⟨⟨run,fun _ e => sub (hx ▸ e),val.trans hv⟩,gates.trans eq,by
      intro he
      obtain ⟨hg,ho,deg⟩ := kept (gates.symm.trans he)
      refine ⟨G.trans hg,o.trans ho,?_⟩
      intro i hi
      obtain ⟨hd,hx'⟩ := deg i hi
      refine ⟨?_,fun e => hx.symm ▸ hx' e⟩
      by_cases mem : i ∈ l.U
      · exact (gl.degree mem).trans hd
      have zero : l.d i = 0 := List.count_eq_zero.mpr (fun e => mem (run.lin.cover _ e))
      have : n.d i = 0 := Nat.eq_zero_of_not_pos (fun e => mem
        (List.mem_append_left _ (hx.symm ▸ hx' e)))
      exact zero.trans this.symm⟩
    rw [hx] at le
    omega
  intro i hi
  apply Classical.byContradiction
  intro unused
  let l := {m with X := m.X.erase i}
  have run : Runs D s l := hm.erase_input hi unused
  have le := small l ⟨⟨run,fun _ e => sub (List.mem_of_mem_erase e),hv⟩,eq,by
    intro he
    obtain ⟨hg,hu,deg⟩ := kept he
    refine ⟨hg,hu,?_⟩
    intro j hj
    obtain ⟨hd,hx⟩ := deg j hj
    have ml (p : 0 < n.d j) : j ∈ l.X := by
      have ne : j ≠ i := fun e => unused (e ▸ List.count_pos_iff.mp
        (show 0 < m.d j by omega))
      exact (List.mem_erase_of_ne ne).mpr (hx p)
    refine ⟨?_,ml⟩
    by_cases mem : j ∈ l.U
    · have old : j ∈ m.U := (List.erase_sublist.append_right _).subset mem
      rw [← hd,l.degree mem,m.degree old]
    have zero : l.d j = 0 := List.count_eq_zero.mpr (fun e => mem (run.lin.cover _ e))
    exact zero.trans (Nat.eq_zero_of_not_pos (fun e => mem (List.mem_append_left _ (ml e)))).symm⟩
  have := List.length_pos_of_mem hi
  simp only [l,List.length_erase_of_mem hi] at le
  omega

/-! ## The half of a private comparison where the common bit is free -/

def Opposite (σ : State145) (a : Nat → Nat) (i j : Nat) : Domain :=
  fun x => σ.Dom x ∧ signBit σ x (a i) ≠ signBit σ x (a j)

def OppositePrice (σ : State145) (n : Net) (a : Nat → Nat) (i j : Nat) : Prop :=
  ∀ m : Net, Runs (Opposite σ a i j) (target σ) m → m.X ⊆ n.X →
    (∀ w ∈ m.X, ∀ x, Opposite σ a i j x → m.v x w = n.v x w) → n.price ≤ m.price + 8

structure TwinFlip (σ : State145) (n : Net) (a : Nat → Nat) (i j : Nat) (z : Bits) : Prop where
  shift : Shift σ z
  left : z (a i) = true
  right : z (a j) = true
  rest : ∀ l ∈ σ.Re, l ≠ a i → l ≠ a j → z l = false
  turns : ∀ x, Opposite σ a i j x → Opposite σ a i j (xorDir x z) ∧
    target σ x = target σ (xorDir x z)
  moves : ∀ x, σ.Dom x → n.v x i ≠ n.v (xorDir x z) i ∧ n.v x j ≠ n.v (xorDir x z) j
  other : ∀ w ∈ n.X, w ≠ i → w ≠ j → Steady σ n z w

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem opp_varies : ¬Fixed (Opposite σ a i j) (target σ) := by
  obtain ⟨_,b,_,cmp⟩ := h.comparison
  have hh := h.high (!b)
  intro fixed
  apply varies_large (h.sub (!b)).inst (by omega)
  apply (sub_target h.fit.inst (h.sub (!b))).fixed
  apply fixed.restrict
  intro x hx
  obtain ⟨hx,ex⟩ :=
    (cut_dom11 h.fit.inst (boolLinear_pair114 (a i) (a j)) h.pivot h.odd (!b) x).mp hx
  refine ⟨hx,?_⟩
  rcases cmp with he|he
  · exact he.opp ex
  exact Ne.symm (he.opp (by simpa only [xor11,Bool.xor_comm] using ex))

theorem twins : ∃ z, TwinFlip σ n a i j z := by
  obtain ⟨z,hz,zi,zj,rest⟩ := h.flip
  refine ⟨z,hz,zi,zj,rest,?_,?_,?_⟩
  · rintro x ⟨hx,ne⟩
    refine ⟨⟨dom_translate hx hz,?_⟩,FlipPair.cancel h.inst h.pair.left h.pair.right
      (h.pair.ne h.pivot h.odd) ne zi zj rest⟩
    simpa [signBit,xorDir,zi,zj] using ne
  · intro x hx
    have move {t} (ht : t ∈ n.X) (eq : z (a t) = true) : n.v x t ≠ n.v (xorDir x z) t := by
      intro e
      have := (h.reads _ ht).2.symm.agree hx (dom_translate hx hz) e
      simp [coord,xorDir,eq] at this
    exact ⟨move h.left zi,move h.right zj⟩
  intro w hw wi wj x hx
  have inj {t} := h.reads.injective (j := t) h.opt (nonconstant h.inst (by have := h.big;omega)) hw
  have he := rest _ (h.read_real (List.mem_map_of_mem hw))
    (fun e => wi (inj h.left e)) (fun e => wj (inj h.right e))
  exact (h.reads _ hw).2.agree hx (dom_translate hx hz) (by simp [coord,xorDir,he])

theorem clash_opp : Same (Opposite σ a i j) (n.port j) (n.port i) := by
  obtain ⟨τ,b,_,cmp⟩ := h.comparison
  apply (h.clash (!b)).symm.restrict
  rintro x ⟨hx,ne⟩
  apply (cut_dom11 h.fit.inst (boolLinear_pair114 (a i) (a j)) h.pivot h.odd (!b) x).mpr
  refine ⟨hx,Bool.eq_not_of_ne fun eq => ne ?_⟩
  rcases cmp with cmp|cmp
  · exact cmp.equal ((cmp.dom x).mpr ⟨hx,eq⟩)
  exact (cmp.equal ((cmp.dom x).mpr ⟨hx,by simpa only [xor11,Bool.xor_comm] using eq⟩)).symm

end ClosePair

namespace TwinFlip
variable (hf : TwinFlip σ n a i j z)
include hf

theorem free (nd : m.X.Nodup) (sub : m.X ⊆ n.X) (val : m.v = n.v) (no : j ∉ m.X) :
    FreeAt (Opposite σ a i j) (target σ) m.v (m.X.erase i) i := by
  rw [val]
  intro x hx
  refine ⟨_,(hf.turns _ hx).1,(hf.turns _ hx).2,?_,(hf.moves _ hx.1).1⟩
  intro w hw
  obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hw
  exact hf.other _ (sub mem) ne (fun e => no (e ▸ mem)) _ hx.1

end TwinFlip

/-! ## Accounting for both outside positions of a comparison -/

namespace TwinFlip
variable (hf : TwinFlip σ n a i j z)
include hf

theorem sample (sub : W ⊆ n.X) (ni : i ∉ W) (nj : j ∉ W) (d : Bool) :
    Represents (Opposite σ a i j) (fun x => Opposite σ a i j x ∧ n.v x i = d)
      (target σ) n.v W := by
  apply FreeAt.select (q := i)
  intro x hx
  refine ⟨_,(hf.turns _ hx).1,(hf.turns _ hx).2,?_,(hf.moves _ hx.1).1⟩
  intro l hl
  exact hf.other _ (sub hl) (fun e => ni (e ▸ hl)) (fun e => nj (e ▸ hl)) _ hx.1

theorem lower (bound : OppositePrice σ n a i j)
    (run : Runs (fun x => Opposite σ a i j x ∧ n.v x i = b) (target σ) m)
    (val : m.v = n.v) (sub : m.X ⊆ n.X) (ni : i ∉ m.X) (nj : j ∉ m.X) :
    n.price ≤ m.price + 8 := by
  obtain ⟨t,run',hx,agree,price⟩ := (hf.sample sub ni nj b).lift run rfl val
  have := bound _ run' (hx.symm ▸ sub) agree
  rw [Net.price,Net.price,hx,price] at this
  exact this

end TwinFlip

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem opposite_fixed (d : Bool) :
    Fixed (fun x => Opposite σ a i j x ∧ n.v x i = d) (n.port i) ∧
    Fixed (fun x => Opposite σ a i j x ∧ n.v x i = d) (n.port j) := by
  have fi : Fixed (fun x => Opposite σ a i j x ∧ n.v x i = d) (n.port i) :=
    ⟨_,fun _ e => e.2⟩
  exact ⟨fi,(h.clash_opp.restrict (fun _ hx => hx.1)).fixed fi⟩

theorem cost_both (bound : OppositePrice σ n a i j)
    (run : Runs (Opposite σ a i j) (target σ) m) (hm : Basic m) (sub : m.X ⊆ n.X)
    (val : m.v = n.v) (hi : i ∈ m.X) (hj : j ∈ m.X) :
    n.price + m.d i + m.d j ≤ m.price + 6 := by
  obtain ⟨z,hf⟩ := h.twins
  let D x := Opposite σ a i j x ∧ n.v x i = false
  have run' := run.restrict (E := D) (fun _ e => e.1)
  have no : ¬Fixed D (target σ) := (hf.sample (List.nil_subset _) (by simp)
    (by simp) false).varies h.opp_varies
  obtain ⟨fi,fj⟩ := h.opposite_fixed false
  obtain ⟨_,_,mv,fee⟩ := run'.lin.fix_pair run'.holds hi hj h.ne (by rw [val];exact fi)
    (by rw [val];exact fj)
  obtain ⟨t,_,tr,hx,price⟩ := run'.move hm no mv
  have nd := run.lin.inputs
  have off : i ∉ t.X ∧ j ∉ t.X := by
    rw [hx]
    exact ⟨fun e => (nd.mem_erase_iff.mp (List.mem_of_mem_erase e)).1 rfl,
      fun e => ((nd.erase i).mem_erase_iff.mp e).1 rfl⟩
  have := hf.lower bound tr.run (tr.val.trans val) (fun _ e => sub (tr.inputs _ e)) off.1 off.2
  unfold Net.linearCost at price
  unfold Net.d Net.L
  omega

end ClosePair

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem ext_live : Live k.G k.o := by rw [h.prog,h.output];exact h.live

theorem cost_all (bound : OppositePrice σ n a i j) :
    k.d g.dst + k.d i + k.d j + (s₁.length - 3) ≤ 3 := by
  obtain ⟨z,hf⟩ := h.twins
  let D x := Opposite σ a i j x ∧ n.v x i = false
  have no : ¬Fixed D (target σ) := (hf.sample (List.nil_subset _) (by simp)
    (by simp) false).varies h.opp_varies
  have run := h.run.restrict (E := D) (fun _ e => e.1.1)
  have sub : [g.dst,i,j] ⊆ k.X := by
    rw [h.inputs];simp [List.cons_subset,h.left_kept,h.right_kept]
  have nd : [g.dst,i,j].Nodup := by
    simp [h.ne,(h.fresh (List.mem_append_left _ h.left)).symm,
      (h.fresh (List.mem_append_left _ h.right)).symm]
  obtain ⟨fi,fj⟩ := h.opposite_fixed false
  obtain ⟨m,f,tr⟩ := run.trace_inputs h.ext_live no sub nd (by
    intro w hw
    rw [Net.port,h.value']
    simp at hw
    rcases hw with rfl|rfl|rfl
    · exact h.shut.restrict (fun _ e => e.1)
    · exact fi
    exact fj) (by
      intro s hs
      have he : omitNames [g.dst,i,j] s = omitNames [i,j] s := by
        apply List.filter_congr
        intro w hw; simp [show w ≠ g.dst from fun e => h.row_free hs (e ▸ hw)]
      rw [he]
      exact h.width [i,j] (by simp) s (h.rows hs))
  have sub' : m.X ⊆ n.X := by
    intro w hw
    obtain ⟨hm,ne⟩ := mem_omit.mp (tr.inputs ▸ hw)
    rw [h.inputs] at hm
    exact List.mem_of_mem_erase ((List.mem_cons.mp hm).resolve_left (fun e => ne (by simp [e])))
  have := hf.lower bound tr.run (tr.val.trans h.value') sub'
    (fun e => (mem_omit.mp (tr.inputs ▸ e)).2 (by simp))
    (fun e => (mem_omit.mp (tr.inputs ▸ e)).2 (by simp))
  have := h.fee
  have pr := tr.price
  simp at pr
  omega

end PairTail

end KnuthNet
