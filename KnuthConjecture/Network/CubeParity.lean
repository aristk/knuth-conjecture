import KnuthConjecture.Network.AndDegree
import KnuthConjecture.Network.CubeLabels

set_option autoImplicit false

/-! # The fourth difference of the critical five-sign test

All signs start positive. Flipping one more sign lowers the sum by
two. Over the binary field, taking this difference four times leaves
just the two endpoints, since all the intermediate coefficients are
even. The test changes from sum five to sum minus three.
-/

namespace KnuthNet.Degree

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {i : Nat} {x z : Bits} {Z : List Bits} {s : Sig}

theorem shift_test (Z : List Bits) (x z : Bits) (s : Sig) :
    test x Z (fun y => s (xorDir y z)) = test (xorDir x z) Z s := by
  induction Z generalizing s with
  | nil => rfl
  | cons u Z ih =>
    rw [test,test,← ih]
    apply congrArg
    funext y
    simp [delta, show xorDir (xorDir y u) z = xorDir (xorDir y z) u by
      funext i; simp [xorDir,Bool.xor_left_comm,Bool.xor_comm]]

theorem split_test (hx : σ.Dom x) (hs : ∀ t ∈ Z, Shift σ t) (z : Bits) (s : Sig) :
    test x (z :: Z) s = xor (test x Z s) (test (xorDir x z) Z s) := by
  rw [test]
  unfold delta
  rw [(test_parity hx hs).add,shift_test]

def rise : Nat → Int → Bool
  | 0, t => decide (t % 3 = 0)
  | k+1, t => xor (rise k t) (rise k (t-2))

theorem rise_two (k : Nat) (t : Int) :
    rise (k+2) t = xor (rise k t) (rise k (t-4)) := by
  rw [rise,rise,rise,show t-2-2 = t-4 by omega]
  simp

theorem rise_four (t : Int) : rise 4 t = xor (rise 0 t) (rise 0 (t-8)) := by
  rw [rise_two 2,rise_two 0,rise_two 0,show t-4-4 = t-8 by omega]
  simp

def total (σ : State145) (x : Bits) := (σ.Re.map (term σ x)).sum

theorem _root_.KnuthChart.Solo.total_sub (h : Solo σ i z) (hi : Inst37 σ) (x : Bits) :
    total σ (xorDir x z) = total σ x - 2 * term σ x i := by
  have same (j) (hj : j ∈ σ.Re.erase i) : term σ (xorDir x z) j = term σ x j := by
    obtain ⟨ne,mem⟩ := hi.normal.Renodup.mem_erase_iff.mp hj
    exact congrArg signZ ((signBit_eq σ j).mpr (by simp [xorDir,h.rest _ mem ne]))
  have neg : term σ (xorDir x z) i = -term σ x i := by
    simp [term,signBit,xorDir,h.flip,signZ_not]
  unfold total
  rw [sum_map_perm_int145 _ (List.perm_cons_erase h.real),
    sum_map_perm_int145 (term σ x) (List.perm_cons_erase h.real),
    List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.map_congr_left same,neg]
  omega

theorem directions (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length) (hb : Balanced σ)
    (L : List Nat) (sub : L ⊆ σ.Re) (nd : L.Nodup) :
    ∃ Z : List Bits, Z.length = L.length ∧ (∀ t ∈ Z, Shift σ t) ∧
      ∀ x, σ.Dom x → (∀ j ∈ L, term σ x j = 1) → test x Z (target σ) = rise L.length (total σ x) := by
  induction L with
  | nil =>
    refine ⟨[],rfl,by simp,fun x _ _ => ?_⟩
    rw [test,List.length_nil,rise,Bool.eq_iff_iff,target_iff (inst11_of_inst37 hi),
      decide_eq_true_iff]
    have : bias σ % 3 = 0 := hb.1
    unfold total
    omega
  | cons i L ih =>
    obtain ⟨hm,sub⟩ := List.cons_subset.mp sub
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz⟩ := independent_solo hi hd hm
    obtain ⟨Z,len,hs,eq⟩ := ih sub nd
    refine ⟨z :: Z,by simp [len],fun u hu => (List.mem_cons.mp hu).elim
      (fun e => e.symm ▸ hz.shift) (hs u),fun x hx pos => ?_⟩
    have old (j) (hj : j ∈ L) := pos j (List.mem_cons_of_mem _ hj)
    have keep (j) (hj : j ∈ L) : term σ (xorDir x z) j = 1 := by
      have off := hz.rest j (sub hj) (fun e => ne (e ▸ hj))
      simpa [term,signBit,xorDir,off] using old j hj
    rw [split_test hx hs,eq x hx old,eq _ (dom_translate hx hz.shift) keep,
      hz.total_sub hi x,pos i List.mem_cons_self,List.length_cons,rise,show (2:Int) * 1 = 2 from rfl]

theorem critical_parity (hi : Inst37 σ) (hd : σ.Fp.length = 5)
    (hm : σ.Re.length = 5) (hb : Balanced σ) :
    ∃ x Z, σ.Dom x ∧ Z.length = 4 ∧ (∀ t ∈ Z, Shift σ t) ∧ test x Z (target σ) = true := by
  have eq := hm.trans hd.symm
  obtain ⟨x,hx,he⟩ := (cube_free hi eq).oriented false (fun _ => false)
  have pos (i) (hi : i ∈ σ.Re) : term σ x i = 1 :=
    congrArg signZ (show signBit σ x i = false by simpa [oriented] using he i hi)
  obtain ⟨i,hy⟩ := List.exists_mem_of_ne_nil σ.Re
    (List.ne_nil_of_length_pos (by omega))
  obtain ⟨Z,len,hs,test⟩ := directions hi eq hb (σ.Re.erase i)
    List.erase_subset (hi.normal.Renodup.erase i)
  have size : (σ.Re.erase i).length = 4 := by rw [List.length_erase_of_mem hy,hm]
  have sum : total σ x = 5 := by
    unfold total
    rw [List.map_congr_left pos,List.map_const',hm]
    rfl
  refine ⟨x,Z,hx,len.trans size,hs,?_⟩
  rw [test _ hx (fun _ e => pos _ (List.erase_subset e)),size,sum,rise_four]
  rfl

theorem cube_ands {n : Net} {a : Nat → Nat} (hi : Inst37 σ) (hd : σ.Fp.length = 5)
    (hm : σ.Re.length = 5) (hb : Balanced σ) (ha : Reads σ n a)
    (run : Runs σ.Dom (target σ) n) (chain : Chain n.X n.G n.o)
    (hn : ¬Symmetry σ n a) : 4 ≤ (n.G.filter Box.conj).length := by
  obtain ⟨x,Z,hx,len,hs,odd⟩ := critical_parity hi hd hm hb
  obtain ⟨z,hz,flip⟩ := balanced_flip (inst11_of_inst37 hi) hb
  have shifts (t) (ht : t ∈ z :: Z) : Shift σ t :=
    (List.mem_cons.mp ht).elim (fun e => e.symm ▸ hz) (hs t)
  have blind := affine_blind (v := n.v) (U := n.X) hx shifts (by
    intro u hu i he
    refine ⟨u (a i),fun y hy => ?_⟩
    exact (Bool.xor_comm _ _).trans (ha.delta (shifts _ hu) hy i he))
  have pairing (p : Sig) (h : ∀ y, σ.Dom y → p (xorDir y z) = !p y) :
      focus (test x (z :: Z)) p (target σ) = true := by
    apply Eq.trans _ odd
    apply (test_parity hx hs).congr
    intro y hy
    simp only [delta,h y hy,← flip_target (inst11_of_inst37 hi) hb y flip]
    cases p y <;> simp
  apply Nat.le_of_not_gt
  intro low
  have same := blind.preserve (test_parity hx shifts) chain run.sound run.result
    (by rw [List.length_cons];omega) (t := fun x => xorDir x z) pairing
    (fun _ h => dom_translate h hz)
    (fun i he => ⟨z (a i),fun _ h => ha.delta hz h i he⟩)
  apply hn
  refine ⟨z,hz,?_,_,run.labels hx (dom_translate hx hz)
    (fun g hg hc => same _ hg hc _ hx),ha.delta hz hx⟩
  obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil σ.Re (List.ne_nil_of_length_pos (by omega))
  have := flip i mem
  intro e
  rw [e] at this
  contradiction

#print axioms cube_ands

end KnuthNet.Degree
