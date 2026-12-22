import KnuthConjecture.Network.CubeFace
import KnuthConjecture.Network.TwoInterior

set_option autoImplicit false

/-! # The number of linear masks

An AND output contributes the zero mask. If no primary feeds an
AND directly, only XOR outputs can carry nonzero masks into ANDs.
Without a symmetry, at least as many such XORs as independent
coordinates must occur.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet

theorem short_kernel {σ : State145} (hi : Inst37 σ) {L : List Sig}
    (linear : ∀ l ∈ L, BoolLinearForm l) (len : L.length < σ.Fp.length) :
    ∃ z, Shift σ z ∧ z ≠ (fun _ => false) ∧ ∀ l ∈ L, l z = false := by
  let B := chartDirs σ.Fp σ.dir
  let M := L.map (fun s => B.map s)
  have hl : ∀ l ∈ M, l.length = σ.Fp.length := by
    intro l hm
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    simp [B, chartDirs]
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_lt len
  rw [← show M.length = L.length from List.length_map _]
  apply length_ge_of_ann0_145 _ M hl
  intro v hv ho
  let z := spanShift B v
  have hz : Shift σ z := ⟨v, by funext i; simp [z, B]⟩
  have zero (l) (hm : l ∈ L) : l z = false := by
    rw [show z = spanShift B v from rfl, linear_dot11 (linear _ hm)]
    exact ho _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have hn : z = fun _ => false := Classical.byContradiction fun ne => no ⟨z,hz,ne,zero⟩
  apply full (inst11_of_inst37 hi) hi.noAux v hv
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((mem_freq (inst11_of_inst37 hi) _).mp hu)
  rw [← spanShift_chart37]
  exact congrFun hn i

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Nat → Sig} {z : Bits}
  {g : Box} {G : Program}

structure Masks (n : Net) (a : Nat → Nat) (b : Nat → Sig) : Prop where
  ordinary : n.Y = []
  rows : n.R = []
  chain : Chain n.X n.G n.o
  linear : ∀ i, BoolLinearForm (b i)
  input : ∀ i ∈ n.X, b i = coord (a i)
  rule : ∀ g ∈ n.G, b g.dst = if g.conj then fun _ => false else
    fun v => xor (b g.a v) (b g.b v)

theorem Runs.masks {D : Domain} {s : Sig} (hr : Runs D s n) (hy : n.Y = []) (a : Nat → Nat) :
    ∃ b, Masks n a b := by
  have hc : Chain n.X n.G n.o := by simpa [Net.U, hy] using hr.chain
  have hnil := hr.lin.square.size
  rw [hy, List.length_nil] at hnil
  obtain ⟨b,hb,he,hg⟩ := hc.parts (l := fun i => coord (a i))
    (fun _ => coordinateEvaluation_boolLinear _)
  exact ⟨_, hy, List.eq_nil_of_length_eq_zero hnil, hc, hb, he, hg⟩

namespace Masks

variable (m : Masks n a b)
include m

theorem gate (hg : g ∈ n.G)
    (hz : g.conj = true → b g.a z = false ∧ b g.b z = false) :
    b g.dst z = xor (b g.a z) (b g.b z) ∧
      (g.conj = true → b g.a z = false ∧ b g.b z = false) := by
  refine ⟨?_, hz⟩
  rw [m.rule _ hg]
  split
  · rename_i h; simp [(hz h).1, (hz h).2]
  rfl

theorem symmetry (hz : Shift σ z) (hn : z ≠ fun _ => false)
    (fixed : ∀ g ∈ n.G, g.conj = true → b g.a z = false ∧ b g.b z = false) :
    Symmetry σ n a := by
  refine ⟨z, hz, hn, fun i => b i z, ⟨by simp [m.rows], fun g hg =>
    m.gate hg (fixed _ hg)⟩, fun i hm => congrFun (m.input _ hm) z⟩

theorem xor_bound (hi : Inst37 σ) (rigid : ¬Symmetry σ n a)
    (no : ∀ i ∈ n.X, ¬AndInput n i) (sub : G ⊆ n.G)
    (hc : ∀ g ∈ n.G, g.conj = true → ∀ i, g.reads i → i ∈ n.X ++ ids G) :
    σ.Fp.length ≤ (G.filter (fun g => !g.conj)).length := by
  let L := (G.filter (fun g => !g.conj)).map (fun h => b h.dst)
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨z,hz,ne,zero⟩ := short_kernel hi (L := L) (by
    intro l hl
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
    exact m.linear _) (by simpa [L] using small)
  apply rigid
  apply m.symmetry hz ne
  intro g hg hand
  have fix (i) (hr : g.reads i) : b i z = false := by
    rcases List.mem_append.mp (hc _ hg hand i hr) with hm | hm
    · exact (no i hm ⟨g,hg,hand,hr⟩).elim
    obtain ⟨u,hu,rfl⟩ := mem_ids.mp hm
    by_cases h : u.conj = true
    · rw [m.rule u (sub hu), ite_eq_left h]
    exact zero _ (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu, by simp [h]⟩,rfl⟩)
  exact ⟨fix _ (.inl rfl), fix _ (.inr rfl)⟩

theorem and_bound (hi : Inst37 σ) (rigid : ¬Symmetry σ n a)
    (run : Runs σ.Dom (target σ) n) :
    σ.Fp.length ≤ 2 * (n.G.filter Box.conj).length := by
  let A := n.G.filter Box.conj
  have hc : CoversAnd n.G (A.map Box.a ++ A.map Box.b) := by
    intro g hg hand
    have hm : g ∈ A := List.mem_filter.mpr ⟨hg,hand⟩
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem hm),
      List.mem_append_right _ (List.mem_map_of_mem hm)⟩
  have := hc.rank hi run m.ordinary rigid
  simpa only [List.length_append, List.length_map, Nat.two_mul] using this

theorem terminal (hi : Inst37 σ) (rigid : ¬Symmetry σ n a)
    (no : ∀ i ∈ n.X, ¬AndInput n i)
    (run : Runs σ.Dom (target σ) n) (live : Live n.G n.o)
    (lo : 3 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 4)
    (le : n.G.length + 6 ≤ 3 * σ.Fp.length) :
    σ.Fp.length = 4 ∧ ∃ G g h, n.G = G ++ [g] ∧ g.dst = n.o ∧
      g.conj = true ∧ G.filter Box.conj = [h] := by
  have count := (List.filter_append_perm Box.conj n.G).length_eq
  rw [List.length_append] at count
  have ax := m.and_bound hi rigid run
  have nc : n.G.reverse ≠ [] := by
    intro he
    have eq := List.reverse_eq_nil_iff.mp he
    rw [eq, List.filter_nil, List.length_nil] at ax
    omega
  obtain ⟨g, T, rev⟩ := List.exists_cons_of_ne_nil nc
  let G := T.reverse
  have eq : n.G = G ++ [g] := by
    simpa [G] using congrArg List.reverse rev
  have last := (show Chain n.X (G ++ [g]) n.o from eq ▸ m.chain).last (eq ▸ live)
  have part : G ⊆ n.G := fun _ h => eq.symm ▸ List.mem_append_left _ h
  have xx := m.xor_bound hi rigid no part (by
    intro t ht _ i hr
    have hu := m.chain.cover i (hr.ref ht n.o)
    rw [eq, ids, List.map_append, List.map_singleton] at hu
    rcases List.mem_append.mp hu with hm | hm
    · exact List.mem_append_left _ hm
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_right _ hm
    exact (last.2 _ (eq ▸ ht) ((List.mem_singleton.mp hm) ▸ hr)).elim)
  have size := (List.filter_append_perm Box.conj G).length_eq
  rw [List.length_append] at size
  have add := congrArg List.length eq
  rw [List.length_append, List.length_singleton] at add
  have ands : 2 ≤ (n.G.filter Box.conj).length := by omega
  have xs : (G.filter (fun t => !t.conj)).length ≤
      (n.G.filter (fun t => !t.conj)).length := by
    rw [eq, List.filter_append, List.length_append]; omega
  have small : σ.Fp.length = 4 := by omega
  have final : g.conj = true := by
    apply Classical.byContradiction
    intro he
    rw [eq,List.filter_append,List.filter_cons, ite_eq_right he,List.filter_nil,List.append_nil] at ands
    omega
  obtain ⟨h,hh⟩ := List.length_eq_one_iff.mp
    (show (G.filter Box.conj).length = 1 by
      rw [eq,List.filter_append,List.filter_cons, ite_eq_left final,List.filter_nil,
        List.length_append, List.length_singleton] at ands
      omega)
  exact ⟨small,G,g,h,eq,last.1,final,hh⟩

#print axioms terminal

end Masks

end KnuthNet
