import KnuthConjecture.Network.SixBasis
import KnuthConjecture.Network.BlockedFace

set_option autoImplicit false

/-! # The shape of a small program on six signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {s : Sig} {D : Domain} {A : Sig → Prop}

/-- At low excess the ordinary representation retains all input names.
    Use the actual first gate to choose the order of the sample columns. -/
theorem Opt.active (h : Opt D s A n) (hb : Basic n) (ht : ¬Fixed D s)
    (he : n.surplus ≤ 3) (hl : 2 ≤ n.X.length) :
    ∃ (g : Box) (G : Program) (v : Values) (o : Nat), Active D s n.X (g :: G) v o ∧
      (g :: G).length = n.gates ∧ ∀ i ∈ n.X, wire v i = n.port i := by
  obtain ⟨m, ho, _, hx, hy, hr, hp, hv, _⟩ := h.ordinary hb (h.no_pair ht hb.normal) he
  have hc : Chain n.X m.G m.o := by simpa [Net.U, hx, hy] using ho.run.chain
  have hg : m.G.length = n.gates := by simpa [Net.price, Net.gates, hr, hx] using hp
  have := h.run.inputs_le hb
  have hu : ∀ i ∈ n.X, i ∈ refs m.G m.o := by
    intro i hi
    have hu := ho.used i (hx.symm ▸ hi)
    simpa [Net.L, hr, Net.P, mem_ports, Net.U, hx, hy, hi] using hu
  obtain ⟨g, G, hh⟩ : ∃ g G, m.G = g :: G := by
    cases eq : m.G with
    | nil => rw [eq, List.length_nil] at hg; omega
    | cons g G => exact ⟨_, _, rfl⟩
  refine ⟨g, G, m.v, m.o, ?_⟩
  rw [← hh]
  exact ⟨⟨hc, ho.run.sound, ho.run.result, ho.live, hu, h.run.lin.inputs, ho.different ht⟩, hg, hv⟩

namespace Six

variable {q u v k d : Nat} {R : List Nat}

/-- If five inputs are used the dependent coordinate must be the
    omitted one. With six inputs it is an additional column. -/
private theorem columns (hi : Inst37 σ) (hm : σ.Re.length = 6)
    (hp : σ.Re.Perm (q :: u :: v :: R))
    (ha : Reads σ n a) (hn : (n.X.map a).Nodup) (hl : 5 ≤ n.X.length)
    (hu : n.X.length = 5 → q ∉ n.X.map a) :
    ∃ read : Bool, n.X.length = (if read then 6 else 5) ∧
      (n.X.map a).Perm (u :: v :: (if read then q :: R else R)) := by
  have sub (j) (hj : j ∈ n.X.map a) : j ∈ σ.Re := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha i hi').1
  have := nodup_length_le145 _ _ hn sub
  rw [List.length_map] at this
  by_cases he : n.X.length = 5
  · have len := hp.length_eq
    simp only [List.length_cons] at len
    refine ⟨false, he, perm_of_nodup_subset145 _ (u :: v :: R) hn ?_ ?_⟩
    · intro j hj
      exact (List.mem_cons.mp (hp.mem_iff.mp (sub j hj))).resolve_left (fun e => hu he (e ▸ hj))
    rw [List.length_map, List.length_cons, List.length_cons]
    omega
  have h := perm_of_nodup_subset145 _ _ hn sub (by rw [List.length_map]; omega)
  exact ⟨true, by simp; omega, (h.trans hp).trans (List.perm_middle (l₁ := [u,v])).symm⟩

theorem reduction (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (hv : n.price ≤ 11 ∨ n.price ≤ 12 ∧ TriangleFree σ ∧ ¬Balanced σ) :
    ∃ k d p c read, k ≤ 2 ∧ d ≤ 3 ∧ 2 ≤ k + d ∧ search k d p c read = true := by
  have pe : phi11 σ = 18 := by rw [phi11, hi.noAux, hd, hm]; rfl
  have ht := nonconstant hi (by omega)
  have hl := (ho.fit (inst11_of_inst37 hi)).two_inputs hi (by omega)
  obtain ⟨a, ha⟩ := ho.src.reads
  have hs := ha.span ho.run hi (by omega) (.inl (by omega))
  have := hs.length
  have := ho.run.surplus hb
  obtain ⟨g, G, w, o, h, hlen, hw⟩ := ho.active hb ht (by omega) hl
  have hn := h.different g List.mem_cons_self
  have real (i) (hi' : i ∈ n.X) := real_of_mem hi (ha i hi').1
  have hne : a g.a ≠ a g.b := fun eq => hn (ha.injective ho ht h.chain.1 h.chain.2.1 eq)
  obtain ⟨u, v, q, R, k, d, hand, hp, hk, hd', hr, hu⟩ := arrange hi hd hm hs h.chain.1
    h.chain.2.1 (real _ h.chain.1) (real _ h.chain.2.1) hne
  have nd := nodup_map_on_gen145 a n.X h.nd (fun _ hx _ hy => ha.injective ho ht hx hy)
  obtain ⟨read, hx, hf⟩ := columns hi hm hp ha nd (by omega) hu
  have len := hp.length_eq
  simp only [List.length_cons] at len
  have num : (q :: ([a u, a v].take k ++ R.take d)).length = k + d + 1 := by
    simp only [List.length_cons, List.length_append, List.length_take, List.length_nil]
    omega
  have low := hr.three_le hi (by simp)
  obtain ⟨b, c, hc⟩ := orientation σ
  have hlim : n.price ≤ limit k d c := by
    unfold limit
    rcases hv with hv | ⟨hv, htr, hnb⟩
    · split <;> omega
    have := hr.four_le hi htr (by simp)
    split
    · rename_i hcrit
      rcases hcrit with hbad | ⟨h0, hodd⟩
      · omega
      subst c
      rw [List.length_cons] at num
      have hh := hr.balanced hi hp (by simp; omega) hc.zero (by omega)
      exact (hnb hh).elim
    exact hv
  obtain ⟨p, f, e, eq, eu, ev, er, ht'⟩ := table hi hd hm hp hr hc
  have he : Displays e w n.X (f ∘ a) := by
    intro i hi'
    rw [hw _ hi']
    exact (ht' _ (real _ hi')).same (ha _ hi').2
  have huv : u ∈ n.X ∧ v ∈ n.X ∧ u ≠ v := by
    rcases hand with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h.chain.1, h.chain.2.1, hn⟩
    exact ⟨h.chain.2.1, h.chain.1, hn.symm⟩
  let B := (n.X.erase u).erase v
  have hU : n.X.Perm (u :: v :: B) := (List.perm_cons_erase huv.1).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne huv.2.2.symm).mpr huv.2.1)).cons _)
  let V := [2,3,4].map column
  have hB : (if read then last k d p :: V else V).Perm (B.map (f ∘ a)) := by
    have perm := ((hU.map a).symm.trans hf).cons_inv.cons_inv
    have h' := (perm.map f).symm
    rw [List.map_map] at h'
    cases read <;> simpa only [V, if_true, Bool.false_eq_true, if_false, List.map_cons, eq, er] using h'
  have hg : (g :: G).length ≤ limit k d c - (if read then 6 else 5) := by
    unfold Net.price at hlim
    omega
  have ok := h.first he hg hand hU hB
  simp only [Function.comp_apply, eu, ev] at ok
  exact ⟨k, d, p, c, read, hk, hd', by omega, ok⟩

#print axioms reduction

end Six
end KnuthNet
