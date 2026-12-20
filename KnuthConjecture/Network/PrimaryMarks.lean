import KnuthConjecture.Network.Parallel
import KnuthConjecture.Network.PrimaryLiteral

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {σ : State145} {i p q : Nat} {b : Bool} {s : Sig} {n m : Net}
    {f : Wiring} {D : Domain} {A : Sig → Prop}

/-- An affine signal constant on one half of a linear cut is constant
    everywhere or agrees with the cutting form up to phase. -/
theorem Affine.on_half {u : Sig} (hu : BoolLinearForm u) (ha : Affine σ.Dom s) (h : Inst11 σ) (hp : p ∈ σ.Fp)
    (ho : u (σ.dir p) = true) (hf : Fixed (cut11 σ u p b).Dom s) :
    Fixed σ.Dom s ∨ Same σ.Dom s u := by
  obtain ⟨l, hl, hs⟩ := ha
  have hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) (σ.dir p) := by
    refine ⟨σ.Fp.map (fun q => decide (q = p)), ?_⟩
    funext j
    simp [spanShift_map145, lin145_unit _ _ h.pre.chart.nodup p j hp]
  obtain ⟨c, hc⟩ := hf
  have he (x) (hx : σ.Dom x) :
      s x = Bool.xor c (Bool.xor b (u x) && l (σ.dir p)) := by
    by_cases e : u x = b
    · simpa [e] using hc x ((cut_dom11 h hu hp ho b x).mpr ⟨hx, e⟩)
    have ht := dom_translate hx hz
    have heq := hc _ ((cut_dom11 h hu hp ho b _).mpr
      ⟨ht, by simp [hu.map_xor, ho, Bool.eq_not_of_ne e]⟩)
    have hd := hs.diff ht hx
    rw [heq, hl.map_xor, Bool.xor_comm (l x), Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hd
    rw [Bool.eq_not_of_ne e]
    simp [← hd]
  cases e : l (σ.dir p)
  · exact .inl ⟨c, fun x hx => by simpa [e] using he x hx⟩
  · exact .inr (Same.of_phase (b := Bool.xor c b) (fun x hx => by
      simpa [e, Bool.xor_assoc] using he x hx))

theorem Opt.only_primary (h : Opt σ.Dom (target σ) (Input σ) n) (hi : Inst11 σ)
    (hb : Basic n) (ht : ¬Fixed σ.Dom (target σ)) (hq : q ∈ n.X)
    (hs : Same σ.Dom (n.port q) (coord i)) (hp : p ∈ σ.Fp) (ho : σ.dir p i = true)
    {j : Nat} (hj : j ∈ n.U) (hf : Fixed (cut11 σ (input11 i) p b).Dom (n.port j)) :
    j = q := by
  have he := (h.affine j hj).on_half (coordinateEvaluation_boolLinear i) hi hp ho hf
  rcases List.mem_append.mp hj with hx | hy
  · exact h.distinct ht j hx q hq ((he.resolve_left (h.nonconstant ht j hx)).trans hs.symm)
  exact (h.aux_not_input ht hb hy hq ((he.resolve_left (h.aux_varies ht hb hy)).trans hs.symm)).elim

/-- At zero bonus, no ordinary gate can be marked when only one primary
    port is marked. Each surviving gate is nonconstant by optimality of
    the rebuilt network. Bypassed gates inherit that property. -/
private theorem Chain.varies_after {U : List Nat} {G : Program} {o : Nat} {v : Values}
    (h : Chain U G o) (ha : Action f G) (hf : Faithful D v f (U ++ ids G))
    (hu : ∀ j ∈ U, f j ≠ none → ¬Fixed D (wire v j))
    (hn : ∀ j ∈ ids G, f j ≠ none)
    (hv : ∀ g ∈ rewrite f G, ¬Fixed D (wire v g.dst)) :
    ∀ j ∈ ids G, ¬Fixed D (wire v j) := by
  induction G generalizing U with
  | nil => simp [ids]
  | cons g G ih =>
    have hd := hn g.dst List.mem_cons_self
    have ht := ha.head
    have copy (j) (hj : j ∈ U) (hne : f j ≠ none) (he : f g.dst = f j) :
        ¬Fixed D (wire v g.dst) := by
      have hh := hf g.dst (List.mem_append_right _ List.mem_cons_self)
      rw [he] at hh
      exact fun hc => hu _ hj hne ((hf j (List.mem_append_left _ hj)).fixed (hh.symm.fixed hc))
    have hg : ¬Fixed D (wire v g.dst) := by
      cases ea : f g.a <;> cases eb : f g.b
      · simp [Box.step, ea, eb, hd] at ht
      · apply copy _ h.2.1 (by simp [eb])
        simp [Box.step, ea, eb, hd] at ht
        exact ht.trans eb.symm
      · apply copy _ h.1 (by simp [ea])
        simp [Box.step, ea, eb, hd] at ht
        exact ht.trans ea.symm
      · rename_i u w
        exact hv {g with a := u, b := w} (by simp [rewrite, Box.image, ea, eb])
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hg
    apply ih h.2.2.2 ha.tail _ _ (fun k hk => hn k (List.mem_cons_of_mem _ hk)) _ j hj
    · intro k hk
      apply hf
      simpa [ids, or_assoc, or_left_comm, or_comm] using hk
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact fun _ => hg
      exact hu k hk
    · intro a ha'
      exact hv a (List.mem_filterMap.mpr (by
        obtain ⟨g', hm, he⟩ := List.mem_filterMap.mp ha'
        exact ⟨g', List.mem_cons_of_mem _ hm, he⟩))

theorem Rebuilt.gates_vary (hr : Rebuilt D s n m f) (h : Runs D s n)
    (hd : ∀ g ∈ n.G, g.a ≠ g.b) (ho : Opt D s A m) (ht : ¬Fixed D s)
    (hu : ∀ j ∈ n.P, Fixed D (n.port j) → j = q) (hz : bonus f n.G n.o = 0) :
    ∀ j ∈ ids n.G, ¬Fixed D (n.port j) := by
  apply h.chain.on_ports.varies_after hr.action hr.faithful
  · exact fun j hj hn hf => hn ((hr.marks j hj).mpr hf)
  · intro j hj he
    have := h.chain.branch_bonus hr.action hd
      (fun i hi hi' => hu i hi ((hr.marks i hi).mp hi')) hj he
    omega
  · intro g hg
    have he := ho.essential ht (show g ∈ m.G by rwa [hr.prog])
    rw [Net.port, hr.val] at he
    exact fun hf => he (.inl hf)

#print axioms Opt.only_primary
#print axioms Rebuilt.gates_vary

end KnuthNet
