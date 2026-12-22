import KnuthConjecture.Network.ComparatorPorts

set_option autoImplicit false

/-! # Deleting the comparator output and the paid input -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

def Implements (τ : State145) (s : Sig) (U : List Nat) (a : Nat → Nat) (d : Nat) : Prop :=
  ∃ m, Runs τ.Dom s m ∧ m.X = U ∧ m.gates ≤ d ∧
    ∀ t ∈ U, Same τ.Dom (m.port t) (coord (a t))

variable {U W B T : List Nat} {v u w : Bits} {c : Bool}

namespace ReducedThree
variable (h : ReducedThree σ τ n a q l p i j k U W)
include h

theorem inX : p ∈ n.X ∧ q ∈ n.X :=
  ⟨h.inputs.mem_iff.mpr (by simp),h.inputs.mem_iff.mpr (by simp)⟩

theorem remove {L : List Nat} {s : Sig} {d : Nat}
    (ho : ¬Fixed τ.Dom s) (sub : L ⊆ [p,q]) (no : n.o ∉ L)
    (hd : d ≤ (refs n.G n.o).count p + (refs n.G n.o).count q ∨
      d ≤ 3 ∧ KnuthNet.Apart [p,q] n.G ∧ q ∈ L)
    (b : Nat → Bool)
    (choose : ∀ w, τ.Dom w → ∃ u, σ.Dom u ∧ s w = target σ u ∧ (∀ t ∈ U, n.v u t = n.v w t) ∧
      (∀ i ∈ [p,q], i ∉ L → n.v u i = b i) ∧
      ∀ g ∈ n.G, g.a ∈ L ∨ g.b ∈ L → n.v u g.dst = b g.dst) :
    d ≤ n.gates ∧ Implements τ s U a (n.gates - d) := by
  classical
  let e (w) := if hw : τ.Dom w then Classical.choose (choose _ hw) else w
  have he (w) (hw : τ.Dom w) : σ.Dom (e w) ∧ s w = target σ (e w) ∧
      (∀ t ∈ U, n.v (e w) t = n.v w t) ∧
      (∀ i ∈ [p,q], i ∉ L → n.v (e w) i = b i) ∧
      ∀ g ∈ n.G, g.a ∈ L ∨ g.b ∈ L → n.v (e w) g.dst = b g.dst := by
    simp only [e,dite_eq_left hw]; exact Classical.choose_spec (choose _ hw)
  have run := h.run.sample (s := s) e (fun w hw => (he w hw).1) (fun w hw => (he w hw).2.1)
  have hm : [p,q] ⊆ n.U := by
    intro w hw
    exact List.mem_append_left _ (h.inputs.mem_iff.mpr (by simp at hw ⊢; grind))
  obtain ⟨H,r,ch,sh,eq,le,lt⟩ := h.run.chain.mark_many h.live run.sound
    (fun z => ho (run.result.fixed z)) hm (by simp [h.names.1]) h.mem sub no
    (fun t ht ne => ⟨b t,fun w hw => (he w hw).2.2.2.1 t ht ne⟩)
    (fun g hg f => ⟨b g.dst,fun w hw => (he w hw).2.2.2.2 _ hg f⟩)
  let m := {n with X := U,G := H,o := r,v := n.v ∘ e}
  have mr : Runs τ.Dom s m := ⟨h.base_lin.program_ports _ _,run.holds,run.wide,ch,sh,run.result.trans eq⟩
  have cost : H.length + d ≤ n.G.length := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at le lt
    rcases hd with hd | ⟨hd,ha,hq⟩
    · omega
    have := lt ha ⟨_,hq,h.used.2⟩
    have := List.count_pos_iff.mpr h.used.1
    have := List.count_pos_iff.mpr h.used.2
    omega
  have fee : m.gates + d ≤ n.gates := by simp only [m,Net.gates];omega
  refine ⟨by omega,m,mr,rfl,by omega,?_⟩
  intro t ht
  exact (Same.of_eq (g := n.port t) (fun w hw => (he w hw).2.2.1 t ht)).trans
    ((h.read _ ht).2.restrict (fun w hw => (h.dom w hw).1))

theorem fixed (b c : Bool) (ho : ¬Fixed τ.Dom (response τ l b c)) :
    (refs n.G n.o).count p + (refs n.G n.o).count q ≤ n.gates ∧
    Implements τ (response τ l b c) U a
      (n.gates - ((refs n.G n.o).count p + (refs n.G n.o).count q)) := by
  obtain ⟨f,g,pick⟩ := h.choices
  apply h.remove (L := []) ho (by simp) (by simp) (.inl (Nat.le_refl _))
    (fun i => if i = p then xor f b else xor g c)
  intro w hw
  obtain ⟨u,hu,up,uq,us,eq⟩ := pick b c w hw
  refine ⟨u,hu,eq,us,?_,by simp⟩
  intro t ht _
  simp at ht
  rcases ht with rfl | rfl <;> simp [up,uq,h.names.1.symm]

theorem remove_three : 3 ≤ n.gates ∧ Implements τ (target τ) U a (n.gates - 3) := by
  have cp := List.count_pos_iff.mpr h.used.1
  have cq := List.count_pos_iff.mpr h.used.2
  by_cases le : 3 ≤ (refs n.G n.o).count p + (refs n.G n.o).count q
  · obtain ⟨lt,m,hr,hx,fee,reads⟩ := h.fixed true false h.varies
    exact ⟨by omega,m,hr,hx,by omega,reads⟩
  have gp : (refs n.G n.o).count p = 1 := by omega
  have gq : (refs n.G n.o).count q = 1 := by omega
  obtain ⟨e,f,pick⟩ := h.choices
  have no : q ≠ n.o := by
    intro eq
    obtain ⟨w,hw,he⟩ := reaches h.varies true
    obtain ⟨x,hx,_,xq,_,xa⟩ := pick true false w hw
    obtain ⟨y,hy,_,yq,_,ya⟩ := pick false false w hw
    have hm := xa.trans ((h.run.result.agree hx hy (by rw [Net.port,wire,wire,← eq,xq,yq])).trans ya.symm)
    simp [response,he,h.mixed_zero he] at hm
  obtain ⟨g,hg,hr⟩ := (of_ref h.used.2).resolve_left no
  obtain ⟨t,ht,ne⟩ := Box.reads.other hr (h.different g hg)
  have dq : n.d q = 1 := by
    rw [n.degree (List.mem_append_left _ h.inX.2),List.count_eq_zero.mpr h.external.2,gq]
  obtain ⟨b,block⟩ := h.run.select_gate h.inX.2 dq hg hr ht ne
  have sole := sole_of_count hg hr gq
  have dp : g.dst ≠ p := fun e => h.run.chain.sep (List.mem_append_left _ h.inX.1)
    (mem_ids.mpr ⟨_,hg,e⟩)
  apply h.remove (L := [q]) h.varies (by simp) (by simp [no.symm])
    (.inr ⟨Nat.le_refl _,h.apart gp gq,by simp⟩) (fun t => if t = p then xor e true else b)
  intro w hw
  have take (u) (up : n.v u p = xor e true) (fix : n.v u g.dst = b) :
      (∀ i ∈ [p,q], i ∉ [q] → n.v u i = if i = p then xor e true else b) ∧
      ∀ r ∈ n.G, r.a ∈ [q] ∨ r.b ∈ [q] → n.v u r.dst = if r.dst = p then xor e true else b := by
    constructor
    · intro i hi hn
      have ex : i = p := by simp at hi hn;exact hi.resolve_right hn
      simp [ex,up]
    intro r hr he
    have eg := sole.only _ hr (by simpa [Box.reads,eq_comm] using he)
    simp [eg,dp,fix]
  obtain ⟨x,hx,xp,xq,xu,xa⟩ := pick true false w hw
  obtain ⟨y,hy,yp,yq,yu,ya⟩ := pick true true w hw
  have bp := block x y hx hy (by simp [xq,yq]) (by
    intro t ht ne
    rcases List.mem_cons.mp (h.inputs.mem_iff.mp ht) with rfl | ht
    · exact xp.trans yp.symm
    have hm := (List.mem_cons.mp ht).resolve_left ne
    exact (xu _ hm).trans (yu _ hm).symm)
  rcases bp with bx | by'
  · exact ⟨_,hx,xa,xu,take x xp bx⟩
  exact ⟨_,hy,ya,yu,take y yp by'⟩

#print axioms remove_three
theorem exception : Exceptional τ ∧ U.length = 4 ∧ n.gates = 6 := by
  obtain ⟨le,m,run,hx,fee,reads⟩ := h.remove_three
  have fit : Fit τ m := by
    refine ⟨inst11_of_inst37 h.clean,run,?_⟩
    intro w hw
    rw [hx] at hw
    have mem : a w ∈ τ.Re := h.terms.symm ▸ (h.read w hw).1
    exact atom_iff.mpr (.inr ⟨_,h.clean.normal.realSub _ mem,reads w hw⟩)
  have := h.rank
  have := h.price
  have budget := h.saving
  have count := h.inputs.length_eq
  simp only [List.length_cons] at count
  have le' := h.length
  have out := h.below τ h.clean (by omega) m fit
  unfold Net.price at out budget
  rw [hx] at out
  obtain ⟨he,hp⟩ := out.resolve_left (by omega)
  have := he.rank
  have eq : phi11 τ = 14 := by rw [phi11,h.clean.noAux,he.rank,he.length];rfl
  have := h.budget
  exact ⟨he,by omega,by omega⟩

#print axioms exception

end ReducedThree
end KnuthNet
