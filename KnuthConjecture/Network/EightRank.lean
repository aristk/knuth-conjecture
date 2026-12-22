import KnuthConjecture.Network.EightPrice
import KnuthConjecture.Network.CubeMasks

set_option autoImplicit false

/-! # Rank forces two cancellations and three AND gates -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

namespace Bad

variable {σ : State145} {n : Net} {a : Nat → Nat} {w : Bits} {L R : List Nat}
  {b : Nat → Sig} {i j : Nat} {g : Box} (h : Bad σ n a w L R)

include h

/-- The mask at the output together with any set of masks
    controlling all AND gates must span the six input directions. -/
theorem rank (m : Masks n a b) (U : List Nat)
    (control : ∀ z, Shift σ z → (∀ i ∈ U, b i z = false) →
      ∀ g ∈ n.G, g.conj = true → b g.a z = false ∧ b g.b z = false) :
    5 ≤ U.length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨z,hz,ne,zero⟩ := short_kernel h.inst (L := (n.o :: U).map b) (by
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact m.linear _) (by simp [h.dim];omega)
  have e : Labels n (fun i => b i z) :=
    ⟨by simp [m.rows],fun g hg => m.gate hg (control z hz
      (fun i hi => zero _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hi))) g hg)⟩
  have v := reverse_output h.toFourth h.fail hz ne e
    (fun i hi => congrFun (m.input i hi) z)
  exact Bool.false_ne_true ((zero _ (List.mem_map_of_mem List.mem_cons_self)).symm.trans v.1)

theorem ands : 3 ≤ (n.G.filter Box.conj).length := by
  obtain ⟨b,m⟩ := h.fit.run.masks h.ordinary a
  let A := n.G.filter Box.conj
  have le := h.rank m (A.map Box.a ++ A.map Box.b) (by
    intro z _ zero g hg hc
    have mem : g ∈ A := List.mem_filter.mpr ⟨hg,hc⟩
    exact ⟨zero _ (List.mem_append_left _ (List.mem_map_of_mem mem)),
      zero _ (List.mem_append_right _ (List.mem_map_of_mem mem))⟩)
  simp only [A,List.length_append,List.length_map] at le
  omega

def meet (w : Bits) (g : Box) : Bool := w g.a && w g.b

omit h in
/-- Up to a first cancellation, a gate with a fixed output has
    fixed inputs. Induction therefore propagates zero masks. -/
private theorem propagate {U : List Nat} {G : Program} {o : Nat} {z : Bits}
    (chain : Chain U G o)
    (src : ∀ i ∈ U, w i = false → b i z = false)
    (flow : ∀ g ∈ G, w g.dst = xor (w g.a) (w g.b))
    (rule : ∀ g ∈ G, b g.dst = if g.conj then fun _ => false else
      fun t => xor (b g.a t) (b g.b t))
    (cancel : ∀ g ∈ G, meet w g = true → b g.dst z = false) :
    ∀ i ∈ U ++ ids G, w i = false → b i z = false := by
  induction G generalizing U with
  | nil => simpa [ids] using src
  | cons g G ih =>
    have new : ∀ i ∈ g.dst :: U, w i = false → b i z = false := by
      intro i hi vi
      rcases List.mem_cons.mp hi with rfl|e
      · rw [flow _ List.mem_cons_self] at vi
        have eq := bxor_false145 vi
        cases e : w g.b
        · rw [rule _ List.mem_cons_self]
          split
          · rfl
          change xor (b g.a z) (b g.b z) = false
          rw [src _ chain.1 (eq.trans e),src _ chain.2.1 e]
          rfl
        exact cancel _ List.mem_cons_self (by simp [meet,eq,e])
      exact src _ e vi
    have step := ih chain.2.2.2 new (fun _ m => flow _ (List.mem_cons_of_mem _ m))
      (fun _ m => rule _ (List.mem_cons_of_mem _ m)) (fun _ m => cancel _ (List.mem_cons_of_mem _ m))
    intro i hi
    apply step
    simp only [List.mem_append,ids,List.map_cons,List.mem_cons] at hi ⊢
    exact hi.elim (fun h => .inl (.inr h)) (fun e => e.elim (fun h => .inl (.inl h)) .inr)

theorem cancellations : 2 ≤ (n.G.filter (meet w)).length := by
  obtain ⟨b,m⟩ := h.fit.run.masks h.ordinary a
  let T := n.G.filter (meet w)
  have bound := h.rank m (n.X.filter (stays w) ++ ids T) (by
    intro z _ zero g hg hc
    have off := propagate h.chain (z := z) (b := b) (w := w)
      (fun i hi vi => zero _ (List.mem_append_left _
        (List.mem_filter.mpr ⟨hi,by simp [stays,vi]⟩))) (fun _ hk => (h.labels.gates _ hk).1)
      m.rule (fun k hk hm => zero _ (List.mem_append_right _
        (mem_ids.mpr ⟨_,List.mem_filter.mpr ⟨hk,hm⟩,rfl⟩)))
    obtain ⟨x,y⟩ := (h.labels.gates _ hg).2 hc
    exact ⟨off _ (h.chain.cover _ (box_refs hg n.o).1) x,
      off _ (h.chain.cover _ (box_refs hg n.o).2) y⟩)
  rw [List.length_append,h.stay.len,ids,List.length_map] at bound
  change 2 ≤ T.length
  omega

end Bad

end KnuthNet.Eight
