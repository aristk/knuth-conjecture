import KnuthConjecture.Network.NoSums

set_option autoImplicit false

/-! # Full rank at the outgoing ports of the linear system -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

def Separating (σ : State145) (v : Values) (P : List Nat) : Prop :=
  ∀ x, σ.Dom x → ∀ y, σ.Dom y → (∀ i ∈ P, v x i = v y i) → x = y

theorem MainCase.port_span (h : MainCase σ n a) : Separating σ n.v n.P := by
  intro x hx y hy he
  have hc : Chain n.P n.G n.o := h.fit.run.chain.change
    (fun _ hm hmem => mem_ports.mpr ⟨hm,hmem⟩)
    (fun _ e => h.fit.run.chain.sep (mem_ports.mp e).2)
  have hz : xorDir x y = fun _ => false := by
    apply Classical.byContradiction
    intro ne
    exact h.asymmetric ⟨_,difference_direction hx hy,ne,_,h.fit.run.labels hx hy
      (fun _ hg _ => hc.same_operands h.fit.run.sound hx hy he _ hg),
      fun i hi => (h.reads _ hi).2.diff hx hy⟩
  funext i
  have := congrFun hz i
  simpa [xorDir] using this

theorem Separating.sub (h : Separating σ v P) (hs : ∀ x, τ.Dom x → σ.Dom x) :
    Separating τ v P :=
  fun _ hx _ hy => h _ (hs _ hx) _ (hs _ hy)

theorem Move.determines (h : Move τ.Dom v X Y R P T Z S Q) (hp : Separating τ v P) :
    Separating τ v T := by
  intro x hx y hy he
  apply hp _ hx _ hy
  exact h.route.agree hx hy fun i hi => h.lin.agree h.holds hx hy he i (h.lin.ports _ hi)

theorem Separating.length (h : Separating τ v P) (hi : Inst11 τ)
    (ha : ∀ i ∈ P, Affine τ.Dom (wire v i)) : τ.Fp.length ≤ P.length := by
  classical
  let f (i) := if hi : i ∈ P then Classical.choose (ha i hi) else coord i
  have spec (i) (e : i ∈ P) : BoolLinearForm (f i) ∧ Same τ.Dom (wire v i) (f i) := by
    simp only [f,dite_eq_left e]
    exact Classical.choose_spec (ha _ e)
  rw [← List.length_map (f := f) (as := P)]
  apply length_of_forms hi
  · intro l hl
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp hl
    exact (spec i e).1
  intro z hz he
  have hx := base τ
  have hy := dom_translate hx hz
  have eq := h _ hx _ hy (by
    intro i e
    obtain ⟨hl,hs⟩ := spec i e
    exact hs.agree hx hy (by rw [hl.map_xor,he _ (List.mem_map_of_mem e),Bool.xor_false]))
  funext i
  have := congrFun eq i
  cases h0 : τ.x0 i <;> simpa [xorDir,h0] using this

theorem Move.full_rank_price (h : Move τ.Dom v X Y R P T Z S Q)
    (hi : Inst11 τ) (ha : ∀ i ∈ X, Affine τ.Dom (wire v i)) (hp : Separating τ v P) :
    2 * τ.Fp.length ≤ cost T Z S Q := by
  obtain ⟨U,sub,lin,hu,fee⟩ := h.lin.just_used
  have hm : Move τ.Dom v X Y R P U Z S Q :=
    ⟨lin,h.holds,fun _ e => h.inputs _ (sub.subset e),h.names,h.route⟩
  have hlen := sub.length_le
  have dim := (hm.determines hp).length hi (fun _ e => ha _ (hm.inputs _ e))
  have le : U.length ≤ excess (S.flatten ++ Q) U 0 := by
    have hc := excess_count (S.flatten ++ Q) U 1
      (fun i e => List.count_pos_iff.mpr (hu i e))
    simp only [excess,Nat.sub_zero]
    omega
  unfold cost charge at fee ⊢
  omega

#print axioms MainCase.port_span
#print axioms Move.full_rank_price
end KnuthNet
