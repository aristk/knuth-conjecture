import KnuthConjecture.Network.Protected

set_option autoImplicit false

/-! # At most one sign can disappear in a short exact step -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e l u : Nat} {s : Row}

theorem Toll.one_lost (ht : Toll σ τ α) (hi : Inst11 σ) (he : bill σ τ = α)
    (hp : α < 8) (hc : aux145 τ = 0) (hu : u ∈ σ.S) (nu : u ∉ τ.S)
    (hx : i ∈ σ.S) (ne : i ≠ u) : i ∈ τ.S := by
  have hh := ((ht.trail.weaken (fun _ : True => he)).clean hi hc).2
  have := ht.rank
  obtain ⟨L,hl⟩ := split_subset hi.pre.Snodup ht.sub.inst.pre.Snodup ht.trail.subset
  have hm := (List.mem_append.mp (hl.mem_iff.mp hu)).resolve_left nu
  have := List.length_pos_of_mem hm
  have hd := hl.length_eq
  rw [List.length_append] at hd
  unfold drop at *
  obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
  exact (List.mem_append.mp (hl.mem_iff.mp hx)).resolve_right
    (fun hv => ne ((List.mem_singleton.mp hv).trans (List.mem_singleton.mp hm).symm))

theorem Toll.no_merge (ht : Toll σ τ α) (hi : Inst11 σ) (he : bill σ τ = α)
    (hp : α < 8) (hc : aux145 τ = 0) (ha : Atom σ t)
    (hv : Fixed σ.Dom t → σ = τ) (hf : Fixed τ.Dom t)
    (hj : j ∈ τ.S) (hx : i ∈ σ.S) (eq : Same τ.Dom (coord i) (coord j)) : i = j := by
  rcases atom_iff.mp ha with h | ⟨u,hu,hs⟩
  · have := hv h
    subst τ
    exact eq.name hi hx hj
  have fix := (hs.symm.restrict ht.sub.dom).fixed hf
  have ne : i ≠ u := fun e => varying_coord ht.sub.inst hj (eq.symm.fixed (e.symm ▸ fix))
  exact eq.name ht.sub.inst (ht.one_lost hi he hp hc hu
    (fun h => varying_coord ht.sub.inst h fix) hx ne) hj

theorem Limited.fixed (ht : Toll σ τ α) (hi : Inst11 σ) (he : bill σ τ = α)
    (hp : α < 8) (hc : aux145 τ = 0) (ha : Atom σ (wire v i))
    (hv : Fixed σ.Dom (wire v i) → σ = τ) (hf : Fixed τ.Dom (wire v i)) :
    Limited σ τ v X (X.erase i) 0 := by
  refine ⟨[],by simp,fun _ hj _ => ⟨fun _ hl eq =>
    ht.no_merge hi he hp hc ha hv hf hj hl eq,?_⟩⟩
  intro l hl eq
  apply (List.mem_erase_of_ne _).mpr hl
  rintro rfl
  exact varying_coord ht.sub.inst hj ((eq.symm.restrict ht.sub.dom).fixed hf)

theorem Limited.pair (ht : Toll σ τ α) (hi : Inst11 σ) (he : bill σ τ = α)
    (hp : α < 8) (hc : aux145 τ = 0) (ha : Atoms σ v X)
    (hi' : i ∈ X) (hj : j ∈ X)
    (h0 : Same σ.Dom (wire v i) (wire v j) → σ = τ)
    (hs : Same τ.Dom (wire v i) (wire v j))
    (keep : ∀ l ∈ X, l ≠ i → l ≠ j → l ∈ T) : Limited σ τ v X T 1 := by
  by_cases eh : Fixed τ.Dom (wire v i)
  · have eq (p) (hp' : p ∈ τ.S) (q) (hq : q ∈ σ.S)
        (e : Same τ.Dom (coord q) (coord p)) : q = p := by
      by_cases hf : Fixed σ.Dom (wire v i)
      · exact ht.no_merge hi he hp hc (ha j hj) (fun h => h0 (hf.same h))
          (hs.symm.fixed eh) hp' hq e
      exact ht.no_merge hi he hp hc (ha i hi') (fun h => (hf h).elim) eh hp' hq e
    refine ⟨[],by simp,fun p hp _ => ⟨eq p hp,?_⟩⟩
    intro l hl e
    apply keep _ hl
    · rintro rfl
      exact varying_coord ht.sub.inst hp ((e.symm.restrict ht.sub.dom).fixed eh)
    rintro rfl
    exact varying_coord ht.sub.inst hp ((e.symm.restrict ht.sub.dom).fixed (hs.symm.fixed eh))
  obtain ⟨p,hp',ep⟩ := (atom_iff.mp (ht.sub.atoms _ (ha _ hi'))).resolve_left eh
  have ej := hs.symm.trans ep
  have keep' (l) (hl : l ∈ τ.S) (ne : l ≠ p) (x) (hx : x ∈ X)
      (ex : Same σ.Dom (wire v x) (coord l)) : x ∈ T := by
    have ee := ex.restrict ht.sub.dom
    apply keep _ hx
    · rintro rfl
      exact ne ((ee.symm.trans ep).name ht.sub.inst hl hp')
    rintro rfl
    exact ne ((ee.symm.trans ej).name ht.sub.inst hl hp')
  refine ⟨[p],by simp,fun l hl ne => ⟨?_,keep' l hl (by simpa using ne)⟩⟩
  intro x hx ex
  by_cases hm : x ∈ τ.S
  · exact ex.name ht.sub.inst hm hl
  have outside {s : Sig} (ha : Atom σ s) (es : Same τ.Dom s (coord p)) :
      Same σ.Dom s (coord p) := by
    rcases atom_iff.mp ha with hf | ⟨u,hu,eu⟩
    · exact (varying_coord ht.sub.inst hp' (es.symm.fixed (hf.restrict ht.sub.dom))).elim
    have ht' := (eu.symm.restrict ht.sub.dom).trans es
    have nx : u ≠ x := by
      rintro rfl
      exact ne (List.mem_singleton.mpr ((ex.symm.trans ht').name ht.sub.inst hl hp'))
    rw [← ht'.name ht.sub.inst (ht.one_lost hi he hp hc hx hm hu nx) hp']
    exact eu
  have eq := h0 ((outside (ha _ hi') ep).trans (outside (ha _ hj) ej).symm)
  exact (hm (eq ▸ hx)).elim

end KnuthNet
