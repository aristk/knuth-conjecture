import KnuthConjecture.Network.FreeReach

set_option autoImplicit false

/-! # Selecting the value of the first XOR and identifying its inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


def SavesThree (D : Domain) (v : Values) (V : List Nat) (G : Program) (o : Nat) : Prop :=
  ∃ E H r w, (∀ x, E x → D x) ∧ Represents D E (wire v o) v V ∧
    (∀ i ∈ V, wire w i = wire v i) ∧ Chain V H r ∧ Sound E w H ∧
    Same E (wire v o) (wire w r) ∧ H.length + 3 ≤ G.length

theorem Chain.redirect_input (h : Chain U G o) (hs : Sound D v G) (hq : q ∈ U)
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ≠ q) (hi : i ∈ V) (he : Same D (wire v q) (wire v i)) :
    ∃ H r, Chain V H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length ≤ G.length := by
  let f (u) := some (replaceName i q u)
  have ok (u) : Same D (wire v u) (wire v (replaceName i q u)) := by
    unfold replaceName
    split
    · subst u;exact he
    exact Same.refl _ _
  have act : Action f G := by
    intro g hg
    have nd : g.dst ≠ q := fun e => h.sep hq (mem_ids.mpr ⟨_,hg,e⟩)
    simp [Box.step,f,replaceName,nd]
  have arr : Arrives f U V := by
    intro t ht r hr
    rw [← Option.some.inj hr]
    unfold replaceName
    split
    · exact hi
    exact (hv _).mpr ⟨ht,by assumption⟩
  exact ⟨_,_,h.rewrite_ok act arr (fun _ hm => h.sep ((hv _).mp hm).1) rfl,
    h.rewrite_sound hs (fun t _ => ok t),ok _,List.length_filterMap_le _ _⟩

theorem FreeAt.first_xor (hf : FreeAt D (wire v o) v V q)
    (hs : Sound D v (g::G)) (hg : g.conj = false) (hq : g.reads q) (hi : g.reads i)
    (ne : q ≠ i) (iv : i ∈ V) :
    FreeAt D (wire v o) v V g.dst := by
  intro x hx
  obtain ⟨y,hy,eq,hh,diff⟩ := hf x hx
  refine ⟨y,hy,eq,hh,fun he => ?_⟩
  have he' := (Box.xor_same hs.head hg hq hi ne).symm.agree hx hy he
  rw [hh _ iv] at he'
  exact diff (Bool.xor_left_inj.mp he')

theorem Chain.first_value (h : Chain U (g::G) o) (hs : Sound D v (g::G))
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ≠ q)
    (hg : g.conj = false) (hq : g.reads q) (hi : g.reads i) (ne : q ≠ i)
    (rep : Represents D E (wire v o) v V) (sub : ∀ x, E x → D x)
    (fix : Fixed E (wire v g.dst)) (hc : Chain U H u) (ss : Sound E v H)
    (he : Same E (wire v o) (wire v u)) (hl : H.length + 2 ≤ G.length) :
    SavesThree D v V (g::G) o := by
  have iv := (hv i).mpr ⟨hi.mem h.1 h.2.1,ne.symm⟩
  have alias : Same E (wire v q) (wire v i) :=
    ((Box.xor_same hs.head hg hq hi ne).symm.restrict sub).fixed fix
  obtain ⟨_,_,hh,ss',eq,len⟩ := hc.redirect_input ss (hq.mem h.1 h.2.1) hv iv alias
  exact ⟨E,_,_,v,sub,rep,fun _ _ => rfl,hh,ss',he.trans eq,by rw [List.length_cons];omega⟩

end KnuthNet
