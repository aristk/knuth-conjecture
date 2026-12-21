import KnuthConjecture.Network.CollisionSides

set_option autoImplicit false

/-! # Two opposite pairs with one reading in each -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

structure Crossed (σ : State145) (n : Net) (a : Nat → Nat) (i j u c : Nat) (W : List Nat) : Prop
    extends MainCase σ n a where
  left : i ∈ n.X
  right : j ∈ n.X
  unread : u ∉ n.X.map a
  other : c ∉ n.X.map a
  perm : σ.Re.Perm (a j::u::c::a i::W)
  free₂ : FlipPair σ (a j) c
  opposite : ∀ x, σ.Dom x → signBit σ x (a i) = signBit σ x (a j) →
    signBit σ x u ≠ signBit σ x c

namespace AuxFace
variable (h : AuxFace σ n a q t p)
include h

theorem crossed (hs : SupportRows n q I J) (hr : r ∈ I)
    (high : 4 ≤ saving n q r ∨ (3 ≤ saving n q r ∧ q ∉ r))
    (hp : q ∈ n.P) (pair : PairAt σ t i j) (both : ∀ b, cost11 σ t p b = 6) :
    ∃ x y u c W, Crossed σ n a x y u c W := by
  obtain ⟨x,hx,u,hu,_,off,eu⟩ := h.on_side hs hr high hp (both false) pair
  obtain ⟨y,hy,c,hc,move,out,ec⟩ := h.on_side hs hr high hp (both true) pair
  have opp (w) (hw : σ.Dom w) (e : signBit σ w (a x) = signBit σ w (a y)) :
      signBit σ w u ≠ signBit σ w c := by
    intro eq
    have := eu _ hw
    rw [e,eq,ec _ hw] at this
    cases e : t w <;> simp [e] at this
  have ne : a x ≠ a y := by
    intro e
    have := hu.unique h.inst (e.symm ▸ hc)
    exact opp _ (base σ) (by rw [e]) (by rw [this])
  have uc : u ≠ c := fun e => ne (hu.swap.unique h.inst (e.symm ▸ hc.swap))
  have xu := hu.ne h.pivot h.odd
  have yc := hc.ne h.pivot h.odd
  have yu : a y ≠ u := fun e => off (List.mem_map.mpr ⟨_,hy,e⟩)
  have xc : a x ≠ c := fun e => out (List.mem_map.mpr ⟨_,hx,e⟩)
  have nd : [a y,u,c,a x].Nodup := by simp [yu,yc,ne.symm,uc,xu.symm,xc.symm]
  obtain ⟨W,perm⟩ := split_subset h.inst.normal.Renodup nd
    (by simp [hc.left,hc.right,hu.left,hu.right])
  exact ⟨_,_,_,_,_,h.toMainCase,hx,hy,off,out,perm,move,opp⟩

end AuxFace

namespace Crossed
variable {c : Nat} {W : List Nat} (h : Crossed σ n a i j u c W)
include h

theorem nd : ([a j,u,c] ++ (a i::W)).Nodup := h.perm.nodup_iff.mp h.inst.normal.Renodup

theorem sub : (a i::W) ⊆ σ.Re :=
  fun _ e => h.perm.mem_iff.mpr (List.mem_append_right [a j,u,c] e)

theorem disjoint (he : p ∈ a i::W) : p ≠ a j ∧ p ≠ u ∧ p ≠ c := by
  have d := (List.nodup_append.mp h.nd).2.2
  exact ⟨Ne.symm (d _ (by simp) _ he),Ne.symm (d _ (by simp) _ he),Ne.symm (d _ (by simp) _ he)⟩

theorem original (hp : p ∈ n.X.erase j) : a p ∈ a i::W := by
  have ⟨ne,hp'⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hp
  have mem := List.mem_map_of_mem (f := a) hp'
  have eq : a p ≠ a j := fun e => ne
    (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hp' h.right e)
  have hh := h.perm.mem_iff.mp (h.read_real mem)
  exact (List.mem_cons.mp ((List.mem_cons.mp ((List.mem_cons.mp hh).resolve_left eq)).resolve_left
    (fun e => h.unread (e ▸ mem)))).resolve_left (fun e => h.other (e ▸ mem))

theorem plane :
    ∃ τ, Inst11 τ ∧ τ.Fp.length + 1 = σ.Fp.length ∧ Coordinates τ (a i::W) ∧
      ∀ x, τ.Dom x → σ.Dom x ∧ signBit σ x (a i) = signBit σ x (a j) := by
  obtain ⟨z,hz,hj,_,rest⟩ := h.free₂
  obtain ⟨ne,_,nc⟩ := h.disjoint List.mem_cons_self
  have old := h.sub List.mem_cons_self
  obtain ⟨τ,ht,dim,dom,sh⟩ := impose h.fit.inst hz (boolLinear_pair114 (a i) (a j))
    (by simp [hj,rest _ old ne nc]) (xor (σ.sign (a i)) (σ.sign (a j)))
  refine ⟨_,ht,dim,Coordinates.of_extension h.inst (List.nodup_append.mp h.nd).2.1
    h.sub ?_ ?_,?_⟩
  · intro w hw he
    obtain ⟨hs,eq⟩ := (sh _).mp hw
    have hh : σ.x0 = xorDir σ.x0 w := by
      apply h.separates _ (base σ) _ (dom_translate (base σ) hs)
      intro t hx
      apply bxor_false145
      rw [h.reads.delta hs (base σ) t hx]
      by_cases e : t = j
      · rw [e,← bxor_false145 eq];exact he _ List.mem_cons_self
      exact he _ (h.original ((List.mem_erase_of_ne e).mpr hx))
    funext l
    have := congrFun hh l
    cases e : σ.x0 l <;> cases f : w l <;> simp [xorDir,e,f] at this ⊢
  · intro w hw
    obtain ⟨v,hv,eq,_,off⟩ := h.free₂.select (xor (w (a i)) (w (a j)))
    refine ⟨_,(sh _).mpr ⟨hw.add hv,?_⟩,?_⟩
    · simp [xorDir,eq,off _ old ne nc,Bool.xor_comm,Bool.xor_left_comm]
    intro t he
    obtain ⟨nt,_,nc⟩ := h.disjoint he
    simp [xorDir,off _ (h.sub he) nt nc]
  intro x hx
  obtain ⟨hx',eq⟩ := (dom _).mp hx
  have lift (s t a b : Bool) : xor a b = xor s t → xor s a = xor t b := by decide +revert
  exact ⟨hx',lift _ _ _ _ eq⟩

end Crossed
end KnuthNet
