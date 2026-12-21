import KnuthConjecture.Network.SurvivingTriple

set_option autoImplicit false

/-! # Lifting after at most two exceptional sign classes -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : List Nat} {F : Int}

theorem Shadow.single_sign (h : Shadow σ τ n a m d f)
    (hp : Protected σ τ n.v n.X m.X D) (hl : p ∈ τ.Re) (he : p ∉ D) :
    SingleSign σ τ p := fun _ hi => (hp _ (h.clean.normal.realSub _ hl) he).1 _
      (h.inst.normal.realSub _ hi)

theorem Shadow.unread (h : Shadow σ τ n a m d f)
    (hp : Protected σ τ n.v n.X m.X D) (hl : p ∈ τ.Re) (he : p ∉ D)
    (hu : p ∉ m.X.map d) : p ∉ n.X.map a := by
  intro hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have hm := (hp _ (h.clean.normal.realSub _ hl) he).2 i hi (h.reads _ hi).2
  exact hu (List.mem_map.mpr ⟨i,hm,(h.label i hm).symm.name (inst11_of_inst37 h.clean)
    (h.reads' _ hm).1 (h.clean.normal.realSub _ hl)⟩)

theorem Multi.impossible (h : Multi σ τ (fun _ => false) F W) (sh : Shadow σ τ n a m d f)
    (fee : phi11 τ = (m.price : Int) + 6) (pack : Packed n) (zero : bonus f n.G n.o = 0)
    (clear : ∀ z, Shift τ z → ClearAt σ τ n f z)
    (hp : Limited σ τ n.v n.X m.X 2) : False := by
  obtain ⟨D,hd,hp⟩ := hp
  obtain ⟨q,hq,u,i,j,hm,hr,good⟩ := h.avoids sh fee hd
  obtain ⟨p,hl,ne,out⟩ := h.exterior sh fee hd hq hm hr
  have un := sh.unread hp (hr.rel.real _ List.mem_cons_self) (good _ List.mem_cons_self) hm.unread
  have he := sh.outside_sign h.sub h.old clear hm.direct hl (sh.single_sign hp hl out) ne
  exact sh.conflict pack zero h.sub h.old hm un (fun _ hh =>
    sh.single_sign hp (hr.rel.real _ hh) (good _ hh)) (fun _ hz => clear _ hz.1) he
    (.inr ⟨_,h.fixed.sub hq,(h.fixed.real hq).2,hr⟩)

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem family (hs : Step σ τ n.v n.X n.Y n.R n.P T Z S Q 0)
    (hd : τ.Fp.length < σ.Fp.length) :
    Family σ τ (fun _ => false) (margin σ τ n T Z S Q) := by
  have hp := hs.toll.price
  have hr := hs.toll.rank
  refine ⟨h.slides hs.sub hs.move,h.inst,h.below,hs.toll.trail.weaken ?_,hd,
    h.residual hs.sub hs.move ?_,?_,?_⟩
  · unfold margin Net.linearCost
    omega
  · unfold Net.linearCost
    omega
  · unfold margin Net.linearCost
    omega
  exact ⟨rfl,fun _ _ => rfl⟩

theorem primary_fixed (hs : Sub σ τ) (hf : Frozen σ τ W)
    (he : p ∈ n.X) (hp : Fixed τ.Dom (n.port p)) : a p ∈ W :=
  (hf.mem _ (real_of_mem h.inst (h.reads _ he).1)).mpr
    (((h.reads _ he).2.symm.restrict hs.dom).fixed hp)

theorem multi (hs : Step σ τ n.v n.X n.Y n.R n.P T Z S Q 0)
    (hx : X ⊆ n.X) (hn : X.Nodup) (hl : 3 ≤ X.length) (hf : ∀ p ∈ X, Fixed τ.Dom (n.port p)) :
    ∃ W, Multi σ τ (fun _ => false) (margin σ τ n T Z S Q) W := by
  obtain ⟨W,hw⟩ := Frozen.exists_list h.fit.inst τ
  have nd := nodup_map_on_gen145 a X hn (fun _ hi _ hj =>
    h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) (hx hi) (hx hj))
  have sub : X.map a ⊆ W := by
    intro l he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact h.primary_fixed hs.sub hw (hx hi) (hf _ hi)
  have := nodup_length_le145 _ _ nd sub
  rw [List.length_map] at this
  have many : 3 ≤ W.length := by omega
  have hd := hs.toll.trail.order.resolve_left (by
    rintro rfl
    obtain ⟨i,he,_,_⟩ := third_of_large hw.nd many 0 0
    exact hw.absent h.fit.inst he (h.inst.normal.realSub _ (hw.sub he)))
  exact ⟨_,h.family hs hd,hw,many,Guarded.none h.inst hw⟩

theorem no_multi_step (pack : Packed n) (hs : Measured σ τ n.v n.X n.Y n.R n.P T Z S Q 0 2)
    (hx : X ⊆ n.X) (hn : X.Nodup) (hl : 3 ≤ X.length) (hf : ∀ p ∈ X, Fixed τ.Dom (n.port p)) :
    False := by
  obtain ⟨W,hh⟩ := h.multi hs.toStep hx hn hl hf
  have eq := hh.tight
  unfold margin Net.linearCost at eq
  have hp := (hs.bound (by omega) hh.clean.noAux).limited
  obtain ⟨m,d,f,sh,ht,fee,zero,_,clear⟩ := h.shadow hs.sub hh.clean (by have := hh.large;omega)
    hh.rank hh.nonexceptional hs.move (by unfold Net.linearCost;omega)
  exact hh.impossible sh fee pack zero clear (ht ▸ hp)

end MainCase

#print axioms MainCase.no_multi_step
end KnuthNet
