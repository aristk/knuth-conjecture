import KnuthConjecture.Network.SwitchLines

set_option autoImplicit false

/-! # Separating the quartet from the rest of the circuit -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {x y : Bits} {Y P : List Nat}
    {q i j p : Nat} {t : Sig} {b : Bool} {f : Wiring} {g A B : Box} {u w c e l₁ l₂ : Nat}
    {H : Program} {D : Domain} {s : Sig} {e₁ e₂ : Nat}

/-- Only the listed outputs lead from excluded wires to retained wires. -/
structure Boundary (n : Net) (P : Nat → Prop) (Y : List Nat) : Prop where
  out : P n.o
  next : ∀ C ∈ n.G, P C.dst → C.dst ∉ Y → ∀ e, C.reads e → P e

theorem Boundary.observe {P : Nat → Prop} (h : Boundary n P Y)
    (run : Runs D s n) (hx : D x) (hy : D y) (hu : ∀ i ∈ n.U, P i → n.v x i = n.v y i)
    (ports : ∀ i ∈ Y, n.v x i = n.v y i) : s x = s y := by
  apply run.result.agree hx hy
  refine run.chain.observe (fun i => ¬P i)
    (fun _ hi he => hu _ hi (Classical.byContradiction he)) ?_ (fun he => he h.out)
  intro C hc hh ih
  by_cases hit : C.dst ∈ Y
  · exact ports _ hit
  have eq (i) (ci : C.reads i) := ih _ ci (fun he =>
    he (h.next _ hc (Classical.byContradiction hh) hit i ci))
  obtain ⟨_,tab⟩ := Box.table (run.sound _ hc)
  exact tab.agree hx hy (by rw [eq _ (.inl rfl),eq _ (.inr rfl)])

def beyond (H : Program) (o q : Nat) (f : Wiring) (P : Nat → Prop) (e : Nat) : Prop :=
  e = q ∨ ∃ i, e ∈ refs H o ∧ f e = some i ∧ ¬P i

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

variable {P : Nat → Prop}

theorem equal_at (rows : ∀ L ∈ k.R, ∀ i ∈ L, P i → ∀ j ∈ L, P j)
    (hx : σ.Dom x) (hy : σ.Dom y) (hd : t x = t y)
    (same : ∀ l ∈ k.X, ¬P l → x (a l) = y (a l))
    (he : e ∈ n.U) (out : beyond H n.o q f P e) : n.v x e = n.v y e := by
  rcases out with rfl | ⟨i,hr,ei,np⟩
  · exact h.value.agree hx hy hd
  have hz := h.face.on_plane (difference_direction hx hy) (by rw [h.linear.map_xor,hd,Bool.xor_self])
  have hu := base τ
  have hv := dom_translate hu hz
  have eq := h.eq.fit.run.enclosed P rows hu hv (by
    intro l hl pl
    exact bxor_false145 ((h.eq.reads.delta hz hu _ hl).trans (by simp [xorDir,same _ hl pl])))
    i (h.affine_dest he hr ei) np
  rw [h.val] at eq
  have hf := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ he
  have same := hf.steady (difference_direction hx hy) (h.face.sub.dom _ hu)
    ((h.routed e hr i ei).agree hu hv eq) x hx
  have eq : xorDir x (xorDir x y) = y := by funext l; simp [xorDir]
  rw [eq] at same
  exact same

end StopView

namespace FrontStop
variable (h : FrontStop σ τ n a q t p b g H m f k)
include h

theorem boundary {P : Nat → Prop} (out : ¬P k.o)
    (step : ∀ A ∈ k.G, ¬P A.dst → A.dst ∉ Y → ∀ i, A.reads i → ¬P i)
    (inner : ∀ i, Continuation g H f i → P i) : Boundary n (beyond H n.o q f P) Y := by
  refine ⟨.inr ⟨_,answer_ref _ _,h.out',out⟩,?_⟩
  intro C hc he off
  have ne : C.dst ≠ q := fun eq => h.fit.run.chain.sep (List.mem_append_right _ h.aux)
    (mem_ids.mpr ⟨_,hc,eq⟩)
  obtain ⟨i,_,ci,np⟩ := he.resolve_left ne
  have ch := h.first h.front hc (by rintro rfl;rw [h.marked] at ci;contradiction)
  by_cases marked : ∃ w, C.reads w ∧ f w = none
  · obtain ⟨w,cw,ew⟩ := marked
    obtain ⟨l,hl⟩ := h.relay ch cw ew ci
    have eq := (h.marks _ (cw.refs ch _) ew).resolve_right (fun eg =>
      np (inner _ ⟨_,ch,eg ▸ cw,ci⟩))
    intro e ce
    rcases cw.pair hl.arg hl.ne ce with rfl | rfl
    · exact .inl eq
    exact .inr ⟨_,ce.refs ch _,hl.send,np⟩
  have ex (e) (ce : C.reads e) := Option.ne_none_iff_exists'.mp
    (show f e ≠ none from fun eq => marked ⟨_,ce,eq⟩)
  obtain ⟨l,ea⟩ := ex _ (.inl rfl)
  obtain ⟨d,eb⟩ := ex _ (.inr rfl)
  have im : C.image f = some {C with a := l,b := d} := by simp [Box.image,ea,eb]
  have mem : {C with a := l,b := d} ∈ k.G := by
    rw [h.gates];exact List.mem_filterMap.mpr ⟨_,ch,im⟩
  have eq : C.dst = i := Option.some.inj ((h.retained ch im).symm.trans ci)
  have next := step _ mem (eq.symm ▸ np) off
  intro e ce
  obtain ⟨v,ev⟩ := ex e ce
  exact .inr ⟨_,ce.refs ch _,ev,next v (Box.reads.push im ce ev)⟩

end FrontStop

/-! ## The two outputs separate the quartet from the rest on both faces -/

structure SwitchBoundary (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (g : Box) (H : Program) (f : Wiring) (u i j w c : Nat) (A B : Box) (P : Nat → Prop) : Prop
    extends Boundary n P [A.dst,B.dst] where
  wire : ∀ x y, σ.Dom x → σ.Dom y → t x = t y →
    (∀ l ∈ σ.Re, l ∉ [u,a j,a w,a i] → x l = y l) → ∀ e ∈ n.U, P e → n.v x e = n.v y e
  blocked : ¬P g.dst
  next_gate : ∀ C ∈ H, C.reads g.dst → ¬P C.dst
  mixer : ∀ C ∈ H, f C.dst = some c → ¬P C.dst
  last : ∀ e, f e = some w → e ≠ q → ¬P e

namespace SwitchLines
variable (h : SwitchLines σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂)
include h

theorem projection : ∃ P, SwitchBoundary σ n a q t g H f u i j w c A B P := by
  obtain ⟨P,rows,out,mem,step⟩ := h.sel.outputs
  have pi := mem _ h.sel.input (by simp)
  have pj := mem _ h.sel.left (by simp)
  have pw := mem _ h.sel.right (by simp)
  have pc : P c := by
    rcases h.sel.mixer with ⟨C,hc,rfl,ci,cj⟩|⟨r,hr,pe⟩
    · apply Classical.byContradiction
      intro no
      have ac := Bool.eq_false_iff.mpr (fun e => h.sel.qi
        (h.sel.separate _ hc e _ h.sel.input ci _ h.sel.left cj))
      rcases step _ hc no _ ci pi with rfl|rfl
      · exact Bool.false_ne_true (ac.symm.trans h.sel.first)
      exact Bool.false_ne_true (ac.symm.trans h.sel.second)
    exact rows _ hr _ (pe.mem_iff.mpr (by simp : i ∈ [i,c,j])) pi _ (pe.mem_iff.mpr (by simp))
  have next (C) (hc : C ∈ k.G) (np : ¬P C.dst) (off : C.dst ∉ [A.dst,B.dst])
      (e) (ce : C.reads e) (pe : P e) : False := by
    rcases step C hc np e ce pe with rfl|rfl <;> exact off (by simp)
  have inner (d) (hd : Continuation g H f d) : P d := by
    rcases h.inside with he|he|he
    · exact h.one_reader he hd ▸ pi
    · exact h.one_reader he hd ▸ pj
    exact h.one_reader he hd ▸ pc
  let R := beyond H n.o q f P
  have old {e l} (eq : f e = some l) (pl : P l) : ¬R e := by
    rintro (rfl|⟨w,_,ew,nw⟩)
    · rw [h.marked_q] at eq;contradiction
    exact nw (Option.some.inj (eq.symm.trans ew) ▸ pl)
  refine ⟨R,h.boundary out next inner,?_,?_,?_,fun C _ eq => old eq pc,fun _ eq _ => old eq pw⟩
  · intro x y hx hy hd same e he pe
    exact h.equal_at rows hx hy hd (fun l hl np => same _ (h.read_real (List.mem_map_of_mem (h.old hl)))
      (fun he => np (mem _ hl he))) he pe
  · rintro (eq | ⟨_,_,eq,_⟩)
    · exact h.fit.run.chain.sep (List.mem_append_right _ h.aux) (mem_ids.mpr ⟨_,h.gate,eq⟩)
    rw [h.marked] at eq;contradiction
  intro C hc cg
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (h.kept _ hc)
  exact old hd (inner d ⟨_,hc,cg,hd⟩)

theorem enough (hx : σ.Dom x) (hy : σ.Dom y) (hd : t x = t y)
    (same : ∀ l ∈ σ.Re, l ∉ [u,a j,a w,a i] → x l = y l)
    (ha : n.v x A.dst = n.v y A.dst) (hb : n.v x B.dst = n.v y B.dst) :
    target σ x = target σ y := by
  obtain ⟨_,cut⟩ := h.projection
  exact cut.observe h.fit.run hx hy (cut.wire _ _ hx hy hd same) (by simp [ha,hb])

end SwitchLines

end KnuthNet
