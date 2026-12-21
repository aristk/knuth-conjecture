import KnuthConjecture.Network.BlockParity

set_option autoImplicit false

/-! # Variation on the other side of a blocking gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Opt.variable_gate {A : Sig → Prop} (h : Opt D s A n) (ho : ¬Fixed D s)
    (hg : g ∈ n.G) : ¬Fixed D (n.port g.dst) := by
  intro fixed
  obtain ⟨H,r,ch,hs,eq,fee,_⟩ := h.run.chain.drop_lone h.run.sound h.live
    (fun e => ho (h.run.result.fixed e)) hg fixed
  apply h.no_drop
  refine ⟨{n with G := H,o := r},⟨h.run.lin.program_ports _ _,h.run.holds,h.run.wide,
    ch,hs,h.run.result.trans eq⟩,rfl,rfl,?_⟩
  simp only [Net.gates];omega

structure FullStop (n : Net) (g : Box) (H : Program) : Prop where
  live : Live H n.o
  rest : ∀ C ∈ n.G, C ≠ g → C ∈ H

namespace Stop
variable (h : Stop σ τ n a q t p b g H m f)
include h

theorem full (first : FirstAnd n g) : FullStop n g H := by
  refine ⟨?_,fun _ => h.first first⟩
  intro C hc
  rcases of_ref (h.basic.live _ (h.subG hc)) with eq | ⟨T,ht,tc⟩
  · rw [eq];exact answer_ref _ _
  have ne : T ≠ g := by
    rintro rfl
    exact h.fit.run.chain.sep (first.mem tc) (mem_ids.mpr ⟨_,h.subG hc,rfl⟩)
  exact (show T.reads C.dst from tc).refs (h.first first ht ne) _

theorem variation :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧ t x = !b ∧ t y = !b ∧ n.v x g.dst ≠ n.v y g.dst := by
  apply Classical.byContradiction
  intro no
  have nc := nonconstant h.inst (by have := h.big;omega)
  apply h.opt.no_copy nc h.gate (List.mem_append_right _ h.aux)
  apply unary_same (h.opt.variable_gate nc h.gate)
  intro x hx y hy eq
  have tt := h.value.symm.agree hx hy eq
  by_cases ex : t x = b
  · exact h.fixedG.eq ((h.face.dom _).mpr ⟨hx,ex⟩) ((h.face.dom _).mpr ⟨hy,tt.symm.trans ex⟩)
  have ex' := Bool.eq_not_of_ne ex
  exact Classical.byContradiction (fun e => no ⟨_,_,hx,hy,ex',tt.symm.trans ex',e⟩)

theorem varies_partner (gw : g.reads w) (ne : w ≠ q) :
    ∃ x y, σ.Dom x ∧ σ.Dom y ∧ t x = !b ∧ t y = !b ∧ n.v x w ≠ n.v y w := by
  obtain ⟨x,y,hx,hy,tx,ty,diff⟩ := h.variation
  have eq : n.v x q = n.v y q := h.value.agree hx hy (tx.trans ty.symm)
  obtain ⟨_,tab⟩ := Box.table (h.fit.run.sound _ h.gate)
  refine ⟨_,_,hx,hy,tx,ty,fun hw => diff (tab.agree hx hy ?_)⟩
  rcases Box.inputs gw h.arg ne with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b,eq,hw]

end Stop

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

theorem not_partner (full : FullStop n g H) (hc : C ∈ H) (ci : f C.dst = some i) :
    ¬g.reads C.dst := by
  intro gc
  have ag := h.subG hc
  have no : f C.dst ≠ some C.dst := by
    intro eq
    exact h.fit.run.chain.sep (List.mem_append_left _ h.left)
      (mem_ids.mpr ⟨_,ag,Option.some.inj (eq.symm.trans ci)⟩)
  obtain ⟨cq,w,cw,eq⟩ := h.step hc no
  have cq := cq.resolve_right (fun cg => h.fit.run.chain.no_cycle h.gate ag cg gc)
  have hw : w ∈ n.U := by
    rcases h.path h.mounted.left (cw.refs hc _) (eq.trans ci) with hw | ⟨T,ht,rfl,tq | tg⟩
    · exact hw
    · exact (h.chain.no_loop hc (((h.second hc cq).2 _ ht tq) ▸ cw)).elim
    exact (h.fit.run.chain.no_three_cycle h.gate (h.subG ht) ag tg cw gc).elim
  have wn : w ≠ q := by
    intro e
    subst w
    have same := h.routed _ (cw.refs hc _) _ (eq.trans ci)
    exact varying_coord h.face.sub.inst (h.face.clean.normal.realSub _ (h.face.perm.mem_iff.mp
      (h.read_real (List.mem_map_of_mem h.left)))) (((h.reads _ h.left).2.symm.restrict
        h.face.sub.dom).fixed (same.symm.fixed (h.cut ▸ h.fixed b)))
  have hq : q ∈ n.U := List.mem_append_right _ h.aux
  have andC : C.conj = true := by
    rcases Box.inputs cw cq wn with ⟨ea,eb⟩ | ⟨ea,eb⟩
    · exact h.pack _ ag (ea ▸ hw) (eb ▸ hq)
    exact h.pack _ ag (ea ▸ hq) (eb ▸ hw)
  obtain ⟨d,hd⟩ := Box.blocked_value (h.fit.run.sound _ ag) andC cq
  obtain ⟨r,hr⟩ := h.value.phase
  have neq : C.dst ≠ q := fun e => h.fit.run.chain.sep hq (mem_ids.mpr ⟨_,ag,e⟩)
  have bad : xor r b ≠ d := by
    intro eb
    have fixed : Fixed τ.Dom (n.port C.dst) := hd.restrict (fun l hl => by
      obtain ⟨hl,tl⟩ := (h.face.dom _).mp hl
      exact ⟨hl,by rw [show n.v l q = xor r (t l) from hr _ hl,tl,eb]⟩)
    have same := h.routed _ (full.live _ hc) _ ci
    exact varying_coord h.face.sub.inst (h.face.clean.normal.realSub _ (h.face.perm.mem_iff.mp
      (h.read_real (List.mem_map_of_mem h.left)))) (((h.reads _ h.left).2.symm.restrict
        h.face.sub.dom).fixed (same.symm.fixed fixed))
  obtain ⟨x,y,hx,hy,tx,ty,ne⟩ := h.varies_partner gc neq
  have atD (x) (hx : σ.Dom x) (tx : t x = !b) : n.v x q = d := by
    rw [show n.v x q = xor r (t x) from hr _ hx,tx,Bool.eq_not_of_ne (Ne.symm bad)]
    simp
  exact ne (hd.eq ⟨hx,atD _ hx tx⟩ ⟨hy,atD _ hy ty⟩)

end Inlet
end KnuthNet
