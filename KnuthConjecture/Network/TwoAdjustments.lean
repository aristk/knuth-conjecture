import KnuthConjecture.Network.BlockChannel

set_option autoImplicit false

/-! # Both arms require a change on the opposite face -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def SideArm (σ : State145) (n : Net) (q i e : Nat) : Prop :=
  (e ∈ n.Y ∧ Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i))) ∨
    ∃ C ∈ n.G, C.dst = e ∧ C.conj = true ∧ C.reads q ∧ C.reads i

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

local notation "π" => triple τ u (a i) (a j)
local notation "F" => ThreeFiber σ t u (a i) (a j)

theorem not_direct (test : ∀ {x y}, F x y → n.v x A.dst = n.v y A.dst → target σ x = target σ y) :
    e ≠ i := by
  rintro rfl
  obtain ⟨r,hr⟩ := Box.blocked_value (h.fit.run.sound _ h.ag) h.andA h.ae
  obtain ⟨s,hs⟩ := h.reads.phase_sign h.left
  let d := xor (xor s r) (triple τ u (a e) (a j))
  obtain ⟨v,hv,_,ht⟩ := h.face.sensitive_three h.mounted.direct.rel h.many_signs d
  obtain ⟨x,hx,xi,xj⟩ := h.face.choose_pair h.mounted.direct hv (triple τ u (a e) (a j)) d d
  obtain ⟨y,hy,yi,yj⟩ := h.face.choose_pair h.mounted.direct hv (triple τ u (a e) (a j)) d (!d)
  have read {z} (hz : σ.Dom z) (he : mismatch σ (triple τ u (a e) (a j)) (a e) z = d) :
      n.v z e = r := by
    rw [hs _ hz,bxor_cancel145 he]
    simp
  have eq := ht _ _ hx hy (test (hx.symm.trans hy)
    (hr.eq ⟨hx.right,read hx.right xi⟩ ⟨hy.right,read hy.right yi⟩))
  rw [Selected,Selected,xi,xj,yi,yj] at eq
  cases d <;> simp [selectPair] at eq

theorem signal (hc : C ∈ H) (ci : f C.dst = some i) :
    ∃ w, C.reads w ∧ f w = some i := by
  have ne : f C.dst ≠ some C.dst := by
    intro eq
    exact h.fit.run.chain.sep (List.mem_append_left _ h.left)
      (mem_ids.mpr ⟨_,h.subG hc,Option.some.inj (eq.symm.trans ci)⟩)
  obtain ⟨w,hw,eq⟩ := (h.step hc ne).2
  exact ⟨_,hw,eq.trans ci⟩

theorem through_g (ne : e ≠ i) (no : ¬Spare σ n q H f i) :
    ∃ C ∈ H, C.dst = e ∧ C.reads g.dst ∧ C.reads i := by
  obtain ⟨C,hc,rfl,cg,_⟩ := h.ordinary no ne
  obtain ⟨w,hw,wi⟩ := h.signal hc h.ei
  refine ⟨_,hc,rfl,cg,?_⟩
  rcases h.source (hw.refs hc _) wi with rfl | ha | ⟨T,ht,rfl,tq | tg⟩
  · exact hw
  · exact (no (.inl ⟨_,ha,wi⟩)).elim
  · exact (no (.inr ⟨_,ht,tq,wi⟩)).elim
  exact (h.chain.no_loop hc (((h.sole hc cg).only _ (h.subG ht) tg) ▸ hw)).elim

theorem through_q (ne : e ≠ i) (off : ¬Continuation g H f i) :
    SideArm σ n q i e := by
  rcases h.source (h.ae.refs h.old _) h.ei with ex | he | ⟨C,hc,ce,cq | cg⟩
  · exact (ne ex).elim
  · obtain ⟨_,⟨r,pe⟩,_⟩ := he
    exact .inl ⟨pe.aux,h.shift (List.mem_append_right _ pe.aux) h.left ne
      (h.cut ▸ h.routed _ (h.ae.refs h.old _) _ h.ei)⟩
  · subst e
    obtain ⟨w,hw,wi⟩ := h.signal hc h.ei
    have ci : C.reads i := by
      rcases h.source (hw.refs hc _) wi with rfl | ha | ⟨T,ht,rfl,tq | tg⟩
      · exact hw
      · have := (h.second hc cq).1
        have := (h.single_adjustment h.pack h.aux h.qp ha).1
        omega
      · exact (h.chain.no_loop hc (((h.second hc cq).2 _ ht tq) ▸ hw)).elim
      exact (off ⟨_,ht,tg,wi⟩).elim
    have hq : q ∈ n.U := List.mem_append_right _ h.aux
    have hi : i ∈ n.U := List.mem_append_left _ h.left
    refine .inr ⟨_,h.subG hc,rfl,?_,cq,ci⟩
    rcases Box.inputs ci cq (h.fit.run.lin.sep h.left h.aux) with ⟨ea,eb⟩ | ⟨ea,eb⟩
    · exact h.pack _ (h.subG hc) (ea ▸ hi) (eb ▸ hq)
    exact h.pack _ (h.subG hc) (ea ▸ hq) (eb ▸ hi)
  exact (off ⟨_,hc,cg,ce ▸ h.ei⟩).elim

theorem both (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (first : FullStop n g H) (route : Continuation g H f i) :
    (∃ C ∈ H, C.dst = e ∧ C.reads g.dst ∧ C.reads i) ∧ SideArm σ n q j c := by
  have off := h.unique_continuation route
  have ne := k.not_direct fun hf eq => h.test k route hf.swap eq
  have spare := ((k.bypass first off).resolve_left ne).2
  exact ⟨h.through_g (h.not_direct (h.test k route)) (fun si => h.ne (h.one_extra si spare)),
    k.through_q ne off⟩

end Inlet
end KnuthNet
