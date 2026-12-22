import KnuthConjecture.Network.BlockedTriple

set_option autoImplicit false

/-! # Removing one AND cannot eliminate another reader of its input -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Box.disable (g : Box) (P : Settings) (hg : g.conj = true) (hr : g.reads q) :
    ∃ b, ∀ x y : Bits, x q = b → y q = b →
      g.evalAt P (x g.a) (x g.b) = g.evalAt P (y g.a) (y g.b) := by
  rcases hr with rfl | rfl
  · exact ⟨(P g).left,fun x y hx hy => by simp [Box.evalAt,hg,hx,hy]⟩
  exact ⟨(P g).right,fun x y hx hy => by simp [Box.evalAt,hg,hx,hy]⟩

theorem Box.unary (g : Box) (F : Bool → Bool) (i : Nat) :
    ∃ C : Box, C.dst = g.dst ∧ C.a = i ∧ C.b = i ∧
      ∃ s, ∀ P : Settings, P C = s → ∀ v, C.evalAt P v v = F v := by
  let c := F false
  let k := xor (F false) (F true)
  refine ⟨⟨g.dst,i,i,k⟩,rfl,rfl,rfl,⟨false,false,c⟩,fun P hp v => ?_⟩
  rw [Box.evalAt,hp]
  cases v
  · simp [c]
  change xor c (if k then true else false) = F true
  have bit (b : Bool) : (if b then true else false) = b := by cases b <;> rfl
  rw [bit]
  exact Bool.bne_self_left _ _

theorem MainCase.keep_reader (h : MainCase σ n a) (hg : g ∈ n.G) (cg : g.conj = true)
    (hq : q ∈ n.U) (gq : g.reads q) (sub : H ⊆ n.G) (ch : Chain (g.dst :: n.U) H n.o)
    (ha : A ∈ n.G) (ne : A ≠ g) (aq : A.reads q) : A ∈ H := by
  apply Classical.byContradiction
  intro off
  have nc := nonconstant h.inst (by have := h.big;omega)
  obtain ⟨P,hP⟩ := h.fit.run.sound.settings
  obtain ⟨d,hd⟩ := g.disable P cg gq
  obtain ⟨i,ai,ni⟩ := aq.other (h.opt.different nc _ ha)
  obtain ⟨T,eq⟩ := A.ordered P aq ai ni.symm
  obtain ⟨C,cd,ca,cb,r,hr⟩ := A.unary (T (!d)) i
  obtain ⟨G,L,hp,he,hc⟩ := h.fit.run.chain.retarget ha cd (.inr (ca ▸ ai)) (.inr (cb ▸ ai))
  let R : Settings := fun K => if K = C then r else P K
  obtain ⟨v,hv,ev⟩ := hc.set_gates n.v R σ.Dom
  have old {K} (hk : K ∈ n.G) (kn : K ≠ A) (x) (hx : σ.Dom x) :
      v x K.dst = K.evalAt P (v x K.a) (v x K.b) := by
    have mem := (List.mem_cons.mp (hp.mem_iff.mp hk)).resolve_left kn
    have ne' : K ≠ C := fun e => kn (h.fit.run.chain.same_box hk ha ((congrArg Box.dst e).trans cd))
    rw [ev _ (he.mem_iff.mpr (List.mem_cons_of_mem _ mem)) x hx]
    simp [Box.evalAt,R,ne']
  have out : Same σ.Dom (target σ) (wire v n.o) := by
    apply h.fit.run.result.trans
    apply Same.of_eq
    intro x hx
    have keep (l) (hl : l ∈ n.U) : n.v x l = v x l := congrFun (hv _ hl).symm x
    have same {K} (hk : K ∈ n.G) (kn : K ≠ A) : Unchanged K (n.v x) (v x) := by
      intro ea eb
      rw [hP _ hk x hx,old hk kn x hx,ea,eb]
    by_cases tx : n.v x q = d
    · refine ch.agree_refs ?_ (fun _ hm => same (sub hm) (fun e => off (e ▸ hm)))
      intro l hl _
      rcases List.mem_cons.mp hl with rfl | hu
      · rw [hP _ hg x hx,old hg ne.symm x hx]
        exact hd _ _ tx ((keep q hq).symm.trans tx)
      exact keep _ hu
    refine h.fit.run.chain.agree_refs (fun _ hu _ => keep _ hu) ?_
    intro K hk
    by_cases kn : K = A
    · subst K
      intro ea eb
      have ei : n.v x i = v x i := ai.elim (fun h => h ▸ ea) (fun h => h ▸ eb)
      rw [hP _ ha x hx,eq,Bool.eq_not_of_ne tx,ei,← cd,
        ev _ (he.mem_iff.mpr List.mem_cons_self) x hx,ca,cb,hr R (by simp [R])]
    exact same hk kn
  let k := {n with G := G, v := v}
  have run : Runs σ.Dom (target σ) k :=
    ⟨h.fit.run.lin.program_ports _ _,h.fit.run.holds.congr
      (fun _ hl => Same.of_eq (fun _ _ => congrFun (hv _ (h.fit.run.lin.rows _ hl)) _)),
      h.fit.run.wide,hc,ev.sound,out⟩
  have opt : Opt σ.Dom (target σ) (Input σ) k := by
    refine ⟨run,⟨fun l hl => ?_⟩,fun l hl src => ?_⟩
    · change ∃ t, Input σ t ∧ Same σ.Dom (wire v l) t
      rw [hv _ (List.mem_append_left _ hl)]
      exact h.opt.src.input _ hl
    have price : k.price = n.price := by simp [k,Net.price,Net.gates,hp.length_eq,he.length_eq]
    rw [price];exact h.opt.low _ hl src
  exact opt.different nc C (he.mem_iff.mpr List.mem_cons_self) (ca.trans cb.symm)

end KnuthNet
