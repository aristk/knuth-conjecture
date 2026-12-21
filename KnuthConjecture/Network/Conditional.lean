import KnuthConjecture.Network.TwinTriangles

set_option autoImplicit false

/-! # An AND fed by two private corrections with a common signal -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

structure Conditional (σ ρ : State145) (n : Net) (a : Nat → Nat) (W : List Nat)
    (u i j q e d : Nat) (g : Box) (r s : Row) (K : Rows) : Prop extends MainCase σ n a where
  first : PrivateShift n q i e r
  second : PrivateShift n q j d s
  pair : Duo n g e d r s K
  unread : u ∉ n.X.map a
  perm : σ.Re.Perm (u::a i::a j::W)
  mobile : ∃ t, Mobile σ t u (a i) (a j)
  equal : EqualTriple σ ρ W u (a i) (a j)
  agree : Same ρ.Dom (n.port q) (coord (a i)) ∧ Same ρ.Dom (n.port q) (coord (a j))

namespace Conditional
variable (h : Conditional σ ρ n a W u i j q e d g r s K)
include h

theorem swap : Conditional σ ρ n a W u j i q d e g s r K := by
  obtain ⟨t,hm⟩ := h.mobile
  refine ⟨h.toMainCase,h.second,h.first,h.pair.swap,h.unread,h.perm.trans ((List.Perm.swap _ _ _).cons _),
    ⟨_,hm.swap⟩,?_,h.agree.symm⟩
  exact {h.equal with dom := fun x => (h.equal.dom x).trans (and_congr_right (fun _ => and_comm))}

theorem distinct : i ≠ j := by
  obtain ⟨_,hh⟩ := h.mobile
  exact fun e => hh.distinct.2.2 (congrArg a e)

theorem sub (x) (hx : ρ.Dom x) : σ.Dom x := ((h.equal.dom _).mp hx).1

theorem fixed : Fixed ρ.Dom (n.port e) := by
  have he := (h.fit.run.row_xor h.first.end'.row (h.first.row.trans
    (List.Perm.swap _ _ _))).restrict h.sub
  have hx := ((h.reads _ h.first.input).2.restrict h.sub).symm
  exact he.fixed (h.agree.1.trans hx)

theorem result : Fixed ρ.Dom (n.port g.dst) := by
  obtain ⟨F,hF⟩ := Box.table ((h.fit.run.restrict h.sub).sound _ h.pair.gate.gate)
  apply hF.fixed
  refine ⟨F (n.v ρ.x0 g.a) (n.v ρ.x0 g.b),fun x hx => ?_⟩
  have eq (l) (hl : g.reads l) : n.v x l = n.v ρ.x0 l := by
    rcases h.pair.one.pair h.pair.two h.pair.ne hl with rfl | rfl
    · exact h.fixed.eq hx (base ρ)
    exact h.swap.fixed.eq hx (base ρ)
  simp [eq _ (.inl rfl),eq _ (.inr rfl)]

theorem large_after : 16 ≤ phi11 ρ := by have := h.equal.price; have := h.big; omega

theorem outside (hi : c ∈ n.X) (ci : c ≠ i) (cj : c ≠ j) : a c ∈ ρ.Re := by
  rw [h.equal.real]
  have hv := nonconstant h.inst (by have := h.big; omega)
  have old := h.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hi))
  simp only [List.mem_cons] at old
  exact ((old.resolve_left (fun e => h.unread (List.mem_map.mpr ⟨_,hi,e⟩))).resolve_left
    (fun e => ci (h.reads.injective h.opt hv hi h.first.input e))).resolve_left
      (fun e => cj (h.reads.injective h.opt hv hi h.second.input e))

theorem reads_after (hx : m.X = omitNames [i,j] n.X) (hv : m.v = n.v) : Reads ρ m a := by
  intro l hl
  rw [hx] at hl
  obtain ⟨hm,ne⟩ := mem_omit.mp hl
  simp at ne
  rw [Net.port,hv]
  exact ⟨h.equal.clean.normal.realSub _ (h.outside hm ne.1 ne.2),(h.reads _ hm).2.restrict h.sub⟩

theorem free_after : TriangleFree ρ := by
  have view : View σ ρ W := ⟨fun _ e => h.perm.mem_iff.mpr (by simp [e]),
    fun _ e => h.equal.real ▸ e,by simp [h.equal.signs],h.sub,h.equal.extend⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,hr⟩ := exists_triple h.equal.clean no
  exact ((view.relation (fun _ e => h.equal.real ▸ hr.real _ e)).mp hr).not_free h.free

end Conditional
#print axioms Conditional.free_after
end KnuthNet
