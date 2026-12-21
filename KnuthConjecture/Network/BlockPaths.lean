import KnuthConjecture.Network.FullStop

set_option autoImplicit false

/-! # A triangle must use the continuation of the blocking gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


def Continuation (g : Box) (H : Program) (f : Wiring) (i : Nat) : Prop :=
  ∃ C ∈ H, C.reads g.dst ∧ f C.dst = some i

namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

theorem unique_continuation
    (hi : Continuation g H f i) : ¬Continuation g H f j := by
  obtain ⟨_,hc,cg,ci⟩ := hi
  rintro ⟨_,ht,tg,tj⟩
  exact h.distinct_paths hc cg ci ht tg tj

theorem private_q (first : FullStop n g H) (off : ¬Continuation g H f i)
    (hc : C ∈ H) (cq : C.reads q) (ce : C.dst = e) : PrivateWire n e := by
  subst e
  have sole : Sole n.G n.o C.dst A := by
    refine ⟨fun eq => h.no_out (eq ▸ h.ei),?_⟩
    intro T ht tc
    apply Classical.byContradiction
    intro ne
    have hh := first.rest _ ht (fun e => h.not_partner first hc h.ei (e ▸ tc))
    obtain ⟨ti,tq | tg⟩ := h.through hh ne tc h.ei
    · exact h.chain.no_loop hc (((h.second hc cq).2 _ hh tq) ▸ tc)
    exact off ⟨_,hh,tg,ti⟩
  exact .inr ⟨mem_ids.mpr ⟨_,h.subG hc,rfl⟩,sole.bound h.fit.run.chain h.ag
    (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ h.ag)⟩

theorem bypass (first : FullStop n g H) (off : ¬Continuation g H f i) :
    e = i ∨ (PrivateWire n e ∧ Spare σ n q H f i) := by
  rcases h.source (h.ae.refs h.old _) h.ei with eq | he | ⟨C,hc,ce,cq | cg⟩
  · exact .inl eq
  · exact .inr ⟨.inl he.2.1,.inl ⟨_,he,h.ei⟩⟩
  · exact .inr ⟨h.private_q first off hc cq ce,.inr ⟨_,hc,cq,ce ▸ h.ei⟩⟩
  exact (off ⟨_,hc,cg,ce ▸ h.ei⟩).elim

theorem passes_gate (k : Inlet σ τ n a q t p b g H m f u j i A B c)
    (first : FullStop n g H) (force : Compelled τ u (a i) (a j)) :
    Continuation g H f i ∨ Continuation g H f j := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨h1,h2⟩ := not_or.mp hn
  rcases h.bypass first h1 with eq | ⟨pe,si⟩ <;> rcases k.bypass first h2 with ec | ⟨pc,sj⟩
  · exact h.obstruction k force eq (.inl (ec ▸ k.left))
  · exact h.obstruction k force eq (.inr pc)
  · exact k.obstruction h force.swap ec (.inr pe)
  exact h.ne (h.one_extra si sj)

end Inlet
end KnuthNet
