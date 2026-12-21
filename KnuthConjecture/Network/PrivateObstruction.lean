import KnuthConjecture.Network.JoinedDirect
import KnuthConjecture.Network.LabelsAll

set_option autoImplicit false

/-! # Two private inputs at one AND force a third direct input -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

theorem AtAnd.private_pair (h : AtAnd σ τ n a q g p b) (hq : n.d q = 1)
    (hr : r ∈ n.X) (ne : r ≠ q) (gr : g.reads r) (hd : n.d r = 1) : ThreeDirect n := by
  obtain ⟨_,_,_,_,hj⟩ := h.join_face hq hr ne gr hd
  obtain ⟨_,_,_,i,_,hm⟩ := h.mounted hj.eq
  obtain ⟨_,_,ht,hc,ti,_⟩ := hj.pair hm
  obtain ⟨hi,iq,ir,_⟩ := hj.old hm.left
  exact ⟨_,h.prim.input,_,hr,_,hi,ne.symm,iq.symm,ir.symm,
    ⟨_,h.gate,h.conj,h.arg⟩,⟨_,h.gate,h.conj,gr⟩,⟨_,ht,hc,ti⟩⟩

theorem Obstructed.selector (h : Obstructed σ n a) (no : ¬ThreeDirect n)
    (hp : ¬AndPorts n) : HasSelector σ n a := by
  apply Classical.byContradiction
  intro hs
  have single (g) (hg : g ∈ n.G) (hc : g.conj = true) (q) (hq : q ∈ n.X) (hr : g.reads q) :
      n.d q = 1 := by
    obtain ⟨_,_,_,ha⟩ := h.block hq hg hc hr
    exact ha.degree.resolve_right (fun hd => hs (ha.selector hd no))
  apply hp
  intro g hg hc q hq harg
  have hd := single g hg hc q hq harg
  refine ⟨hd,?_⟩
  intro r hr gr
  obtain ⟨_,_,_,ha⟩ := h.block hq hg hc harg
  exact Classical.byContradiction (fun ne => no (ha.private_pair hd hr ne gr (single g hg hc r hr gr)))

theorem Equality.selector (h : Equality σ n a) (ih : Below RankClaims σ) (st : SymmetryStep σ)
    (hb : Balanced σ) (hn : ¬LA n) (no : ¬ThreeDirect n) : HasSelector σ n a :=
  (h.obstructed ih hb hn).selector no (fun hp => hn (h.labels_all ih st hb hp))

#print axioms Equality.selector
end KnuthNet
