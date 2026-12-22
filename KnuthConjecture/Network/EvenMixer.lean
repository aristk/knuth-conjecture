import KnuthConjecture.Network.ShiftedPair
import KnuthConjecture.Network.SymbolicCodes

set_option autoImplicit false

/-! # A linear mixer at a repeated pair would give a shared sum -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


private theorem mixed_test (a b s l r d : Bool)
    (test : ∀ t, Distinguishes true (onCube (comparisonAnd a b) t true)
      (onCube (selectorK l r false s d) t true)) : s = false := by
  -- On i ≠ q the second signal must transmit j in both phases.
  have off : r = false := by
    rw [← Bool.not_eq_true]
    intro block
    exact (test false).middle (i := false) (q := true) rfl rfl
      (by simp [onCube, selectorK, controlBit, block])
  rw [← Bool.not_eq_true]
  intro flip
  exact (test true).middle (i := false) (q := true) rfl rfl
    (by simp [onCube, selectorK, controlBit, flip, off])

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h


local notation "τ₀" => cut11 σ t p false

theorem no_linear (pack : Packed n) (hp : PairedShape τ₀ k a u i j l c e A B)
    (di : k.d i = 2) (dj : k.d j = 2)
    (no : ∀ C ∈ k.G, C.dst = c → C.conj = true → C.reads i → C.reads j → False) : False := by
  obtain ⟨⟨α,β,M,hs,ei,dj',_⟩,a₁,b₁,jg⟩ := h.twice_pair pack hp.pair di dj
  obtain ⟨ha,ac,hi,hj,ne,ai,_⟩ := hp.pair
  obtain ⟨hc,L,hl,el⟩ := h.row_mixer pack hi hj ne hp.mixer no
  have eq : e = l := hp.route.resolve_right (by
    rintro ⟨⟨C,hC,ed,cc,ci,cj⟩,_⟩;exact no C hC ed cc ci cj)
  subst e
  have val := (h.eq false).fit.run.row_xor hl (el.trans (List.Perm.swap _ _ _))
  obtain ⟨g,hg,im⟩ := h.origin hp.gate
  have gc := (Box.of_image im).2.2.2.trans hp.conj
  obtain ⟨d,gd,fd⟩ := Box.reads.preimage im hp.tx
  obtain ⟨z,gz,fz⟩ := Box.reads.preimage im hp.ty
  obtain ⟨s,vk⟩ := h.control_phase pack hc hi hj val (gd.refs hg _) fd
  obtain ⟨sh,_,_,_,ph'⟩ := h.input_phase pack hg gc gz hp.right fz
  have bits := (h.signed hi).xor (h.signed hj)
  obtain ⟨a₂,b₂,kg⟩ := h.and_code hg im hp.conj gz gd fz fd hp.xy.symm ph'
    (vk.trans ((Same.refl _ _).xor bits))
  have norm (s d t : Bool) : controlBit false s d t = xor (d && s) t := by cases d <;> simp [controlBit]
  have res := h.tests (F := comparisonAnd a₁ b₁) (G := selectorK a₂ b₂ false s sh)
    pack hp.group hi ⟨_,ha,ac,ai⟩ (.inl di) hp.output jg
    (by simpa only [TwinCode,selectorK,norm] using kg)
  obtain rfl := mixed_test _ _ _ _ _ _ res
  simp only [Bool.and_false,Bool.false_xor] at vk
  have hh : NewSum σ n a n d i j := ⟨h.toMainCase,h.fit.run,h.reads,h.ports (h.balanced pack),
    rfl,(h.pre_aux pack hc (gd.refs hg _) fd).1,(h.mem hi).1,(h.mem hj).1,ne,vk⟩
  have diff {v w} (hw : f w = some v) (hv : v ∈ k.X) : d ≠ w :=
    fun e => (h.eq false).fit.run.lin.sep hv hc (Option.some.inj (hw.symm.trans (e ▸ fd)))
  exact hh.avoids (h.swings pack hs.left) ⟨g,hg,gc,gd⟩ (hs.left.aux h.row h.fit.run.lin).1
    (hs.right.aux h.row h.fit.run.lin).1 hs.ne (diff ei hi) (diff dj' hj)
    hs.gate hs.conj hs.first hs.second (hs.shift h.fit.run vk)

end TwinPivot
#print axioms TwinPivot.no_linear
end KnuthNet
