import KnuthConjecture.Network.TwinPrivate

set_option autoImplicit false

/-! # Selecting a triangle with an originally unread third sign -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

local notation "F" => cut11 σ t p false

theorem another (hm : Mounted F k a u i j) {W : List Nat}
    (hw : σ.Re.Perm (u::a i::a j::W)) : ∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, Relates F [x,y,z] := by
  obtain ⟨x,hx,hn,no⟩ := (h.full false).second (h.full (!false))
    (h.aligned false) (h.aligned (!false)) hm.direct
  have hw' := (h.full false).perm.symm.trans hw
  have hh : x ∈ W := (List.mem_append.mp (show x ∈ [u,a i,a j] ++ W from
    hw'.mem_iff.mp hx)).resolve_left no
  obtain ⟨y,z,hr⟩ := triangle_of_linked (h.full false).clean hx hn
  obtain ⟨hy,hz⟩ := hm.direct.closed (h.full false).clean hw' _ hh _ _ hr
  exact ⟨_,hh,_,hy,_,hz,hr⟩

theorem unread (ht : ¬TriangleFree F) :
    ∃ u i j, Mounted F k a u i j ∧ u ∉ n.X.map a := by
  obtain ⟨v,_,_,hr⟩ := exists_triple (h.full false).clean ht
  obtain ⟨u,i,j,hm,_⟩ := h.located false _ (hr.real _ List.mem_cons_self) hr.not_isolated
  by_cases hu : u ∈ n.X.map a
  · obtain ⟨x,hx,hn,no⟩ := (h.full false).second (h.full (!false))
      (h.aligned false) (h.aligned (!false)) hm.direct
    obtain ⟨v,c,d,hm',hv⟩ := h.located false x hx hn
    refine ⟨_,_,_,hm',?_⟩
    intro he
    have old {w} (hw : w ∈ n.X.map a) (hn : w ∉ k.X.map a) : ∃ y ∈ n.soleInputs r, a y = w := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
      exact ⟨_,Classical.byContradiction fun e => hn
        (List.mem_map.mpr ⟨y,h.inputs.symm ▸ (mem_omit.mpr ⟨hy,e⟩),rfl⟩),rfl⟩
    obtain ⟨y,hy,ey⟩ := old hu hm.unread
    obtain ⟨z,hz,ez⟩ := old he hm'.unread
    have eq : v = u := ez.symm.trans ((congrArg a (h.sole h.row.row hz hy)).trans ey)
    rw [eq] at hm' hv
    rcases hm.direct.unique (h.full false).clean hm'.direct.rel with ⟨e,g⟩ | ⟨e,g⟩ <;>
      simp only [e,g,List.mem_cons,List.mem_nil_iff,or_false] at hv no <;> grind
  exact ⟨_,_,_,hm,hu⟩

theorem arm (pack : Packed n) (hm : Mounted F k a u i j) (hu : u ∉ n.X.map a)
    (ha : A ∈ k.G) (aj : A.reads j) (hg : g ∈ n.G) (im : g.image f = some A)
    (hc : g.conj = true) (ge : g.reads e) (ei : f e = some i) :
    ∃ s, PrivateShift n q i e s := by
  have corr := h.shifted pack hm ha aj hg im hc ge ei
  obtain ⟨z,hz⟩ := ((h.full false).mobile hm.direct).left
  have xx := base σ
  have yy := dom_translate xx hz.shift
  refine h.private_shift pack hm.left hm.first corr ei (ge.refs hg _) xx yy ?_ ?_ ?_
  · intro eq
    have hh := (h.reads _ corr.input).2.symm.agree xx yy eq
    simp [coord,xorDir,hz.first] at hh
  · exact h.value.agree xx yy (by rw [h.linear.map_xor,hz.fixed,Bool.xor_false])
  intro l hl ne
  have ha := hz.rest _ (h.read_real (List.mem_map_of_mem hl))
    (fun e => ne (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hl corr.input e))
    (fun e => hu (List.mem_map.mpr ⟨l,hl,e⟩))
  exact (h.reads _ hl).2.agree xx yy (by simp [coord,xorDir,ha])

end TwinPivot
#print axioms TwinPivot.arm
end KnuthNet
