import KnuthConjecture.Network.FunctionalPair

set_option autoImplicit false

/-! # A primary used in an equation cannot also replace an AND argument -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I I' R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem Box.and_shift {D : Domain} (h : g.ok D n.v) (hc : g.conj = true)
    (hq : g.reads q) (he : g.reads e) (ne : q ≠ e)
    (same : Same D (n.port e) (fun v => xor (n.v v q) (t v))) :
    Op D true (n.port q) t (n.port g.dst) := by
  obtain ⟨a,b,c,hh⟩ := Box.and_phases h hc hq he ne
  obtain ⟨d,hd⟩ := same.phase
  refine ⟨a,xor b (xor d (!a)),Same.of_phase (b := c) (fun v hv => ?_)⟩
  have eq (a b c d q x : Bool) : xor c (xor a q && xor b (xor d (xor q x))) =
      xor c (xor a q && xor (xor b (xor d (!a))) x) := by
    by_cases h : a = q
    · simp [h]
    rw [Bool.eq_not_of_ne (Ne.symm h)]
    simp only [Bool.xor_assoc]
  change n.v v g.dst = _
  rw [hh _ hv,show n.v v e = _ from hd v hv]
  exact eq _ _ _ _ _ _

theorem MainCase.replace_and (h : MainCase σ n a) (hb : Balanced σ)
    (hg : g ∈ n.G) (hq : q ∈ n.U) (hx : x ∈ n.X)
    (ok : Op σ.Dom true (n.port q) (n.port x) (n.port g.dst)) :
    ∃ m C, Obstructed σ m a ∧ m.X = n.X ∧ RowGlue {n with G := m.G} m ∧
      C ∈ m.G ∧ C.conj = true ∧ C.reads x := by
  let C : Box := ⟨g.dst,q,x,true⟩
  obtain ⟨G,L,hp,he,hc⟩ := h.fit.run.chain.retarget (r := C) hg rfl
    (.inl hq) (.inl (List.mem_append_left _ hx))
  let t := {n with G := G}
  have run : Runs σ.Dom (target σ) t := by
    refine ⟨h.fit.run.lin.program_ports _ _,h.fit.run.holds,h.fit.run.wide,hc,?_,h.fit.run.result⟩
    intro B hB
    rcases List.mem_cons.mp (he.mem_iff.mp hB) with rfl | hl
    · exact ok
    exact h.fit.run.sound _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hl))
  have price : t.price = n.price := by simp [t,Net.price,Net.gates,he.length_eq,hp.length_eq]
  have opt : Opt σ.Dom (target σ) (Input σ) t :=
    ⟨run,⟨h.opt.src.input⟩,fun _ e d => price.symm ▸ h.opt.low _ e d⟩
  obtain ⟨m,hm,mb,pm,vm,_,gl⟩ := opt.tidy_track
    (nonconstant h.inst (by have := h.big;omega)) run.holds
  have mx : m.X = n.X := gl.inputs
  have eq : Equality σ m a := ⟨h.inst,h.large,by rw [pm,price];exact h.price,hm,mb,
    by intro i hi;rw [Net.port,vm];exact h.reads _ (mx ▸ hi),h.lowerIH,h.rankIH⟩
  refine ⟨m,C,⟨eq,h.below,hb,.inl ⟨h.big,h.index⟩⟩,mx,?_,?_,rfl,.inr rfl⟩
  · rw [gl.gates];exact gl
  rw [gl.gates]
  exact he.mem_iff.mpr List.mem_cons_self

theorem MainCase.necessary_row (h : MainCase σ n a) (hb : Balanced σ)
    (hg : g ∈ n.G) (hq : q ∈ n.U) (hx : x ∈ n.X) (hr : r ∈ n.R) (xr : x ∈ r)
    (ok : Op σ.Dom true (n.port q) (n.port x) (n.port g.dst)) :
    ∃ l ∈ n.X, l ≠ x ∧ l ∈ r := by
  obtain ⟨m,C,hm,mx,gl,hC,cC,cx⟩ := h.replace_and hb hg hq hx ok
  have xm : x ∈ m.X := mx.symm ▸ hx
  obtain ⟨_,_,_,ha⟩ := hm.block xm hC cC cx
  have xu := List.mem_append_left m.Y xm
  have eq := m.degree xu
  rw [gl.count _ xu] at eq
  change m.d x = n.R.flatten.count x + (refs m.G m.o).count x at eq
  have pos := List.count_pos_iff.mpr (cx.refs hC m.o)
  have old := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,hr,xr⟩ : x ∈ n.R.flatten)
  have d := ha.degree
  obtain ⟨_,_,_,ht⟩ := ha.repeat (by omega)
  obtain ⟨_,_,_,_,_,_,_,sp⟩ := ht.some_splice
  obtain ⟨s,hs,l,hl,c,perm,_,_,ne⟩ := sp.reaches (sole_of_count hC cx (by omega))
  have hs' : s ∈ n.R := gl.short _ hs (by rw [perm.length_eq];rfl)
  have es : s = r := by
    apply Classical.byContradiction
    intro no
    rw [(List.perm_cons_erase hr).flatten.count_eq,List.flatten_cons,List.count_append] at eq
    have := List.count_pos_iff.mpr xr
    have := List.count_pos_iff.mpr (List.mem_flatten.mpr
      ⟨_,(List.mem_erase_of_ne no).mpr hs',perm.mem_iff.mpr List.mem_cons_self⟩ :
        x ∈ (n.R.erase r).flatten)
    omega
  exact ⟨_,mx ▸ hl,ne,es ▸ perm.mem_iff.mpr (by simp)⟩

end KnuthNet
