import KnuthConjecture.Network.CorrectionRows

set_option autoImplicit false

/-! # The three original equations behind the mixed control -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}
variable {S L M' : Row}

structure Rotation (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) (r : Row)
    (p x y α β c : Nat) (S L M : Row) (R : Rows) (g : Box) : Prop
    extends BranchRow σ n a q i j r p where
  dx : x ∈ n.X
  dy : y ∈ n.X
  xy : x ≠ y
  first : Correction n q r x α
  second : Correction n q r y β
  mix : c ∈ n.Y
  distinct : [q,α,β,c].Nodup
  signal' : Same σ.Dom (n.port c) (fun v => xor (n.v v q) (xor (n.v v x) (n.v v y)))
  rows : n.R.Perm (r::S::L::M::R)
  firstRow : S.Perm [q,α,x]
  secondRow : L.Perm [q,β,y]
  length : M.length = 3
  subset : M ⊆ [x,y,α,β,c]
  absent : β ∉ R.flatten
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads α
  arg' : g.reads β
  sole : Sole n.G n.o β g


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem projected_primary (pack : Packed n) (cr : Correction n q r x α) (hx : x ∈ k.X)
    (he : e ∈ n.U) (ef : merged f i j e = some x) : e = x ∨ e = α := by
  rcases h.pre_primary pack (List.mem_append_left _ he) hx ef with ⟨_,eq⟩ | ⟨_,eq⟩
  · exact .inl (eq.resolve_right (fun m => (cr.outside h.toRowPair).1 m.1))
  exact .inr (eq.unique h.toRowPair cr (.inr rfl)).2

theorem middle_row (pack : Packed n) (dr : DoubleRow n q r x y α β S L R)
    (hx : x ∈ k.X) (hy : y ∈ k.X) (ne : x ≠ y) (hc : c ∈ k.Y)
    (hr : ∃ U ∈ k.R, U.Perm [x,c,y]) (dy : k.d y = 2)
    (ha : A ∈ k.G) (ay : A.reads y) :
    ∃ M J, R.Perm (M::J) ∧ M.length = 3 ∧ M ⊆ [x,y,α,β,c] ∧ β ∉ J.flatten ∧
      c ∈ n.Y ∧ f c = some c ∧ Sole k.G k.o y A := by
  have c1 : Correction n q r x α := ⟨(h.before hx).1,_,dr.first,dr.left⟩
  have c2 : Correction n q r y β := ⟨(h.before hy).1,_,dr.second,dr.right⟩
  have corr : TwoCorrections n q r x y := ⟨⟨_,c1⟩,⟨_,c2⟩,ne⟩
  obtain ⟨d,hz,fd⟩ := h.projected_rows dr
  obtain ⟨U,hu,eu⟩ := hr
  have len : U.length = 3 := by rw [eu.length_eq];rfl
  have uy : y ∈ k.U := List.mem_append_left _ hy
  rw [k.degree uy,h.glue.count _ uy,hz.flatten.count_eq] at dy
  have pos := List.count_pos_iff.mpr (ay.refs ha k.o)
  obtain ⟨M,hm,eq⟩ := List.mem_map.mp (hz.mem_iff.mp (h.glue.short U hu len))
  have em := (List.perm_cons_erase hm)
  rw [(em.map (List.map d)).flatten.count_eq,List.map_cons,List.flatten_cons,List.count_append,eq] at dy
  have := List.count_pos_iff.mpr (eu.mem_iff.mpr (by simp : y ∈ [x,c,y]))
  obtain ⟨l,hl,el⟩ := List.mem_map.mp
    (show c ∈ M.map d from eq.symm ▸ eu.mem_iff.mpr (by simp))
  have um (t) (ht : t ∈ M) : t ∈ n.U :=
    h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,dr.rest hm,ht⟩)
  have ex (t) (ht : t ∈ M) := fd t (List.mem_flatten.mpr ⟨_,hm,ht⟩)
  have ec : merged f i j l = some c := el ▸ ex l hl
  obtain rfl := h.fixed_aux corr hc (um _ hl) ec
  have cf := h.to_aux hc ec
  refine ⟨_,_,em,by rw [← len,← eq,List.length_map],?_,?_,
    (h.pre_aux hc (um _ hl) cf).1,cf,sole_of_count ha ay (by omega)⟩
  · intro l hl'
    have hh := eu.mem_iff.mp (eq ▸ List.mem_map_of_mem (f := d) hl')
    have f' := ex l hl'
    simp at hh ⊢
    rcases hh with hh | hh | hh
    · have := h.projected_primary pack c1 hx (um _ hl') (hh ▸ f')
      grind
    · exact .inr (.inr (.inr (.inr (h.fixed_aux corr hc (um _ hl') (hh ▸ f')))))
    have := h.projected_primary pack c2 hy (um _ hl') (hh ▸ f')
    grind
  intro abs
  obtain ⟨t,ht,bt⟩ := List.mem_flatten.mp abs
  have ht' := List.mem_of_mem_erase ht
  have e := fd β (List.mem_flatten.mpr ⟨_,ht',bt⟩)
  have eq' : d β = y := Option.some.inj (e.symm.trans (merged.name.mpr
    ⟨_,c2.sent h,by simp [replaceName,(h.before hy).2]⟩))
  have bad := List.count_pos_iff.mpr (List.mem_flatten.mpr
    ⟨_,List.mem_map_of_mem (f := List.map d) ht,List.mem_map.mpr ⟨_,bt,eq'⟩⟩)
  omega

theorem rotation (pack : Packed n) :
    ∃ x y α β c S L M R g, Rotation σ n a q i j r p x y α β c S L M R g := by
  obtain ⟨u,x,y,z',c,e,A,B,hs⟩ := h.paired_shape pack
  have corr := h.corrected pack hs.pair
  obtain ⟨hc,hr,signal⟩ := h.mixed_control pack hs
  obtain ⟨ha,ac,hx,hy,ne,ax,ay⟩ := hs.pair
  obtain ⟨dx,dy⟩ := h.paired_twice pack hs.pair
  obtain ⟨α,β,S,L,R,es,et,perm,nq,no⟩ := corr.rows h.toBranchRow
  have dr : DoubleRow n q r x y α β S L R := ⟨es,et,perm,nq,no⟩
  have c1 : Correction n q r x α := ⟨(h.before hx).1,_,dr.first,dr.left⟩
  have c2 : Correction n q r y β := ⟨(h.before hy).1,_,dr.second,dr.right⟩
  obtain ⟨M,J,rep,len,sub,abs,cy,cf,sole⟩ := h.middle_row pack dr hx hy ne hc hr dy ha ay
  obtain ⟨g,hg,im⟩ := h.origin ha
  have forced {x α} (hx : x ∈ k.X) (ax : A.reads x) (dx : k.d x = 2)
      (cr : Correction n q r x α) : g.reads α := by
    obtain ⟨l,gl,lx⟩ := Box.reads.preimage im ax
    have row := (h.primary_route pack hg im ha ac gl hx lx).2.resolve_left (by omega)
    exact (row.unique h.toRowPair cr (.inr rfl)).2 ▸ gl
  have fb : merged f i j β = some y := merged.name.mpr
    ⟨_,c2.sent h,by simp [replaceName,(h.before hy).2]⟩
  refine ⟨_,_,_,_,_,_,_,_,_,_,h.toBranchRow,c1.input,c2.input,ne,c1,c2,cy,?_,signal,
    (dr.perm h.turn.row).trans (((rep.cons L).cons S).cons r),es,et,len,sub,abs,
    hg,(Box.of_image im).2.2.2.trans ac,forced hx ax dx c1,forced hy ay dy c2,
    h.sole_before no sole im hg fb⟩
  have fa := c1.sent h
  have fb' := c2.sent h
  have ec := h.fit.run.lin.sep c1.input cy
  have ec' := h.fit.run.lin.sep c2.input cy
  have eq := h.mark
  simp
  grind

end PairTrace
end KnuthNet
