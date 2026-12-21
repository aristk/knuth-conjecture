import KnuthConjecture.Network.TightRequests

set_option autoImplicit false

/-! # Completing the cycle argument -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n : Net} {z : Bits} {I J : Rows} {r : Row} {q i j p : Nat}
    {t : Sig} {g : Box} {e : Nat} {s₁ : Row}

namespace CycleBlock
variable (h : CycleBlock σ n a q I J)
include h

theorem price_six (f : AuxFace σ n a q t p) (b : Bool) : cost11 σ t p b = 6 :=
  h.tight.long_price h.support.1 f.linear f.pivot f.odd (f.value.symm.trans h.support.2) b

theorem no_collision (ha : AndInput n q) : ¬Colliding σ n q := by
  intro sum
  by_cases large : 3 ≤ n.d q
  · exact h.no_branch_sum h.rows.aux large ha sum
  have hp : q ∈ n.P := by
    obtain ⟨g,hg,_,gq⟩ := ha
    exact mem_ports.mpr ⟨gq.refs hg _,List.mem_append_right _ h.rows.aux⟩
  have len : 4 ≤ I.length := by have := h.few; have := h.support.1; omega
  have hq : q ∈ I.flatten := List.count_pos_iff.mp (by rw [h.one];decide)
  obtain ⟨s,hs,hm⟩ := List.mem_flatten.mp hq
  obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos
    (by rw [List.length_erase_of_mem hs];omega : 0 < (I.erase s).length)
  have off : q ∉ r := by
    intro he
    have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,hr,he⟩)
    have := List.count_pos_iff.mpr hm
    have eq := h.one
    rw [(List.perm_cons_erase hs).flatten.count_eq,List.flatten_cons,List.count_append] at eq
    omega
  have hr' := List.mem_of_mem_erase hr
  have high : 3 ≤ saving n q r := by
    have := h.rows.count h.basic hr'
    rw [rowWeight,List.count_eq_zero_of_not_mem off] at this
    have hd : 2 ≤ n.d q := h.opt.paid _ h.rows.aux
    have := h.basic.normal.wide _ (h.rows.row hr')
    omega
  obtain ⟨i,j,p,f,pair⟩ := h.comparison_form h.rows.aux sum
  obtain ⟨_,_,_,_,_,bad⟩ := f.crossed h.rows hr' (.inr ⟨high,off⟩) hp pair (h.price_six f)
  exact bad.impossible

theorem face (hg : g ∈ n.G) (hc : g.conj = true) (gq : g.reads q) :
    ∃ τ t p b, BlockSide σ τ n a q t p b g := by
  obtain ⟨t,p,f⟩ := h.aux_face h.rows.aux
  obtain ⟨b,hb⟩ := f.blocking hg hc gq
  obtain ⟨fee,face⟩ := f.full_at (h.no_collision ⟨_,hg,hc,gq⟩) (by rw [h.price_six f b]; decide : 6 ≤ cost11 σ t p b)
  exact ⟨_,_,_,_,f,h.pack,rfl,face,fee,hg,hc,gq,hb⟩

#print axioms face

end CycleBlock

/-! ## The partner of a cycle must be a sum of two labels -/

namespace CycleEdges
variable (h : CycleEdges σ n a q I J)
include h

theorem pair_exit (max : MaxInputs σ n) (first : FirstAnd n g) (gq : g.reads q)
    (ge : g.reads e) (ne : q ≠ e) (pe : PrivateEnd n e r) (len : r.length ≤ 4)
    (narrow : n.d q = 3 → r.length = 3)
    (small : n.d q = 3 ∨ SmallSaving n e ∨ (Balanced σ ∧ ¬EvenPort σ n q)) :
    ∃ i ∈ places n.X I, ∃ j ∈ places n.X I, r.Perm [e,i,j] := by
  obtain ⟨τ,t,p,b,face⟩ := h.face first.gate first.conj gq
  have side := face.absorb ge ne.symm (.inl (List.mem_append_right _ pe.aux))
  have cov (i) (hi : i ∈ r) (off : i ≠ e) : i ∈ I.flatten := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨U,Z,hm,hu⟩ := h.minor
    exact h.unused_leaf side pe hm hu ((List.mem_erase_of_ne off).mpr hi)
      (fun he => hn (hm.2.2.1 _ he)) (fun he => hn (places.mem.mp he).1)
  have cp : CyclePartner σ n a q I J g e r := by
    refine ⟨h,first,gq,ge,ne,pe,len,cov,?_⟩
    intro i W perm hy hx
    rcases small with he | sm | he
    · exact .inl he
    · exact (pe.no_mixed h.toMainCase h.pack sm hy perm hx).elim
    exact .inr he
  have all (i) (hi : i ∈ r.erase e) : i ∈ places n.X I := by
    obtain ⟨off,hr⟩ := (h.basic.normal.distinct _ pe.row).mem_erase_iff.mp hi
    have hm := cov i hr off
    exact places.mem.mpr ⟨hm,(List.mem_append.mp (h.fit.run.lin.rows i
      (h.rows.sub hm))).resolve_right (fun hy => cp.finish side hi hy)⟩
  have heavy (i) (hi : i ∈ r) (hx : i ∈ n.X) : n.d i = 2 := by
    have off : i ≠ e := fun he => h.fit.run.lin.out pe.aux (he ▸ hx)
    exact h.twice i (all i ((List.mem_erase_of_ne off).mpr hi))
  have nd := List.perm_cons_erase pe.mem
  have hw := h.basic.normal.wide _ pe.row
  have size := nd.length_eq
  generalize he : r.erase e = W at nd all size
  match W with
  | [] => simp at size;omega
  | [_] => simp at size;omega
  | [i,j] => exact ⟨_,all i (by simp),_,all j (by simp),nd⟩
  | [i,j,u] =>
    have len' : r.length = 4 := size
    have trio : Trio σ n a e i j u r :=
      ⟨h.toMainCase,pe.pivot h.fit.run,nd,(places.mem.mp (all i (by simp))).2,
        (places.mem.mp (all j (by simp))).2,(places.mem.mp (all u (by simp))).2,heavy⟩
    rcases h.shape with ⟨s,ex,aux⟩ | ⟨s,ns,_⟩
    · exact (trio.private_end h.pack pe.degree (h.wide_end max pe (by omega)) first.gate
        first.conj ge gq ne ex (fun w hw => h.fit.run.lin.out (aux w hw))).elim
    have := narrow ns.three
    omega
  | _::_::_::_::_ => simp at size;omega

end CycleEdges

/-! ## Finishing the private and the even branching cycle cases -/

theorem PrivateEnd.xor_reads (pe : PrivateEnd n q r) (h : MainCase σ n a)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (perm : r.Perm [q,i,j]) :
    Same σ.Dom (n.port q) (xor11 (a i) (a j)) := by
  apply Same.trans _ ((h.reads _ hi).2.xor (h.reads _ hj).2)
  obtain ⟨b,hb⟩ := h.fit.run.holds _ pe.row
  refine ⟨b,fun x hx => ?_⟩
  have he := hb x hx
  rw [par,par_perm perm] at he
  simpa [parityOver,Net.port,wire] using he

theorem PrivateEnd.cycle_edges (pe : PrivateEnd n q r) (h : MainCase σ n a)
    (pack : Packed n) (sm : SmallSaving n q) (hi : i ∈ n.Y) (hj : j ∈ n.Y)
    (perm : r.Perm [q,i,j]) (rows : SupportRows n q I J) : CycleEdges σ n a q I J := by
  refine ⟨pe.cycle h pack sm hi hj perm rows,.inl ⟨r,pe,?_⟩,?_⟩
  · intro l hl
    have := perm.mem_iff.mp hl
    simp at this
    rcases this with rfl|rfl|rfl <;> first | exact pe.aux | assumption
  intro s hs
  have := rows.count h.basic hs
  have := sm rows _ hs
  have := pe.degree
  omega

theorem CycleBlock.pair_steady (h : CycleBlock σ n a q I J)
    (hi : i ∈ places n.X I) (hj : j ∈ places n.X I) (ne : i ≠ j)
    (hz : Shift σ z) (zi : z (a i) = true) (zj : z (a j) = true)
    (off : ∀ l ∈ σ.Re, l ≠ a i → l ≠ a j → z l = false) : Steady σ n z q := by
  let W := ((places n.X I).erase i).erase j
  have perm : (places n.X I).Perm (i::j::W) :=
    (List.perm_cons_erase hi).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne ne.symm).mpr hj)).cons i)
  have ix := (places.mem.mp hi).2
  have jx := (places.mem.mp hj).2
  have inj {u v : Nat} := h.reads.injective (i := u) (j := v) h.opt (nonconstant h.inst (by have := h.big;omega))
  intro x hx
  have hy := dom_translate hx hz
  have same : parityOver W (n.v x) = parityOver W (n.v (xorDir x z)) := by
    apply par_congr
    intro l hl
    obtain ⟨lj,hl⟩ := (h.unique.erase i).mem_erase_iff.mp hl
    obtain ⟨li,hl⟩ := h.unique.mem_erase_iff.mp hl
    have lx := (places.mem.mp hl).2
    have hz' := off (a l) (h.read_real (List.mem_map_of_mem lx))
      (fun he => li (inj lx ix he)) (fun he => lj (inj lx jx he))
    exact (h.reads _ lx).2.agree hx hy (by simp [coord,xorDir,hz'])
  apply h.support.2.agree hx hy
  unfold par
  rw [par_perm perm,par_perm perm]
  have ei := (h.reads _ ix).2.diff hx hy
  have ej := (h.reads _ jx).2.diff hx hy
  have same' : xor (n.v x i) (n.v x j) = xor (n.v (xorDir x z) i) (n.v (xorDir x z) j) := by
    apply bxor_false145
    rw [xor_exchange]
    change xor (xor (n.port i x) (n.port i (xorDir x z))) (xor (n.port j x) (n.port j (xorDir x z))) = false
    rw [ei,ej]
    simp [coord,xorDir,zi,zj]
  change xor (n.v x i) (xor (n.v x j) (parityOver W (n.v x))) = xor (n.v (xorDir x z) i)
    (xor (n.v (xorDir x z) j) (parityOver W (n.v (xorDir x z))))
  rw [same,← Bool.xor_assoc,← Bool.xor_assoc,same']

theorem CycleBlock.no_odd_exit (h : CycleBlock σ n a q I J)
    (max : MaxInputs σ n) (first : FirstAnd n g) (gq : g.reads q) (ge : g.reads e)
    (ne : q ≠ e) (pe : PrivateEnd n e r) (len : r.length = 3)
    (ns : NarrowSupport σ n a q I J s₁) (even : EvenPort σ n q)
    (hb : Balanced σ) (odd : ¬EvenPort σ n e) : False := by
  have edges : CycleEdges σ n a q I J := by
    refine ⟨h,.inr ⟨_,ns,even⟩,?_⟩
    intro s hs
    have := h.rows.count h.basic hs
    have := ns.three
    have := ns.equal _ hs
    omega
  obtain ⟨i,hi,j,hj,perm⟩ := edges.pair_exit max first gq ge ne pe (by omega)
    (fun _ => len) (.inl ns.three)
  have ix := (places.mem.mp hi).2
  have jx := (places.mem.mp hj).2
  exact odd (h.even_of_sum hb ⟨_,h.read_real (List.mem_map_of_mem ix),_,
    h.read_real (List.mem_map_of_mem jx),pe.xor_reads h.toMainCase ix jx perm⟩)

#print axioms CycleBlock.no_odd_exit

end KnuthNet
