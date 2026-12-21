import KnuthConjecture.Network.FragmentSelector

set_option autoImplicit false

/-! # Removing a closed fragment and retaining the live gates -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n k : Net} {x y : Bits} {X Y P : List Nat} {R : Rows}
    {r : Row} {q i j p : Nat} {b : Bool} {f : Wiring} {g A B C : Box} {w e : Nat} {W : List Nat}
    {G : Program} {D : Domain} {s : Sig}

open scoped Classical

noncomputable def innerNames (P : Nat → Prop) (X : List Nat) := X.filter (fun i => decide (P i))

noncomputable def outerNames (P : Nat → Prop) (X : List Nat) := X.filter (fun i => !decide (P i))

noncomputable def innerRows (P : Nat → Prop) (R : Rows) :=
  R.filter (fun r => decide (∃ i ∈ r, P i))

noncomputable def outerRows (P : Nat → Prop) (R : Rows) :=
  R.filter (fun r => !decide (∃ i ∈ r, P i))

variable {P₀ : Nat → Prop}

theorem mem_outerNames : i ∈ outerNames P₀ X ↔ i ∈ X ∧ ¬P₀ i := by simp [outerNames]
theorem mem_innerNames : i ∈ innerNames P₀ X ↔ i ∈ X ∧ P₀ i := by simp [innerNames]
theorem mem_innerRows : r ∈ innerRows P₀ R ↔ r ∈ R ∧ ∃ i ∈ r, P₀ i := by simp [innerRows]
theorem mem_outerRows : r ∈ outerRows P₀ R ↔ r ∈ R ∧ ∀ i ∈ r, ¬P₀ i := by simp [outerRows]

theorem outerNames_append : outerNames P₀ X ++ outerNames P₀ Y = outerNames P₀ (X ++ Y) :=
  by simp [outerNames]

namespace Region
variable (h : Region k a X A B P₀)
include h

theorem inner (hr : r ∈ innerRows P₀ k.R) (he : e ∈ r) : P₀ e := by
  obtain ⟨hr,_,hi,pi⟩ := mem_innerRows.mp hr
  exact h.rows _ hr _ hi pi _ he

theorem square (sq : Square k.Y k.R) :
    Square (outerNames P₀ k.Y) (outerRows P₀ k.R) := by
  have split : (innerRows P₀ k.R ++ outerRows P₀ k.R).Perm k.R :=
    List.filter_append_perm _ _
  have ext : Detect (outerNames P₀ k.Y) (outerRows P₀ k.R) := by
    intro z hz zero
    refine sq.det z (hz.mono fun _ e => (mem_outerNames.mp e).1) ?_
    intro r hr
    rcases List.mem_append.mp (split.mem_iff.mpr hr) with hin|hout
    · exact par_zero (fun i hi => hz _ (fun e => (mem_outerNames.mp e).2 (h.inner hin hi)))
    exact zero _ hout
  have int : Detect (innerNames P₀ k.Y) (innerRows P₀ k.R) := by
    intro z hz zero
    refine sq.det z (hz.mono fun _ e => (mem_innerNames.mp e).1) ?_
    intro r hr
    rcases List.mem_append.mp (split.mem_iff.mpr hr) with hin|hout
    · exact zero _ hin
    exact par_zero (fun i hi => hz _ (fun e => (mem_outerRows.mp hout).2 _ hi (mem_innerNames.mp e).2))
  refine ⟨sq.cols.filter _,?_,ext⟩
  have := ext.length_le (sq.cols.filter _)
  have := int.length_le (sq.cols.filter _)
  have en : (innerNames P₀ k.Y ++ outerNames P₀ k.Y).Perm k.Y := List.filter_append_perm _ _
  have eq := sq.size
  rw [← en.length_eq,← split.length_eq,List.length_append,List.length_append] at eq
  omega

theorem linear (run : Runs D s k) :
    Lin (outerNames P₀ k.X) (outerNames P₀ k.Y) (outerRows P₀ k.R) [] := by
  refine ⟨?_,?_,by simp,h.square run.lin.square⟩
  · rw [outerNames_append]
    exact run.lin.names.filter _
  intro j hj
  obtain ⟨r,hr,hj⟩ := List.mem_flatten.mp hj
  have ⟨mem,off⟩ := mem_outerRows.mp hr
  rw [outerNames_append]
  exact mem_outerNames.mpr ⟨run.lin.rows _ (List.mem_flatten.mpr ⟨_,mem,hj⟩),off _ hj⟩

end Region

theorem outer_charge (run : Runs D s k) (P : Nat → Prop) :
    (outerNames P k.X).length + (outerRows P k.R).flatten.length + 2 * k.R.length +
      (innerNames P k.X).length + (innerRows P k.R).length ≤
    k.X.length + k.R.flatten.length + 2 * (outerRows P k.R).length := by
  have sx : (innerNames P k.X ++ outerNames P k.X).Perm k.X := List.filter_append_perm _ _
  have sr : (innerRows P k.R ++ outerRows P k.R).Perm k.R := List.filter_append_perm _ _
  have wide := length_wide (R := innerRows P k.R) (fun _ hr => run.wide _ (mem_innerRows.mp hr).1)
  rw [← sx.length_eq,← sr.length_eq,← sr.flatten.length_eq,List.flatten_append]
  simp only [List.length_append]
  omega

/-! ## Six units inside the boundary of each fragment -/

noncomputable def innerGates (k : Net) (P : Nat → Prop) (A B : Box) :=
  (ids k.G).filter (fun l => decide (P l ∨ l = A.dst ∨ l = B.dst))

variable {P₀ : Nat → Prop}

theorem mem_innerGates :
    j ∈ innerGates k P₀ A B ↔ j ∈ ids k.G ∧ (P₀ j ∨ j = A.dst ∨ j = B.dst) := by
  simp [innerGates]

theorem Mixer.external (mix : Mixer k j w e) (run : Runs D s k) (hj : j ∈ k.X) (hw : w ∈ k.X) :
    e ∉ k.X := by
  intro he
  rcases mix with ⟨C,hc,rfl,_⟩|⟨r,hr,pe⟩
  · exact run.chain.sep (List.mem_append_left _ he) (mem_ids.mpr ⟨_,hc,rfl⟩)
  obtain ⟨t,ht,hm,_⟩ := (run.lin.square.perm (List.perm_cons_erase hr)).pick
  have := pe.mem_iff.mp hm
  simp at this
  apply run.lin.out ht
  rcases this with rfl|rfl|rfl <;> assumption

theorem Fragment.outputs (fr : Fragment τ k a X A B) (eq : Equality τ k a) :
    ∃ P, Region k a X A B P := by
  have out : TwoOutputs k a X A B := by
    cases fr with
    | four pf => exact pf.outputs eq
    | selector sel => exact sel.outputs
    | pair sh _ _ _ => exact sh.output
  obtain ⟨P,rows,o,m,step⟩ := out
  exact ⟨_,rows,o,m,step⟩

theorem Fragment.ends (fr : Fragment τ k a X A B) (run : Runs D s k) :
    A ∈ k.G ∧ B ∈ k.G ∧ A.dst ≠ B.dst := by
  cases fr with
  | four pf =>
    refine ⟨pf.gate,pf.other,fun e => ?_⟩
    obtain rfl := run.chain.same_box pf.gate pf.other e
    have nd := pf.nd
    simp at nd
    rcases pf.gq.pair pf.gr (by grind) pf.ti with e|e <;> grind
  | selector sel =>
    exact ⟨sel.gate,sel.other,fun e => sel.diff (run.chain.same_box sel.gate sel.other e)⟩
  | pair sh _ _ _ =>
    obtain ⟨ha,_,hj,hw,ne,aj,aw⟩ := sh.pair
    refine ⟨ha,sh.gate,fun e => ?_⟩
    obtain rfl := run.chain.same_box ha sh.gate e
    exact sh.mixer.external run hj hw ((aj.pair aw ne sh.tx).elim
      (fun e => e.symm ▸ hj) (fun e => e.symm ▸ hw))

namespace Region
variable (h : Region k a X A B P₀)
include h

theorem mixed (mix : Mixer k j w e) (pj : P₀ j) (ne : e ≠ A.dst) (nb : e ≠ B.dst) : P₀ e := by
  rcases mix with ⟨C,hc,rfl,cj,_⟩|⟨r,hr,pe⟩
  · exact Classical.byContradiction fun no =>
      (h.step _ hc no _ cj pj).elim (fun eq => ne (congrArg Box.dst eq))
        (fun eq => nb (congrArg Box.dst eq))
  exact h.rows _ hr _ (pe.mem_iff.mpr (by simp : j ∈ [j,e,w])) pj _ (pe.mem_iff.mpr (by simp))

theorem count (nd : Y.Nodup) (sub : Y ⊆ k.X) (mem : ∀ l ∈ Y, a l ∈ X) :
    Y.length ≤ (innerNames P₀ k.X).length :=
  nodup_length_le145 _ _ nd (fun _ hl => mem_innerNames.mpr ⟨sub hl,h.mem _ (sub hl) (mem _ hl)⟩)

theorem volume (fr : Fragment τ k a X A B) (run : Runs D s k) :
    6 ≤ (innerNames P₀ k.X).length + (innerRows P₀ k.R).length + (innerGates k P₀ A B).length := by
  obtain ⟨ha,hb,diff⟩ := fr.ends run
  have ia : A.dst ∈ innerGates k P₀ A B :=
    mem_innerGates.mpr ⟨mem_ids.mpr ⟨_,ha,rfl⟩,.inr (.inl rfl)⟩
  have ib : B.dst ∈ innerGates k P₀ A B :=
    mem_innerGates.mpr ⟨mem_ids.mpr ⟨_,hb,rfl⟩,.inr (.inr rfl)⟩
  have two : 2 ≤ (innerGates k P₀ A B).length :=
    nodup_length_le145 [A.dst,B.dst] _ (by simp [diff]) (by simp [ia,ib])
  have extra {j w e} (mix : Mixer k j w e) (pj : P₀ j) (ne : e ≠ A.dst) (be : B.reads e) :
      3 ≤ (innerRows P₀ k.R).length + (innerGates k P₀ A B).length := by
    have nb : e ≠ B.dst := fun eq => run.chain.no_loop hb (eq ▸ be)
    have pe := h.mixed mix pj ne nb
    rcases mix with ⟨C,hc,rfl,_⟩|⟨r,hr,eq⟩
    · have ic : C.dst ∈ innerGates k P₀ A B :=
        mem_innerGates.mpr ⟨mem_ids.mpr ⟨_,hc,rfl⟩,.inl pe⟩
      have three : 3 ≤ (innerGates k P₀ A B).length :=
        nodup_length_le145 [C.dst,A.dst,B.dst] _ (by simp [ne,nb,diff]) (by simp [ia,ib,ic])
      omega
    have := List.length_pos_of_mem (mem_innerRows.mpr ⟨hr,_,eq.mem_iff.mpr (by simp),pe⟩)
    omega
  cases fr with
  | four pf =>
    have four := h.count pf.nd (by simp [pf.mem₁,pf.mem₂,pf.mem₃,pf.mem₄]) (by simp)
    simp only [List.length_cons,List.length_nil] at four
    omega
  | @selector u j w c e A B sel =>
    have nd : [j,w,c].Nodup := by simp [sel.qi,sel.qj,sel.ij]
    have three := h.count nd (by simp [sel.input,sel.left,sel.right]) (by simp)
    have ne : e ≠ A.dst := fun eq => run.chain.no_loop ha (eq ▸ sel.control)
    have := extra sel.mixer (h.mem _ sel.input (by simp)) ne sel.test
    simp only [List.length_cons,List.length_nil] at three
    omega
  | @pair u j w c e l A B sh ne _ _ =>
    obtain ⟨_,_,hj,hw,neq,_⟩ := sh.pair
    have nd : [j,w,c].Nodup := by simp [neq,sh.qj,sh.ij]
    have three := h.count nd (by simp [hj,hw,sh.right]) (by simp)
    have := extra sh.mixer (h.mem _ hj (by simp)) ne sh.tx
    simp only [List.length_cons,List.length_nil] at three
    omega

end Region

/-! ## The live program beyond the two outputs of a fragment -/

structure PairExterior (σ τ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (p : Nat) (b : Bool) (k : Net) (f : Wiring) (X W : List Nat)
    (A B : Box) (P : Nat → Prop) (G : Program) : Prop
    extends PairFlow σ τ n a q i g p b k f where
  piece : Fragment τ k a X A B
  region : Region k a X A B P
  fiveSigns : FiveSigns σ τ X W (a q) (a i) (!(xor (σ.sign (a q)) b))
  outer : Chain (A.dst :: B.dst :: g.dst :: n.U) G n.o
  used : Live G n.o
  subG : G ⊆ n.G.erase g
  wire : ∀ l ∈ refs G n.o, outerWire (n.G.erase g) n.o f P l

theorem PairFlow.exterior (h : PairFlow σ τ n a q i g p b k f) :
    ∃ X W A B P G, PairExterior σ τ n a q i g p b k f X W A B P G := by
  obtain ⟨X,A,B,fr⟩ := h.fragment
  obtain ⟨P,rg⟩ := fr.outputs h.eq
  obtain ⟨W,five⟩ := h.signs_five fr
  obtain ⟨ha,hb,ne⟩ := fr.ends h.eq.fit.run
  obtain ⟨C,hc,im⟩ := h.lift ha
  obtain ⟨M,hm,img⟩ := h.lift hb
  have ca := (Box.of_image im).2.2.1
  have mb := (Box.of_image img).2.2.1
  have cm : C ≠ M := fun eq => ne (ca.symm.trans ((congrArg Box.dst eq).trans mb))
  have mem := (List.mem_erase_of_ne cm).mpr hc
  have ch := (h.chain.cut_gate hm).cut_gate mem
  rw [ca,mb] at ch
  obtain ⟨G,L,hp,cg,live⟩ := ch.live_part
  have sub : G ⊆ n.G.erase g := fun _ hi => List.mem_of_mem_erase (List.mem_of_mem_erase
    (hp.mem_iff.mpr (List.mem_append_right _ hi)))
  have bd := h.boundary rg
  refine ⟨X,W,A,B,P,G,h,fr,rg,five,cg,live,sub,cg.exterior live bd.out ?_⟩
  intro N hn ho
  refine bd.next _ (h.sub (sub hn)) ho ?_
  intro hit
  apply cg.sep _ (mem_ids.mpr ⟨_,hn,rfl⟩)
  simp at hit ⊢
  grind

variable {P₀ : Nat → Prop}
namespace PairExterior
variable (h : PairExterior σ τ n a q i g p b k f X W A B P₀ G)
include h

theorem ends : A ∈ k.G ∧ B ∈ k.G ∧ A.dst ≠ B.dst := h.piece.ends h.eq.opt.run

theorem outside (he : e ∈ refs G n.o) (ej : f e = some j) : ¬P₀ j :=
  (h.wire _ he).2 _ ej

theorem clear (hm : g.dst ∈ refs G n.o) (pj : P₀ j) :
    ¬Continuation g (n.G.erase g) f j := by
  rintro ⟨C,hc,cg,cj⟩
  have sole := sole_of_count (h.sub hc) cg h.single
  obtain ⟨M,hM,mg⟩ := (of_ref hm).resolve_left sole.out
  obtain rfl := sole.only _ (h.sub (h.subG hM)) mg
  exact h.outside (h.used _ hM) cj pj

theorem marked_end (hc : C ∈ k.G) : f C.dst = some C.dst ∧ C.dst ∈ ids n.G := by
  obtain ⟨M,hm,im⟩ := h.lift hc
  have eq := (Box.of_image im).2.2.1
  rw [← eq]
  exact ⟨h.destination hm im,mem_ids.mpr ⟨_,h.sub hm,rfl⟩⟩

omit h in
private theorem rewrite_sub (f : Wiring) (G : Program) : (ids (rewrite f G)).Sublist (ids G) := by
  induction G with
  | nil => exact .slnil
  | cons C G ih =>
    cases im : C.image f with
    | none => simpa [ids,rewrite,im] using ih.cons C.dst
    | some M => simpa [ids,rewrite,im,(Box.of_image im).2.2.1] using ih.cons_cons M.dst

theorem short : (rewrite f G).length + (innerGates k P₀ A B).length ≤ k.G.length := by
  have nd : (ids (rewrite f G) ++ innerGates k P₀ A B).Nodup := by
    refine List.nodup_append.mpr ⟨(rewrite_sub f G).nodup h.outer.nd,
      (List.filter_sublist).nodup h.eq.opt.run.chain.nd,?_⟩
    rintro l hl l' hl' rfl
    have old := mem_ids_rewrite hl
    rcases (mem_innerGates.mp hl').2 with pl|rfl|rfl
    · obtain ⟨C,hc,rfl⟩ := mem_ids.mp hl
      obtain ⟨M,hm,im⟩ := List.mem_filterMap.mp hc
      rw [← (Box.of_image im).2.2.1] at pl
      exact h.outside (h.used _ hm) (h.destination (h.subG hm) im) pl
    · exact h.outer.sep List.mem_cons_self old
    exact h.outer.sep (by simp) old
  have sub : ids (rewrite f G) ++ innerGates k P₀ A B ⊆ ids k.G := by
    intro l hl
    rcases List.mem_append.mp hl with hi|hi
    · obtain ⟨C,hc,rfl⟩ := mem_ids.mp hi
      obtain ⟨M,hm,im⟩ := List.mem_filterMap.mp hc
      exact mem_ids.mpr ⟨C,h.gates.mem_iff.mpr (List.mem_filterMap.mpr ⟨_,h.subG hm,im⟩),rfl⟩
    exact (mem_innerGates.mp hi).1
  simpa [ids] using nodup_length_le145 _ _ nd (fun _ => @sub _)

theorem fee :
    (rewrite f G).length + (ports (A.dst :: B.dst :: g.dst :: n.U) G n.o).length =
      G.length + ((ports (A.dst :: B.dst :: g.dst :: n.U) G n.o).filterMap f).length := by
  have zero : G.countP (blocked f) = 0 := by
    refine List.countP_eq_zero.mpr ?_
    intro M hm
    simp [blocked,h.kept _ (h.subG hm)]
  have empty : (ids G).filter (fun i => (f i).isNone) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨hi,he⟩ := List.mem_filter.mp hl
    obtain ⟨M,hm,rfl⟩ := mem_ids.mp hi
    exact h.kept _ (h.subG hm) (by simpa using he)
  have pay := h.outer.fee h.used (f := f) (fun _ hc => h.action _ (h.subG hc)) (by simp [h.out])
  simpa [bonus,zero,extra,empty,excess] using pay

theorem agree (hx : σ.Dom x) (hy : σ.Dom y) (hd : x (a q) = y (a q))
    (same : ∀ l ∈ σ.Re, l ∉ X → x l = y l)
    (hg : g.dst ∈ refs G n.o → n.v x g.dst = n.v y g.dst)
    (ha : A.dst ∈ refs G n.o → n.v x A.dst = n.v y A.dst)
    (hb : B.dst ∈ refs G n.o → n.v x B.dst = n.v y B.dst) : target σ x = target σ y := by
  apply h.fit.run.result.agree hx hy
  refine h.outer.on_ports.observe (fun _ => False) ?_ ?_ id
  · intro l hl _
    obtain ⟨ref,mem⟩ := mem_ports.mp hl
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ha ref
    rcases List.mem_cons.mp mem with rfl|mem
    · exact hb ref
    rcases List.mem_cons.mp mem with rfl|mem
    · exact hg ref
    exact h.equal_at h.region hx hy hd same mem (h.wire _ ref)
  intro C hc _ ih
  obtain ⟨_,tab⟩ := Box.table (h.fit.run.sound _ (h.sub (h.subG hc)))
  exact tab.agree hx hy (by rw [ih _ (.inl rfl) id,ih _ (.inr rfl) id])

end PairExterior

end KnuthNet
