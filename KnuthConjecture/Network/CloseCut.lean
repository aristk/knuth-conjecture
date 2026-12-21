import KnuthConjecture.Network.CloseExact

set_option autoImplicit false

/-! # Restriction at an external AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n m : Net} {r : Row} {q i j p : Nat} {b : Bool}
    {f : Wiring} {g A : Box} {u e : Nat} {G : Program} {o : Nat} {U : List Nat} {s₁ : Row}
    {α : Int} {η : State145}

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem shut :
    Fixed (fun x => σ.Dom x ∧ signBit σ x (a i) ≠ signBit σ x (a j)) (n.port g.dst) := by
  obtain ⟨τ,b,block,cmp⟩ := h.comparison
  apply block.restrict
  rintro x ⟨hx,ne⟩
  apply (cut_dom11 h.fit.inst (boolLinear_pair114 (a i) (a j)) h.pivot h.odd (!b) x).mpr
  refine ⟨hx,Bool.eq_not_of_ne fun eq => ne ?_⟩
  rcases cmp with cmp|cmp
  · exact cmp.equal ((cmp.dom x).mpr ⟨hx,eq⟩)
  exact (cmp.equal ((cmp.dom x).mpr ⟨hx,by simpa only [xor11,Bool.xor_comm] using eq⟩)).symm

theorem repeated_leaf (andI : AndInput n i) :
    ∃ η A u b, RepeatedAnd σ η n a i A u b := by
  obtain ⟨A,ha,hc,ai⟩ := andI
  have he := n.degree (List.mem_append_left _ h.left)
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,h.exit.row,h.ir⟩)
  have := List.count_pos_iff.mpr (ai.refs ha n.o)
  have := h.degrees h.left
  obtain ⟨_,_,_,rep⟩ := h.repeated h.left (by omega) ha hc ai
  exact ⟨_,_,_,_,rep⟩

theorem outside_leaf (rep : RepeatedAnd σ η n a i A u b) :
    i ∉ (n.R.erase r).flatten := by
  have he := n.degree (List.mem_append_left _ h.left)
  rw [(List.perm_cons_erase h.exit.row).flatten.count_eq,List.flatten_cons,List.count_append] at he
  have := List.count_pos_iff.mpr h.ir
  have := List.count_pos_iff.mpr (rep.arg.refs rep.gate n.o)
  have := rep.twice
  exact List.count_eq_zero.mp (by omega)

theorem erased_row (rep : RepeatedAnd σ η n a i A u b) (tr : InputTrace η.Dom (target η) n m [i] f) :
    m.R.Perm (n.R.erase r) ∧ f q = some j ∧
      ∀ l ∈ n.U, l ≠ i → l ≠ q → f l = some l := by
  obtain ⟨F,red,ef⟩ := tr.reduction
  have fj : F j = j := by
    have := tr.identity j (by rw [tr.inputs];exact mem_omit.mpr ⟨h.right,by simp [Ne.symm h.ne]⟩)
    exact Option.some.inj ((ef j (List.mem_append_left _ h.right)
      (by simp [Ne.symm h.ne])).symm.trans this)
  have short : (omitNames [i] r).Perm [q,j] := by
    have ni := h.fit.run.lin.sep h.left h.exit.aux
    simpa [omitNames,Ne.symm ni,Ne.symm h.ne] using
      h.row.filter (fun t => decide (t ∉ [i]))
  have len : (omitNames [i] r).length = 2 := short.length_eq
  have eq : F q = j :=
    (red.collapsed _ (List.mem_map_of_mem h.exit.row) len _ (short.mem_iff.mpr (by simp))
      _ (short.mem_iff.mpr (by simp))).trans fj
  have old (s) (hs : s ∈ n.R.erase r) : omitNames [i] s = s := by
    apply List.filter_eq_self.mpr
    intro l hl
    have ne : l ≠ i := fun e => h.outside_leaf rep (List.mem_flatten.mpr ⟨_,hs,e ▸ hl⟩)
    simp [ne]
  have keep (l) (lq : l ≠ q) : F l = l := by
    by_cases lj : l = j
    · exact lj.symm ▸ fj
    apply red.closed (fun v => v = l) _ l rfl
    intro s hs hl v hv hv' w _
    obtain ⟨R,hr,rfl⟩ := List.mem_map.mp hs
    rcases List.mem_cons.mp ((List.perm_cons_erase h.exit.row).mem_iff.mp hr) with rfl|hs
    · have := short.mem_iff.mp hv
      simp [hv',lq,lj] at this
    rw [old R hs] at hl
    have := h.fit.run.wide _ (List.mem_of_mem_erase hs)
    omega
  refine ⟨?_,(ef q (List.mem_append_right _ h.exit.aux)
    (by simp [Ne.symm (h.fit.run.lin.sep h.left h.exit.aux)])).trans (congrArg some eq),
    fun l hl ni nq => (ef l hl (by simp [ni])).trans (congrArg some (keep l nq))⟩
  have perm := ((List.perm_cons_erase h.exit.row).map (omitNames [i])).filter (fun s => decide (3 ≤ s.length))
  refine red.shape.trans (((perm.map (fun s => s.map F))).trans ?_)
  rw [List.map_cons,List.filter_cons_of_neg (by simp [len]),List.map_congr_left old,
    show (n.R.erase r).map (fun a => a) = n.R.erase r from List.map_id _,List.filter_eq_self.mpr
      (fun s hs => decide_eq_true (h.fit.run.wide _ (List.mem_of_mem_erase hs)))]
  have he (s) (hs : s ∈ n.R.erase r) : s.map F = s := by
    have he (l) (hl : l ∈ s) : F l = id l := keep l (fun e => h.exit.outside
      (List.mem_flatten.mpr ⟨_,hs,e ▸ hl⟩))
    rw [List.map_congr_left he,List.map_id]
  rw [List.map_congr_left he,show (n.R.erase r).map (fun a => a) = n.R.erase r from List.map_id _]

end ClosePair

/-! ## The private operand survives a disjoint primary restriction -/

theorem Chain.keep_refs (h : Chain U G o) (ha : Action f G) (ho : f o = some u)
    (inv : ∀ i ∈ U, f i = some e → i = e)
    (stay : ∀ A ∈ G, A.reads e → A.image f ≠ none) :
    (refs (rewrite f G) u).count e ≤ (refs G o).count e := by
  induction G generalizing U with
  | nil =>
    by_cases eq : u = e
    · subst u; simp [rewrite,refs,inv _ h ho]
    simp [rewrite,refs,eq]
  | cons A G ih =>
    have step := ha.head
    have now : f A.dst = some e → A.dst = e := by
      intro hd
      cases ea : f A.a <;> cases eb : f A.b <;>
        simp only [Box.step,ea,eb,hd,Option.some.injEq,reduceCtorEq,or_false] at step
      · exact (stay A List.mem_cons_self (.inr (inv _ h.2.1 (eb.trans (congrArg some step.symm))).symm)
          (by simp [Box.image,ea])).elim
      · exact (stay A List.mem_cons_self (.inl (inv _ h.1 (ea.trans (congrArg some step.symm))).symm)
          (by simp [Box.image,ea,eb])).elim
      exact step.symm
    have tail := ih h.2.2.2 ha.tail (by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact now
      exact inv i hi) (fun _ hm => stay _ (List.mem_cons_of_mem _ hm))
    rw [rewrite,List.filterMap_cons]
    cases he : A.image f with
    | none => simp only [refs,List.count_cons];unfold rewrite at tail;omega
    | some B =>
      obtain ⟨ea,eb,_⟩ := Box.of_image he
      have a : B.a = e → A.a = e := fun eq => inv _ h.1 (ea.trans (congrArg some eq))
      have b : B.b = e → A.b = e := fun eq => inv _ h.2.1 (eb.trans (congrArg some eq))
      simp only [refs,List.count_cons,beq_iff_eq]
      unfold rewrite at tail
      grind

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem retained (rep : RepeatedAnd σ η n a i A u b)
    (tr : InputTrace η.Dom (target η) n m [i] f) :
    ∃ B ∈ m.G, B.conj = true ∧ B.reads j ∧ B.reads e ∧ B.dst = g.dst ∧
      (refs m.G m.o).count e = 1 ∧ e ∈ m.U := by
  obtain ⟨_,fq,same⟩ := h.erased_row rep tr
  have he := h.other.mem h.first.left h.first.right
  have fe := same _ he h.ie.symm h.apart.symm
  have here : ∃ B, g.image f = some B := by
    rcases Box.inputs h.arg h.other h.apart with ⟨a,b⟩|⟨a,b⟩ <;>
      simp [Box.image,a,b,fq,fe]
  obtain ⟨B,hb⟩ := here
  have pos := List.count_pos_iff.mpr (h.other.refs h.first.gate n.o)
  have := h.once
  have sole := sole_of_count (o := n.o) h.first.gate h.other (by omega)
  have mem : B ∈ m.G := by rw [tr.prog];exact List.mem_filterMap.mpr ⟨_,h.first.gate,hb⟩
  have be := Box.reads.push hb h.other fe
  obtain ⟨_,_,hd,hc⟩ := Box.of_image hb
  refine ⟨_,mem,hc.symm.trans h.first.conj,Box.reads.push hb h.arg fq,be,hd.symm,?_,
    tr.arrives _ he _ fe⟩
  have hm := List.count_pos_iff.mpr (be.refs mem m.o)
  have le : (refs m.G m.o).count e ≤ (refs n.G n.o).count e := by
    rw [tr.prog]
    apply h.fit.run.chain.keep_refs tr.action tr.output
    · intro l hl hh
      by_cases ni : l = i
      · subst l;rw [(tr.marks _ hl).mpr (by simp)] at hh;contradiction
      by_cases nq : l = q
      · subst l;exact (h.je (Option.some.inj (fq.symm.trans hh))).elim
      exact Option.some.inj ((same _ hl ni nq).symm.trans hh)
    intro C hc ce
    rw [sole.only _ hc ce,hb]
    simp
  omega

end ClosePair

end KnuthNet
