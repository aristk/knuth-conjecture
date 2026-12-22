import KnuthConjecture.Network.PairWords

set_option autoImplicit false

/-! # The binary substitution saves ten units of price -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n k : Net} {v : Values} {x y : Bits}
    {X P T : List Nat} {q i j p : Nat} {b : Bool} {f : Wiring} {g A B : Box} {u w c e : Nat}
    {W : List Nat} {G : Program} {D : Domain} {S₁ S₂ : Sig} {P₀ : Nat → Prop}

open scoped Classical

/-- At each of the three cut outputs send either a constant or the new common input. -/
noncomputable def tieOutputs (D : Domain) (v : Values) (f : Wiring) (i j u t : Nat) : Wiring :=
  fun l => if l ∈ [i,j,u] then if Fixed D (wire v l) then none else some t else f l

namespace tieOutputs

theorem bit (dep : ∀ x, D x → ∀ y, D y → S₁ x = S₁ y → S₂ x = S₂ y)
    (vary : ¬Fixed D S₂) : Same D S₂ S₁ := by
  refine Same.of_diff fun x hx y hy => ?_
  by_cases eq : S₁ x = S₁ y
  · simp [eq,dep _ hx _ hy eq]
  have ne : S₂ x ≠ S₂ y := by
    intro same
    apply vary
    refine ⟨S₂ y,fun z hz => ?_⟩
    by_cases e : S₁ z = S₁ y
    · exact dep _ hz _ hy e
    have two : ∀ a b c : Bool, a ≠ b → c ≠ b → c = a := by decide
    exact (dep _ hz _ hx (two _ _ _ eq e)).trans same
  have xor_ne : ∀ a b : Bool, a ≠ b → xor a b = true := by decide
  rw [xor_ne _ _ ne,xor_ne _ _ eq]

theorem link (mem : e ∈ [i,j,u]) (dep : ∀ x, D x → ∀ y, D y → v x w = v y w → v x e = v y e) :
    Same D (wire v e) (signal v (tieOutputs D v f i j u w e)) := by
  rw [tieOutputs,ite_eq_left mem]
  split
  next fix => exact fix.same (Fixed.const D false)
  next vary => exact bit dep vary

private theorem leftover (f f' : Wiring) (u : Nat) (T : List Nat)
    (only : ∀ l, f l = none → f' l ≠ none → l = u) :
    (T.filterMap f').length ≤ (T.filterMap f).length +
      if f' u = none then 0 else T.count u := by
  induction T with
  | nil => simp
  | cons l T ih =>
    by_cases eq : l = u
    · subst l
      cases hu : f' u <;> cases hf : f u <;> simp [hu,hf] at ih ⊢ <;> omega
    cases hl : f l <;> cases ht : f' l <;> simp [eq,hl,ht] <;>
      first | omega | exact (eq (only _ hl (by simp [ht]))).elim

theorem short (ha : i ∈ T) (hb : j ∈ T) (ne : i ≠ j) (one : T.count u ≤ 1)
    (fi : f i = some i) (fj : f j = some j)
    (common : Fixed D (wire v i) ∨ Fixed D (wire v j))
    (extra : u ∈ T → Fixed D (wire v u) ∨ Fixed D (wire v i) ∧ Fixed D (wire v j))
    (w : Nat) : (T.filterMap (tieOutputs D v f i j u w)).length + 1 ≤ (T.filterMap f).length := by
  let f' := tieOutputs D v f i j u w
  have only (l) (hl : f l = none) (hl' : f' l ≠ none) : l = u := by
    by_cases mem : l ∈ [i,j,u]
    · simp at mem;grind
    exact (hl' (by simp [f',tieOutputs,mem,hl])).elim
  have ei : Fixed D (wire v i) → f' i = none := fun h => by simp [f',tieOutputs,h]
  have ej : Fixed D (wire v j) → f' j = none := fun h => by simp [f',tieOutputs,h]
  have eu : Fixed D (wire v u) → f' u = none := fun h => by simp [f',tieOutputs,h]
  have hb' := (List.mem_erase_of_ne ne.symm).mpr hb
  have perm := (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons _)
  let L := (T.erase i).erase j
  have sub : L.Sublist T := List.erase_sublist.trans List.erase_sublist
  have pay := leftover f f' u L only
  have count := Nat.le_trans (sub.count_le u) one
  have credit : L.count u = 0 ∨ f' u = none ∨ f' i = none ∧ f' j = none := by
    by_cases hu : u ∈ L
    · exact .inr ((extra (sub.subset hu)).imp eu (fun hm => ⟨ei hm.1,ej hm.2⟩))
    exact .inl (List.count_eq_zero_of_not_mem hu)
  have fixed := common.imp ei ej
  change (T.filterMap f').length + 1 ≤ _
  rw [(perm.filterMap f').length_eq,(perm.filterMap f).length_eq]
  change ((i::j::L).filterMap f').length + 1 ≤ ((i::j::L).filterMap f).length
  cases hi : f' i <;> cases hj : f' j <;> simp [hi,hj,fi,fj] at fixed credit ⊢ <;> grind

end tieOutputs

/-! ## The three cut outputs under the binary substitution -/

namespace PairExterior
variable (h : PairExterior σ τ n a q i g p b k f X W A B P₀ G)
include h

theorem once : (refs G n.o).count g.dst ≤ 1 := by
  by_cases hm : g.dst ∈ refs G n.o
  · have ne : g.dst ≠ n.o := by
      intro eq
      have := h.marked
      rw [eq,h.out] at this
      contradiction
    obtain ⟨C,hc,cg⟩ := (of_ref hm).resolve_left ne
    have sole := sole_of_count (h.sub (h.subG hc)) cg h.single
    have s : Sole G n.o g.dst C := ⟨ne,fun _ e => sole.only _ (h.sub (h.subG e))⟩
    exact s.bound h.outer hc (h.opt.different (nonconstant h.inst (by have := h.big;omega))
      _ (h.sub (h.subG hc)))
  simp [List.count_eq_zero_of_not_mem hm]

theorem present (he : e ∈ [A.dst,B.dst,g.dst]) : e ∈ n.U ++ ids n.G := by
  apply List.mem_append_right
  simp at he
  rcases he with rfl|rfl|rfl
  · exact (h.marked_end h.ends.1).2
  · exact (h.marked_end h.ends.2.1).2
  exact mem_ids.mpr ⟨_,h.gate,rfl⟩

variable {χ : Bits → Bits} (plan : PairChoice σ n a q i g b X A B G P)
    (test : FiveSample σ ρ (a q::X) W (!(xor (σ.sign (a q)) b)) P c χ)
include plan test

omit h in
theorem test_face (x) (hx : ρ.Dom x) : otherFace σ n a q b (χ x) := by
  apply Setting.on_face (test.point _ hx)
  intro two
  split
  · exact plan.active two
  simp

theorem depends (he : e ∈ [A.dst,B.dst,g.dst]) (hx : ρ.Dom x) (hy : ρ.Dom y)
    (eq : x c = y c) : n.v (χ x) e = n.v (χ y) e := by
  have px := test.point _ hx
  rw [eq] at px
  obtain ⟨hg,ha,hb⟩ := h.stable px (test.point _ hy) (by
    intro two;split
    · exact plan.active two
    simp)
  simp at he
  rcases he with rfl|rfl|rfl <;> assumption

theorem stops (he : e ∈ [A.dst,B.dst,g.dst])
    (common : CommonBit σ (a q) b X P (n.port e)) : Fixed ρ.Dom (n.port e ∘ χ) := by
  refine Fixed.of_eq fun x hx y hy => ?_
  by_cases eq : x c = y c
  · exact h.depends plan test he hx hy eq
  have px := test.point _ hx
  have py := test.point _ hy
  cases a : x c <;> cases b : y c <;> simp [a,b] at eq px py
  · exact common px py
  exact (common py px).symm

theorem constants (keep : ∀ l ∈ n.U ++ ids n.G, KnuthNet.wire v l = n.port l ∘ χ) :
    (Fixed ρ.Dom (KnuthNet.wire v A.dst) ∨ Fixed ρ.Dom (KnuthNet.wire v B.dst)) ∧
    (g.dst ∈ refs G n.o → Fixed ρ.Dom (KnuthNet.wire v g.dst) ∨
      Fixed ρ.Dom (KnuthNet.wire v A.dst) ∧ Fixed ρ.Dom (KnuthNet.wire v B.dst)) := by
  rw [keep _ (h.present (by simp : A.dst ∈ _)),keep _ (h.present (by simp : B.dst ∈ _)),
    keep _ (h.present (by simp : g.dst ∈ _))]
  have sa := h.stops plan test (by simp : A.dst ∈ _)
  have sb := h.stops plan test (by simp : B.dst ∈ _)
  refine ⟨plan.common.imp sa sb,fun seen => ?_⟩
  rcases plan.extra seen with ⟨nq,ni⟩|⟨ca,cb⟩
  · left
    apply h.stops plan test (by simp)
    intro x y hx hy
    exact h.first_equal hx.1 hy.1 ((hx.active (by simp)).trans (hy.active nq).symm)
      (hx.same hy h.fiveSigns.member (by simp [ni]))
  exact .inr ⟨sa ca,sb cb⟩

/-! ## Reconnect the live gates to the outer rows and the new bit -/

variable (keep : ∀ l ∈ n.U ++ ids n.G, KnuthNet.wire v l = n.port l ∘ χ)
    (fresh : KnuthNet.wire v u = coord c)
include keep fresh

theorem ties :
    ∃ Q, Routes ρ.Dom v v (ports (A.dst :: B.dst :: g.dst :: n.U) G n.o) Q ∧
      (∀ j ∈ Q, j ∈ u :: outerNames P₀ k.U) ∧
      Q.length + 1 ≤ ((ports (A.dst :: B.dst :: g.dst :: n.U) G n.o).filterMap f).length := by
  let T := ports (A.dst :: B.dst :: g.dst :: n.U) G n.o
  let f' := tieOutputs ρ.Dom v f A.dst B.dst g.dst u
  have old {l} (hl : l ∈ T) (off : l ∉ [A.dst,B.dst,g.dst]) :
      l ∈ n.U ∧ l ∈ refs (n.G.erase g) n.o := by
    obtain ⟨ref,mem⟩ := mem_ports.mp hl
    have hu : l ∈ [A.dst,B.dst,g.dst] ++ n.U := mem
    exact ⟨(List.mem_append.mp hu).resolve_left off,(h.wire _ ref).1⟩
  have routes : Routes ρ.Dom v v T (T.filterMap f') := by
    refine ⟨_,rfl,?_⟩
    intro l hl
    by_cases mem : l ∈ [A.dst,B.dst,g.dst]
    · apply tieOutputs.link mem
      intro x hx y hy eq
      have dep := h.depends plan test mem hx hy
      rw [← show KnuthNet.wire v u x = x c from congrFun fresh x,
        ← show KnuthNet.wire v u y = y c from congrFun fresh y] at dep
      exact (congrFun (keep _ (h.present mem)) x).trans
        ((dep eq).trans (congrFun (keep _ (h.present mem)) y).symm)
    obtain ⟨hu,hr⟩ := old hl mem
    rw [keep _ (List.mem_append_left _ hu)]
    unfold f' tieOutputs
    rw [ite_eq_right mem]
    cases eq : f l with
    | none =>
      rcases h.marks hr eq with e|e
      · subst l
        have fixed : Fixed ρ.Dom (coord (a q) ∘ χ) :=
          ⟨!b,fun x hx => (test_face plan test _ hx).2 (h.repeat_of_ref hr)⟩
        exact ((h.prim.same.sample (fun x hx => (test_face plan test x hx).1)).fixed fixed).same
          (Fixed.const _ false)
      exact (mem (by simp [e])).elim
    | some j =>
      obtain ⟨hj,_,same⟩ := h.inlet hu hr eq
      rw [signal,keep _ (List.mem_append_left _ (h.subset hj))]
      exact same.sample (test_face plan test)
  refine ⟨T.filterMap f',routes,?_,?_⟩
  · intro j hj
    obtain ⟨l,hl,eq⟩ := List.mem_filterMap.mp hj
    unfold f' tieOutputs at eq
    split at eq
    next =>
      split at eq
      · contradiction
      exact List.mem_cons.mpr (.inl (Option.some.inj eq).symm)
    next off =>
      obtain ⟨hu,hr⟩ := old hl off
      exact List.mem_cons_of_mem _ (mem_outerNames.mpr
        ⟨(h.inlet hu hr eq).1,h.outside (mem_ports.mp hl).1 eq⟩)
  obtain ⟨common,extra⟩ := h.constants plan test keep
  have one : T.count g.dst ≤ 1 := by
    rw [count_ports (by simp : g.dst ∈ A.dst :: B.dst :: g.dst :: n.U)]
    exact h.once
  exact tieOutputs.short (mem_ports.mpr ⟨plan.first,by simp⟩)
    (mem_ports.mpr ⟨plan.second,by simp⟩) h.ends.2.2 one
    (h.marked_end h.ends.1).1 (h.marked_end h.ends.2.1).1 common
    (fun mem => extra (mem_ports.mp mem).1) _

theorem connected (off : u ∉ n.U ++ ids n.G) :
    ∃ H o, Chain (u :: outerNames P₀ k.U) H o ∧ Sound ρ.Dom v H ∧
      Same ρ.Dom (target ρ) (KnuthNet.wire v o) ∧ H.length + (innerGates k P₀ A B).length + 1 ≤ k.G.length := by
  have sep (j) (hj : j ∈ u :: outerNames P₀ k.U) : j ∉ ids G := by
    intro mem
    obtain ⟨M,hm,rfl⟩ := mem_ids.mp mem
    have old := mem_ids.mpr ⟨_,h.sub (h.subG hm),rfl⟩
    rcases List.mem_cons.mp hj with eq|e
    · exact off (List.mem_append_right _ (eq ▸ old))
    exact h.fit.run.chain.sep (h.subset (mem_outerNames.mp e).1) old
  have sam := h.fit.run.sample χ (fun x hx => (test_face plan test x hx).1) test.target_eq
  have value (l) (hl : l ∈ refs G n.o) : KnuthNet.wire v l = n.port l ∘ χ := by
    apply keep
    have ref := (h.wire _ hl).1
    apply h.fit.run.chain.cover
    rcases of_ref ref with e|⟨M,hm,ml⟩
    · rw [e];exact answer_ref _ _
    exact Box.reads.refs ml (h.sub hm) _
  have ss : Sound ρ.Dom v G := by
    intro C hc
    exact (sam.sound _ (h.sub (h.subG hc))).change
      (fun x _ => congrFun (value _ (Box.reads.refs (.inl rfl) hc _)) x)
      (fun x _ => congrFun (value _ (Box.reads.refs (.inr rfl) hc _)) x)
      (fun x _ => congrFun (value _ (h.used _ hc)) x)
  have same : Same ρ.Dom (target ρ) (KnuthNet.wire v n.o) := by
    rw [value _ (answer_ref _ _)]
    exact sam.result
  have varies : ¬Fixed ρ.Dom (KnuthNet.wire v n.o) :=
    fun fixed => nonconstant test.inst (by have := test.price;have := h.big;omega) (same.fixed fixed)
  obtain ⟨Q,route,arrive,len⟩ := h.ties plan test keep fresh
  obtain ⟨f',o,tr⟩ := h.outer.trace ss varies route arrive sep
  have pay := h.outer.fee h.used tr.action (Option.ne_none_iff_exists'.mpr ⟨_,tr.output⟩)
  rw [tr.input] at pay
  exact ⟨_,_,tr.chain,tr.sound,same.trans tr.result,by have := h.fee;have := h.short;omega⟩

/-! ## Contradiction with the strict network bound -/

theorem replace (off : u ∉ n.U ++ ids n.G) : ∃ m, Fit ρ m ∧ m.price + 6 ≤ k.price := by
  obtain ⟨H,o,ch,ss,ans,len⟩ := h.connected plan test keep fresh off
  let V := outerNames P₀ k.X
  let Y := outerNames P₀ k.Y
  let R := outerRows P₀ k.R
  let m : Net := ⟨u :: V,Y,R,H,o,v⟩
  have outer (l) (hl : l ∈ k.U) : KnuthNet.wire v l = n.port l ∘ χ :=
    keep _ (List.mem_append_left _ (h.subset hl))
  have lin := h.region.linear h.eq.opt.run
  have eq : V ++ Y = outerNames P₀ k.U := outerNames_append
  have lu : Lin (u :: V) Y R [] := by
    refine ⟨List.nodup_cons.mpr ⟨?_,lin.names⟩,fun l hl => List.mem_cons_of_mem u (lin.rows _ hl),
      by simp,lin.square⟩
    change u ∉ V ++ Y
    rw [eq]
    exact fun mem => off (List.mem_append_left _ (h.subset (mem_outerNames.mp mem).1))
  have rows : Holds ρ.Dom v R := by
    have old : Holds ρ.Dom (n.v ∘ χ) R := by
      intro r hr
      obtain ⟨d,hd⟩ := h.holds _ (mem_outerRows.mp hr).1
      exact ⟨d,fun x hx => hd _ (test_face plan test x hx)⟩
    apply old.congr
    intro l hl
    have hl' : l ∈ V ++ Y := lin.rows _ hl
    rw [eq] at hl'
    rw [outer _ (mem_outerNames.mp hl').1]
    exact Same.refl _ _
  have run : Runs ρ.Dom (target ρ) m := by
    rw [← eq] at ch
    exact ⟨lu.program_ports _ _,rows,fun _ hr => h.eq.opt.run.wide _ (mem_outerRows.mp hr).1,
      ch,ss,ans⟩
  have src : Atoms ρ v (u :: V) := by
    intro j hj
    apply atom_iff.mpr
    rcases List.mem_cons.mp hj with e|e
    · subst j
      rw [fresh]
      exact .inr ⟨c,by simp [test.names],Same.refl _ _⟩
    obtain ⟨hj,away⟩ := mem_outerNames.mp e
    have hj' := (h.old hj).1
    have ext : a j ∈ W := by
      rcases h.fiveSigns.split (h.read_real (List.mem_map_of_mem hj')) with mem|mem
      · rcases List.mem_cons.mp mem with eq|hit
        · exact (h.real_ne hj' (h.old hj).2 eq).elim
        exact (away (h.region.mem _ hj hit)).elim
      exact mem
    rw [outer _ (List.mem_append_left _ hj)]
    have same := (h.reads _ hj').2.sample (fun x hx => (test_face plan test x hx).1)
    exact .inr ⟨a j,by rw [test.names];exact List.mem_cons_of_mem _ ext,
      same.trans (Same.of_eq (fun x hx => test.rest x hx _ ext))⟩
  refine ⟨m,⟨inst11_of_inst37 test.inst,run,src⟩,?_⟩
  have pay := run.price
  change m.price + 2 * R.length = (u :: V).length + R.flatten.length + H.length at pay
  simp only [R,V,List.length_cons] at pay
  have := h.eq.opt.run.price
  have := outer_charge h.eq.opt.run P₀
  have := h.region.volume h.piece h.eq.opt.run
  omega

omit keep fresh plan test in
theorem impossible : False := by
  obtain ⟨P,plan⟩ := h.choice
  obtain ⟨ρ,c,χ,test⟩ := h.fiveSigns.sample plan.pattern plan.ne
  obtain ⟨u,bound⟩ := fresh_bound (n.U ++ ids n.G)
  have off : u ∉ n.U ++ ids n.G := fun mem => Nat.lt_irrefl _ (bound _ mem)
  let v : Values := fun x j => if j = u then x c else n.v (χ x) j
  have keep (l) (hl : l ∈ n.U ++ ids n.G) : KnuthNet.wire v l = n.port l ∘ χ := by
    funext x
    simp [KnuthNet.wire,Net.port,v,show l ≠ u from fun eq => off (eq ▸ hl)]
  have fr : KnuthNet.wire v u = coord c := by funext x;simp [KnuthNet.wire,v,coord]
  obtain ⟨m,fit,pay⟩ := h.replace plan test keep fr off
  have := test.strict _ fit
  have := test.price
  have := h.eq.price
  have := h.fiveSigns.price
  omega

end PairExterior

theorem Peak.impossible (h : Peak σ n a) : False := by
  obtain ⟨g,fg⟩ := h.first
  have ne := h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ fg.gate
  obtain ⟨_,_,_,_,_,pr⟩ := h.projection fg (.inl rfl) (.inr rfl) ne
  obtain ⟨_,flow⟩ := pr.flow h
  obtain ⟨_,_,_,_,_,_,ext⟩ := flow.exterior
  exact ext.impossible

/-- The triangle-free equality case in the joint rank induction cannot occur. -/
theorem main_step : MainStep := by
  intro σ n a h
  obtain ⟨_,_,peak⟩ := h.peak
  exact peak.impossible

#print axioms main_step

end KnuthNet
