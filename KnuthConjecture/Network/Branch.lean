import KnuthConjecture.Network.GateConflict

set_option autoImplicit false

/-! # Auxiliary branching at a first AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n : Net} {X Y P Q T Z : List Nat} {R S I J : Rows}
    {r : Row} {q i p : Nat} {t : Sig} {b : Bool} {g : Box} {e : Nat} {U V : List Nat} {K : Rows}

namespace AbsorbGate
variable (h : AbsorbGate σ τ n a q t p b g e)
include h

omit h in
theorem split (hu : q ∈ U) (fix : ∀ i ∈ U, Fixed ρ.Dom (n.port i))
    (route : Routes ρ.Dom n.v n.v (V ++ omitNames U (n.leads g)) Q) :
    ∃ B L : List Nat, Q = B ++ L ∧ Routes ρ.Dom n.v n.v (n.kept g q) L ∧
      ((∀ i ∈ B, Fixed ρ.Dom (n.port i)) → ∀ i ∈ V, Fixed ρ.Dom (n.port i)) := by
  obtain ⟨k,rfl,hk⟩ := route
  rw [List.filterMap_append]
  refine ⟨_,_,rfl,?_,?_⟩
  · have hh : Routes ρ.Dom n.v n.v (n.kept g q) (omitNames U (n.leads g)) := by
      have eq : omitNames U (n.kept g q) = omitNames U (n.leads g) := by
        unfold Net.kept omitNames
        rw [List.filter_filter]
        apply List.filter_congr
        intro i _
        by_cases ne : i = q
        · simp [ne,hu]
        simp [ne]
      rw [← eq]
      exact Routes.filter (fun i _ he => fix i (by simpa using he))
    exact hh.trans ⟨k,rfl,fun _ e => hk _ (List.mem_append_right _ e)⟩
  intro hf i hi
  have hh := hk i (List.mem_append_left _ hi)
  apply hh.fixed
  cases ef : k i with
  | none => exact Fixed.const _ _
  | some l => exact hf l (List.mem_filterMap.mpr ⟨_,hi,ef⟩)

theorem paid (hs : Measured σ ρ n.v n.X Y R P T Z S Q 1 1) (sub : Y ⊆ n.Y)
    (hu : q ∈ U) (fix : ∀ i ∈ U, Fixed ρ.Dom (n.port i))
    (route : Routes ρ.Dom n.v n.v (V ++ omitNames U (n.leads g)) Q)
    (inside : ∀ x, ρ.Dom x → τ.Dom x)
    (hx : X ⊆ n.X) (nd : X.Nodup) (len : 3 ≤ X.length)
    (hf : ∀ i ∈ X, Fixed ρ.Dom (n.port i)) (sum : Same σ.Dom (n.port q) (par n.v X))
    (fee : cost n.X Y R P + (if e ∈ n.U then 1 else 0) ≤ n.linearCost)
    (pay : (∀ i ∈ V, Fixed ρ.Dom (n.port i)) → e ∈ n.P → Solvent Y R P ∧
      ∃ i ∈ n.U, (i ∈ n.X ∨ i ∈ R.flatten) ∧
        ∀ z, Shift ρ z → Steady σ n z i → Steady σ n z e) : False := by
  obtain ⟨B,L,rfl,hl,back⟩ := split hu fix route
  obtain ⟨lin,le⟩ := hs.move.lin.fewer_ports (List.sublist_append_right _ L)
  have mv : Move ρ.Dom n.v n.X n.Y n.R (n.kept g q) T Z S L :=
    ⟨lin,hs.move.holds,hs.move.inputs,fun i hi => sub (hs.move.names i hi),hl⟩
  obtain ⟨i,hi,_,_⟩ := third_of_large nd len 0 0
  have frozen := ((h.reads _ (hx hi)).2.symm.restrict hs.sub.dom).fixed (hf _ hi)
  have := List.count_pos_iff.mpr h.used
  have reserve : (cost n.X Y R P : Int) + (refs (n.G.erase g) n.o).count g.dst ≤ n.reserve g := by
    rw [h.reserve]
    split <;> split at fee <;> first | contradiction | omega
  have hh : Absorption σ τ ρ n a q t p b g e T Z S L :=
    ⟨h,inside,⟨_,h.read_real (List.mem_map_of_mem (hx hi)),frozen⟩,mv,hs.toll.mono (by omega)⟩
  obtain ⟨W,hm⟩ := hh.multi hx nd len hf (fun _ hz _ => hh.parity hx sum hz)
  have := hs.toll.price
  have eq := hm.tight
  unfold Net.remaining at eq
  exact hh.impossible hm (by omega) hs.move.lin (by omega)
    (hs.bound (by omega) hm.clean.noAux) (fun f => pay (back f))

end AbsorbGate

/-! ## Simultaneous assignment on a cycle with an absorbed gate -/

namespace CycleBlock
variable (h : CycleBlock σ n a q I J)
include h

theorem assign (side : AbsorbGate σ τ n a q t p b g e)
    (hu : q ∈ U) (hy : Y ⊆ n.Y) (hk : (I ++ K) ⊆ n.R)
    (hl : Lin n.X Y (I ++ K) (V ++ q :: n.leads g))
    (hm : Minor Y I K U Z) (hb : (boundary Z I).length = 1)
    (he : (places n.X I).length ≤ excess ((I ++ K).flatten ++ (V ++ q :: n.leads g)) U 2)
    (hx : ∀ i ∈ places n.X I, 2 ≤ ((I ++ K).flatten ++ (V ++ q :: n.leads g)).count i)
    (fee : cost n.X Y (I ++ K) (V ++ q :: n.leads g) +
      (if e ∈ n.U then 1 else 0) ≤ n.linearCost)
    (pay : ∀ ρ, Sub σ ρ → (∀ i ∈ U, Fixed ρ.Dom (n.port i)) →
      (∀ i ∈ V, Fixed ρ.Dom (n.port i)) → e ∈ n.P → Solvent Y (I ++ K) (V ++ q :: n.leads g) ∧
        ∃ i ∈ n.U, (i ∈ n.X ∨ i ∈ (I ++ K).flatten) ∧
          ∀ z, Shift ρ z → Steady σ n z i → Steady σ n z e) : False := by
  obtain ⟨len,sum⟩ := h.support
  obtain ⟨nd,η,hs,hη,plan,fix⟩ := h.prescribed (side.face.sub.dom _ (base τ))
  have iso : Isolates Y I q := fun _ hz => h.rows.iso _ (hz.mono (fun _ e => hy e))
  have clean : privateInputs n.X (I ++ K) (V ++ q :: n.leads g) I.flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hr,hi,deg⟩ := privateInputs.mem.mp hi
    have := hx _ (places.mem.mpr ⟨hr,hi⟩)
    omega
  obtain ⟨ρ,T,D,S,Q,sub,meas,hu',route⟩ :=
    plan.apply (.inl fix) hl (h.fit.run.holds.subset hk) h.fit.atoms iso hm hu
      (e := (I.length : Int) - (places n.X I).length) (by rw [clean,List.length_nil];omega)
  have inside (x) (hx : ρ.Dom x) : τ.Dom x := by
    have hh := (side.value.symm.trans sum).restrict hs.dom
    have fixed := hh.fixed (Fixed.parity fix)
    exact (side.face.dom _).mpr ⟨meas.sub.dom _ hx,
      (fixed.eq (sub.dom _ hx) hη).trans (((side.face.dom _).mp (base τ)).2)⟩
  have eq : (V ++ q :: n.leads g).filter (fun i => !U.contains i) =
      omitNames U V ++ omitNames U (n.leads g) := by simp [omitNames,hu]
  rw [eq] at route
  apply side.paid (meas.mono (by omega) (by omega)) hy hu hu' route inside
    (fun _ e => (places.mem.mp e).2) nd len (fun _ e => (fix _ e).restrict sub.dom) sum fee
  intro hv
  apply pay ρ meas.sub hu'
  intro i hi
  by_cases mem : i ∈ U
  · exact hu' _ mem
  exact hv _ (mem_omit.mpr ⟨hi,mem⟩)

theorem load (hm : Minor n.Y I J U Z) (hu : q ∈ U)
    (he : ∀ i ∈ U, n.d i ≤ P.count i) : (places n.X I).length ≤ excess P U 2 := by
  obtain ⟨hb,_,hc⟩ := h.precise hm hu
  rw [blockCost,h.none,List.length_nil] at hc
  have : excess n.L U 2 ≤ excess P U 2 := excess_mono he
  omega

/-! ## A spare port on the second operand of a blocked AND -/

theorem unused_port (side : AbsorbGate σ τ n a q t p b g e)
    (hy : e ∈ n.Y → 3 ≤ n.d e)
    (small : e ∈ I.flatten → 4 ≤ n.d e) : False := by
  obtain ⟨U,Z,hm,hu⟩ := h.minor
  have out : e ∉ U := by
    intro he
    have := h.internal hm hu he side.ne
    have := small (hm.2.2.1 e he)
    omega
  let L := q :: n.leads g
  let R := I ++ J
  have perm := h.rows.perm
  have hl : Lin n.X n.Y R L := by
    have old := ((Simplifies.refl h.fit.run.lin h.fit.run.holds).perm perm).lin
    refine ⟨old.names,old.rows,?_,old.square⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_append_right _ side.aux
    exact (mem_ports.mp hi).2
  have eq (i) (ne : i ≠ e) : (R.flatten ++ L).count i = n.d i := by
    change _ = (n.R.flatten ++ n.P).count i
    rw [List.count_append,List.count_append,perm.flatten.count_eq,side.ports_eq.count_eq]
    by_cases he : e ∈ n.U <;> simp [R,L,he,ne.symm,List.count_cons]
  have paid : Solvent n.Y R L := by
    intro i hi
    by_cases ne : i = e
    · subst i
      have := hy hi
      have ee : e ∈ n.U := List.mem_append_right _ hi
      unfold Net.d Net.L at this
      rw [List.count_append,perm.flatten.count_eq,side.ports_eq.count_eq] at this
      simp only [L,R,List.count_append,ite_eq_left ee,List.count_cons,beq_self_eq_true,ite_true,
        List.count_nil] at this ⊢
      omega
    rw [eq _ ne]
    exact h.basic.normal.paid _ hi
  have fee := hl.formula paid
  have before := h.fit.run.lin.formula h.basic.normal.paid
  rw [perm.flatten.length_eq,perm.length_eq,side.ports_eq.length_eq] at before
  apply h.assign (V := []) side hu (List.Subset.refl _) (fun _ => perm.mem_iff.mpr)
    hl hm (h.precise hm hu).1 (h.load hm hu (fun i hi =>
      Nat.le_of_eq (eq i (fun s => out (s ▸ hi))).symm))
  · intro i hi
    have ne : i ≠ e := by
      intro he
      subst i
      have := h.twice e hi
      have := small (places.mem.mp hi).1
      omega
    exact Nat.le_of_eq ((h.twice i hi).symm.trans (eq i ne).symm)
  · change cost n.X n.Y R L + _ ≤ cost n.X n.Y n.R n.P
    unfold R L at *
    split <;> rename_i mem <;> simp [mem] at before fee <;> omega
  intro ρ _ _ _ hp
  have ee := (mem_ports.mp hp).2
  refine ⟨paid,e,ee,?_,fun _ _ h => h⟩
  exact (List.mem_append.mp ee).imp_right
    (fun he => perm.flatten.mem_iff.mp (h.fit.run.lin.square.det.mem he))

end CycleBlock

/-! ## Only even branching auxiliaries survive the blocking test -/

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem partner_input (hg : g ∈ n.G) (gq : g.reads q) : ∃ e, g.reads e ∧ e ≠ q := by
  have ne := h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ hg
  rcases gq with rfl | rfl
  · exact ⟨_,.inr rfl,ne.symm⟩
  exact ⟨_,.inl rfl,ne⟩

theorem full_block (pack : Packed n) (pv : PivotRow n q r) (hw : 4 ≤ saving n q r)
    (hg : g ∈ n.G) (hc : g.conj = true) (gq : g.reads q) (no : ¬Colliding σ n q) :
    ∃ τ t p b, BlockSide σ τ n a q t p b g := by
  obtain ⟨t,p,hf⟩ := h.aux_face pv.aux
  obtain ⟨b,hb⟩ := hf.blocking hg hc gq
  obtain ⟨fee,face⟩ := hf.blocked pv hw hg gq hb no
  exact ⟨_,_,_,_,hf,pack,rfl,face,fee,hg,hc,gq,hb⟩

theorem branch (pack : Packed n) (hq : q ∈ n.Y) (hd : 3 ≤ n.d q)
    (hg : g ∈ n.G) (hc : g.conj = true) (gq : g.reads q)
    (first : ¬Balanced σ → FirstAnd n g) : Resolved σ n a q g := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support hq
  obtain ⟨r,hr,hw⟩ := h.selected pack hs hd
  have high : 4 ≤ saving n q r := by have := hs.full h.basic hr hw;omega
  obtain ⟨τ,t,p,b,side⟩ := h.full_block pack (hs.pivot h.fit.run hr) high hg hc gq
    (h.no_branch_sum hq hd ⟨_,hg,hc,gq⟩)
  by_cases wide : ∃ s ∈ I, 5 ≤ saving n q s
  · obtain ⟨s,hm,hl⟩ := wide
    exact side.direct first (hs.pivot h.fit.run hm) hl
  have hp : q ∈ n.P := mem_ports.mpr ⟨gq.refs hg _,List.mem_append_right _ hq⟩
  obtain ⟨s,narrow⟩ := h.narrow pack hs hd hp (fun v hv => Nat.le_of_not_gt
    (fun e => wide ⟨_,hv,e⟩))
  obtain ⟨e,ge,ne⟩ := h.partner_input hg gq
  by_cases priv : PrivateWire n e
  · exact side.limited first hs hr high ge ne (.inl priv)
  by_cases inter : e ∈ I.flatten ∧ n.d e ≤ 3
  · exact narrow.partner side first ge ne inter.1 inter.2
  rcases narrow.cycle_or_trio with cycle | ⟨i,j,u,R,tr⟩
  · have keep : e ∈ n.U ∨ 2 ≤ (refs n.G n.o).count e := by
      rcases List.mem_append.mp (h.fit.run.chain.cover _ (ge.refs hg _)) with ee|ee
      · exact .inl ee
      exact .inr (Nat.le_of_not_gt (fun le => priv (.inr ⟨ee,by omega⟩)))
    have heavy (he : e ∈ n.Y) : 3 ≤ n.d e :=
      Nat.le_of_not_gt fun le => priv (.inl (h.private_end he
        (mem_ports.mpr ⟨ge.refs hg _,List.mem_append_right _ he⟩) (by omega)))
    exact (cycle.unused_port (side.absorb ge ne keep) heavy
      (fun he => Nat.le_of_not_gt (fun le => inter ⟨he,by omega⟩))).elim
  exact (tr.branch pack hd hg hc gq first).elim

end MainCase

#print axioms MainCase.branch

/-! ## First ANDs in the balanced case have no direct primary operand -/

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem private_cycle (pack : Packed n) (hq : q ∈ n.Y) (hd : 3 ≤ n.d q)
    (first : FirstAnd n g) (gq : g.reads q) (ge : g.reads e) (ne : e ≠ q)
    (hp : (e ∈ n.X ∧ n.d e = 1) ∨ ∃ s, PrivateEnd n e s) :
    ∃ I J r τ t p b, NarrowSupport σ n a q I J r ∧ CycleBlock σ n a q I J ∧
      BlockSide σ τ n a q t p b g := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support hq
  obtain ⟨r,hr,hw⟩ := h.selected pack hs hd
  have high : 4 ≤ saving n q r := by have := hs.full h.basic hr hw;omega
  obtain ⟨τ,t,p,b,side⟩ := h.full_block pack (hs.pivot h.fit.run hr) high first.gate
    first.conj gq (h.no_branch_sum hq hd ⟨_,first.gate,first.conj,gq⟩)
  have short (s) (he : s ∈ I) : saving n q s ≤ 4 := by
    rcases hp with ⟨hx,once⟩|⟨a,pe⟩
    · obtain ⟨_,_,after⟩ := h.after_gate first.gate first.conj
      obtain ⟨k,st,fee⟩ := after.omit_primary (hs.pivot h.fit.run he) gq ge hx (.inl once)
      have := side.five after st fee
      omega
    have := side.private_bound hs he ge ne pe
    have := h.basic.normal.wide _ pe.row
    unfold rowWeight at *
    omega
  obtain ⟨s,nar⟩ := h.narrow pack hs hd (first.port gq) short
  rcases nar.cycle_or_trio with cycle | ⟨i,j,u,R,tr⟩
  · exact ⟨_,_,_,_,_,_,_,nar,cycle,side⟩
  exact (tr.branch pack hd first.gate first.conj gq (fun _ => first)).elim

theorem first_primary (pack : Packed n) (hb : Balanced σ)
    (first : FirstAnd n g) (ge : g.reads e) (hx : e ∈ n.X) : False := by
  obtain ⟨q,gq,ne⟩ := h.partner_input first.gate ge
  obtain ⟨once,nx,nw⟩ := h.partner_large hb hx first.gate first.conj ge gq ne
  have hq := (List.mem_append.mp (first.mem gq)).resolve_left nx
  have hd : 3 ≤ n.d q := Nat.le_of_not_gt fun le =>
    nw (.inl (h.private_end hq (first.port gq) (by omega)))
  obtain ⟨_,_,_,_,_,_,_,_,cycle,side⟩ :=
    h.private_cycle pack hq hd first gq ge ne.symm (.inl ⟨hx,once⟩)
  apply cycle.unused_port (side.absorb ge ne.symm (.inl (first.mem ge)))
  · intro hy
    exact (h.fit.run.lin.out hy hx).elim
  intro hi
  have := cycle.twice _ (places.mem.mpr ⟨hi,hx⟩)
  omega

end MainCase

#print axioms MainCase.first_primary

end KnuthNet
