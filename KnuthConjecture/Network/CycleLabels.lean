import KnuthConjecture.Network.CyclePartner

set_option autoImplicit false

/-! # Merging two labels before prescribing a blocking value -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n : Net} {v : Values} {X Y P : List Nat}
    {R I J : Rows} {r : Row} {q i j p : Nat} {b : Bool} {g : Box} {u w e : Nat} {W : List Nat}
    {r₂ : Row} {l : Net} {s₁ : Row} {α : Int} {η : State145}

theorem CycleEdges.bare (h : CycleEdges σ n a q I J) (hr : r ∈ I)
    (none : tags n r = []) : PrivateEnd n q r := by
  have len := h.length hr
  have cnt := (h.basic.normal.distinct _ (h.rows.row hr)).count (a := q)
  have := h.fit.run.wide _ (h.rows.row hr)
  rw [none,List.length_nil] at len
  have qr : q ∈ r := by
    by_cases mem : q ∈ r
    · exact mem
    rw [ite_eq_right mem] at cnt
    omega
  rw [ite_eq_left qr] at cnt
  rcases h.shape with ⟨s,pe,_⟩|⟨s,hn,_⟩
  · rw [pe.only (h.rows.row hr) qr];exact pe
  have eq : r = s := by
    apply Classical.byContradiction
    intro ne
    exact (hn.thin _ ((List.mem_erase_of_ne ne).mpr hr)).2 qr
  have := eq.symm ▸ hn.wide
  omega

theorem CycleEdges.single (h : CycleEdges σ n a q I J) (hr : r ∈ I) (hi : i ∈ tags n r) :
    tags n r = [i] := by
  have eq : (tags n r).length = 1 := by
    have := h.unique_tag hr
    have := List.length_pos_of_mem hi
    omega
  obtain ⟨u,eu⟩ := List.length_eq_one_iff.mp eq
  rw [eu] at hi ⊢
  rw [List.mem_singleton.mp hi]

theorem CycleEdges.endpoints (h : CycleEdges σ n a q I J) (hr : r ∈ I)
    (hi : i ∈ tags n r) : ∃ j u, CycleEdge n q I j u r := by
  have wide := h.fit.run.wide _ (h.rows.row hr)
  have nd := h.basic.normal.distinct _ (h.rows.row hr)
  have some : ∃ j ∈ r, j ∉ [q,i] := by
    apply Classical.byContradiction
    intro hn
    have := nodup_length_le145 _ [q,i] nd fun j hj => Classical.byContradiction
      (fun he => hn ⟨j,hj,he⟩)
    simp only [List.length_cons,List.length_nil] at this
    omega
  obtain ⟨j,hj,ne⟩ := some
  simp at ne
  have jy := (List.mem_append.mp (h.fit.run.lin.rows j
    (List.mem_flatten.mpr ⟨_,h.rows.row hr,hj⟩))).resolve_left (fun jx => ne.2
      (List.mem_singleton.mp (h.single hr hi ▸ mem_tags.mpr ⟨hj,jx⟩)))
  exact ⟨j,h.edge hr ⟨jy,ne.1,List.mem_flatten.mpr ⟨_,hr,hj⟩⟩ hj⟩

namespace CyclePartner
variable (h : CyclePartner σ n a q I J g e r)
include h

theorem label (edge : CycleEdge n q I i j r₂) (hi : i ∈ r) :
    ∃ x, tags n r₂ = [x] := by
  by_cases none : tags n r₂ = []
  · have pq := h.bare edge.row none
    have ie : i ≠ e := fun eq => h.outside (eq ▸ edge.left.2.2)
    let W := (r.erase e).erase i
    have perm : r.Perm (e::i::W) := (List.perm_cons_erase h.exit.mem).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne ie).mpr hi)).cons _)
    have nd := perm.nodup_iff.mp (h.basic.normal.distinct _ h.exit.row)
    have mem (w) (hw : w ∈ W) : w ∈ r := perm.mem_iff.mpr (by simp [hw])
    have nq := h.private_partner h.exit h.gate.gate h.gate.conj h.left h.right h.ne
    have sub : j::W ⊆ n.R.flatten := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl|hl
      · exact h.in_rows edge.right.2.2
      exact List.mem_flatten.mpr ⟨_,h.exit.row,mem _ hl⟩
    have ej : e ≠ j := fun e => h.outside (e.symm ▸ edge.right.2.2)
    have off : e ∉ j::W := by simp at nd;simpa [ej] using nd.1.2
    have qn : q ∉ j::W := by
      intro hq
      exact nq (mem _ ((List.mem_cons.mp hq).resolve_left edge.right.2.1.symm))
    have same : OnLevel σ.Dom (n.port q) (n.port e) (par n.v (j::W)) := by
      intro x y hx hy eq
      have hh := edge.parity h.toCycleEdges hx hy eq
      rw [none] at hh
      refine (h.exit.parity h.fit.run perm hx hy).trans (Eq.trans ?_ (parityOver_xor _ _ _))
      change xor (xorDir (n.v x) (n.v y) i) _ = xor (xorDir (n.v x) (n.v y) j) _
      rw [bxor_false145 hh]
      rfl
    exact (h.two_exits h.pack pq sub off qn same (by rw [perm.length_eq];simp)
      List.mem_cons_self (h.away edge hi) edge.right.1 edge.snd edge.right.2.1.symm).elim
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ none
  exact ⟨u,h.single edge.row hu⟩

theorem second (perm : r.Perm (e::i::u::W)) (l : CycleEdge n q I i j r₂)
    (m : CycleEdge n q I j w s₁) (hu : u ∈ tags n s₁) : False := by
  obtain ⟨c,hc⟩ := h.label l (perm.mem_iff.mpr (by simp))
  have ct : c ∈ tags n r₂ := hc.symm ▸ List.mem_singleton_self c
  have cv := at_label l.row ct
  have wi := m.right.2.2
  have mem (k) (hk : k ∈ W) : k ∈ r := perm.mem_iff.mpr (by simp [hk])
  have sub : w::c::W ⊆ n.R.flatten := by
    intro k hk
    simp at hk
    rcases hk with rfl|rfl|hk
    · exact h.in_rows wi
    · exact h.in_rows (places.mem.mp cv).1
    exact List.mem_flatten.mpr ⟨_,h.exit.row,mem _ hk⟩
  have off : e ∉ w::c::W := by
    intro he
    simp at he
    rcases he with f|f|he
    · exact h.outside (f.symm ▸ wi)
    · exact h.outside (f.symm ▸ (places.mem.mp cv).1)
    exact (List.nodup_cons.mp (perm.nodup_iff.mp
      (h.basic.normal.distinct _ h.exit.row))).1 (by simp [he])
  have eq : OnLevel σ.Dom (n.port q) (n.port e) (par n.v (w::c::W)) := by
    intro x y hx hy eq
    have vl := l.parity h.toCycleEdges hx hy eq
    have vm := m.parity h.toCycleEdges hx hy eq
    rw [hc] at vl
    rw [h.single m.row hu] at vm
    let z := xorDir (n.v x) (n.v y)
    have hl : xor (z i) (z j) = z c := vl.trans (Bool.xor_false _)
    have hm : xor (z j) (z w) = z u := vm.trans (Bool.xor_false _)
    refine (h.exit.parity h.fit.run perm hx hy).trans (Eq.trans ?_ (parityOver_xor _ _ _))
    change xor (z i) (xor (z u) (parityOver W z)) = xor (z w) (xor (z c) (parityOver W z))
    rw [← hl,← hm]
    exact (show ∀ a b c d : Bool, xor a (xor (xor b c) d) =
      xor c (xor (xor a b) d) by decide) _ _ _ _
  exact h.third sub off eq (by rw [perm.length_eq];simp) (List.mem_cons_of_mem _ List.mem_cons_self)
    (h.new_tag l (perm.mem_iff.mpr (by simp)) ct) (mem_tags.mp ct).2 (h.twice _ cv)

theorem distant (perm : r.Perm (e::i::u::W)) (hi : Vertex n q I i) (ux : u ∈ n.X) :
    5 ≤ I.length := by
  have ir := perm.mem_iff.mpr (show i ∈ e::i::u::W by simp)
  have ur := perm.mem_iff.mpr (show u ∈ e::i::u::W by simp)
  have ue := h.fit.run.lin.sep ux h.exit.aux
  obtain ⟨s,hs,su⟩ := List.mem_flatten.mp (h.covered _ ur ue)
  have ut : u ∈ tags n s := mem_tags.mpr ⟨su,ux⟩
  obtain ⟨j,w,m⟩ := h.endpoints hs ut
  obtain ⟨l₁,l₂,t,v,l,k,_,ll⟩ := h.neighbors hi
  have ij : i ≠ j := fun eq => h.separate hs ir (eq.symm ▸ m.fst) su
    (h.fit.run.lin.sep ux hi.1).symm ur
  have iw : i ≠ w := fun eq => h.separate hs ir (eq.symm ▸ m.snd) su
    (h.fit.run.lin.sep ux hi.1).symm ur
  have jl : j ≠ l₁ := fun eq => h.second perm (eq.symm ▸ l) m ut
  have jk : j ≠ l₂ := fun eq => h.second perm (eq.symm ▸ k) m ut
  have wl : w ≠ l₁ := fun eq => h.second perm (eq.symm ▸ l) m.swap ut
  have wk : w ≠ l₂ := fun eq => h.second perm (eq.symm ▸ k) m.swap ut
  have nd : [i,j,w,l₁,l₂].Nodup := by simp [ij,iw,l.ne,k.ne,m.ne,jl,jk,wl,wk,ll]
  apply h.at_most nd
  intro b hb
  simp at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact hi
  · exact m.left
  · exact m.right
  · exact l.right
  · exact k.right

theorem five_labels (hi : i ∈ r.erase e) (iy : i ∈ n.Y) : 5 ≤ (places n.X I).length := by
  let W := (r.erase e).erase i
  have perm : r.Perm (e::i::W) := (List.perm_cons_erase h.exit.mem).trans
    ((List.perm_cons_erase hi).cons _)
  have he := (h.basic.normal.distinct _ h.exit.row).mem_erase_iff.mp hi
  have vi := h.vertex he.2 iy he.1
  have either (j) (hj : j ∈ W) : 5 ≤ (places n.X I).length ∨ j ∈ n.X := by
    have mem : j ∈ r := perm.mem_iff.mpr (by simp [hj])
    have ju := h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,h.exit.row,mem⟩)
    rcases List.mem_append.mp ju with hx|hy
    · exact .inr hx
    have ne := ((h.basic.normal.distinct _ h.exit.row).mem_erase_iff.mp
      (List.mem_of_mem_erase hj)).1
    exact .inl (h.two_leaves vi (h.vertex mem hy ne)
      (perm.trans (((List.perm_cons_erase hj).cons _).cons _)))
  apply Nat.le_of_not_gt
  intro small
  have sub : W ⊆ n.X := fun _ e => (either _ e).resolve_left (Nat.not_le_of_lt small)
  have pos : 0 < W.length := by
    have := h.fit.run.wide _ h.exit.row
    rw [perm.length_eq,List.length_cons,List.length_cons] at this
    omega
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  have hl := h.distant (perm.trans (((List.perm_cons_erase hu).cons _).cons _)) vi (sub hu)
  obtain ⟨U,Z,hm,hq⟩ := h.minor
  have := (h.precise hm hq).2.1
  have pay : 2 ≤ n.d q := h.basic.normal.paid _ h.rows.aux
  rcases h.alone _ _ perm iy sub with hd|⟨hb,odd⟩
  · omega
  exact odd (h.four_even hb (by omega))

end CyclePartner

/-! ## Prescribing the remaining cycle labels while keeping a merged name -/

/-- In addition to the fee estimate, remember the multiplicities of
the names outside the request. -/
def SinglesPlan (σ τ : State145) (v : Values) (W : List Nat) (c : Int) : Prop :=
  ∀ {X Y R P w}, Lin X Y R P → Holds σ.Dom w R → Atoms σ w X →
    W ⊆ X → (∀ i ∈ W, wire w i = wire v i) →
    ∃ T S Q, Measured σ τ w X Y R P T Y S Q ((fees W (R.flatten ++ P) : Int) - c) 0 ∧
      ∀ i ∈ X, i ∉ W → i ∈ T ∧ (R.flatten ++ P).count i = (S.flatten ++ Q).count i

theorem SinglesPlan.plan (h : SinglesPlan σ τ v W α) : MeasuredPlan σ τ v W α 0 := by
  intro X Y R P w hl hv ha hx hw
  obtain ⟨_,_,_,hm,_⟩ := h hl hv ha (fun _ e => hx _ e) hw
  exact ⟨_,_,_,hm⟩

theorem select_singles (hi : Inst11 σ) (ha : Atoms σ v W) (nd : W.Nodup)
    (x : Bits) (hx : σ.Dom x) :
    ∃ τ c, Sub σ τ ∧ SinglesPlan σ τ v W (c : Nat) ∧
      (∀ i ∈ W, Fixed τ.Dom (wire v i)) ∧ (c = 0 →
        τ.Dom x ∧ (W ≠ [] → ¬Fixed σ.Dom (par v W))) := by
  induction W generalizing σ x with
  | nil =>
    refine ⟨σ,0,sub_refl hi,?_,by simp,fun _ => ⟨hx,by simp⟩⟩
    intro X Y R P w h hv _ _ _
    exact ⟨_,_,_,(Measured.refl (d := 0) h hv hi).mono (by simp [fees]) (by simp),
      fun _ e _ => ⟨e,rfl⟩⟩
  | cons i W ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp nd
    have atom := ha _ List.mem_cons_self
    obtain ⟨τ,d,ht,fix,hd,hr⟩ : ∃ τ d, Toll σ τ (4 - (d : Nat)) ∧
        Fixed τ.Dom (wire v i) ∧ (d = 0 → τ.Dom x ∧ ¬Fixed σ.Dom (wire v i)) ∧
        (Fixed σ.Dom (wire v i) → σ = τ) := by
      by_cases f : Fixed σ.Dom (wire v i)
      · exact ⟨σ,1,(Toll.refl hi).mono (by decide),f,by simp,fun _ => rfl⟩
      obtain ⟨τ,d,ht,hf,he⟩ := atom_choice hi atom x hx
      exact ⟨_,_,ht,hf,fun eq => ⟨he eq,f⟩,fun e => (f e).elim⟩
    obtain ⟨y,hy,eq⟩ : ∃ y, τ.Dom y ∧ (d = 0 → y = x) := by
      by_cases he : d = 0
      · exact ⟨x,(hd he).1,fun _ => rfl⟩
      exact ⟨_,base τ,fun e => (he e).elim⟩
    have tail : Atoms σ v W := fun _ h => ha _ (List.mem_cons_of_mem _ h)
    obtain ⟨ρ,e,hs,hp,hf,he⟩ := ih ht.sub.inst (tail.sub ht.sub) nd y hy
    refine ⟨ρ,d+e,sub_trans ht.sub hs,?_,?_,?_⟩
    · intro X Y R P w h hv hA hX hw
      rw [← hw i List.mem_cons_self] at fix hr
      obtain ⟨S,Q,h1,hn⟩ := h.measured_fix hv hi (hA _ (hX List.mem_cons_self))
        (hX List.mem_cons_self) ht (by omega) fix hr
      have ne (j) (hj : j ∈ W) : j ≠ i := fun e => off (e ▸ hj)
      obtain ⟨_,_,_,h2,back⟩ := hp h1.move.lin h1.move.holds (h1.toStep.atoms hA)
        (fun {j} he => (List.mem_erase_of_ne (ne j he)).mpr (hX (List.mem_cons_of_mem _ he)))
        (fun _ he => hw _ (List.mem_cons_of_mem _ he))
      refine ⟨_,_,_,(h1.trans h2 (.inl rfl)).mono ?_ (by simp),?_⟩
      · rw [fees_head off (fun j hj => hn j (ne j hj))]
        split <;> omega
      intro j hj out
      simp only [List.mem_cons,not_or] at out
      obtain ⟨hm,hk⟩ := back _ ((List.mem_erase_of_ne out.1).mpr hj) out.2
      exact ⟨hm,(hn j out.1).trans hk⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact fix.restrict hs.dom
      exact hf _ hj
    intro zero
    obtain ⟨mem,var⟩ := he (by omega)
    refine ⟨eq (by omega) ▸ mem,fun _ whole => ?_⟩
    by_cases nil : W = []
    · subst W
      apply (hd (by omega)).2
      rw [show par v [i] = wire v i by funext z;exact Bool.xor_false _] at whole
      exact whole
    apply var nil
    have sum := fix.xor (whole.restrict ht.sub.dom)
    have hc : (fun z => xor (wire v i z) (par v (i::W) z)) = par v W := by
      funext z
      change xor (v z i) (xor (v z i) (parityOver W (v z))) = _
      rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor];rfl
    rw [hc] at sum
    exact sum

/-! ## Preserving the price of a later assignment after merging two inputs -/

theorem Lin.measured_merge (h : Lin X Y R P) (hv : Holds σ.Dom v R) (hi : Inst11 σ)
    (ha : Atoms σ v X) (hp : p ∈ X) (hq : q ∈ X) (hne : p ≠ q)
    (ht : Toll σ τ 4) (he : Same τ.Dom (wire v p) (wire v q))
    (hr : Same σ.Dom (wire v p) (wire v q) → σ = τ) :
    ∃ S Q, Measured σ τ v X Y R P (X.erase p) Y S Q 3 1 ∧
      (S.flatten ++ Q).count q = (R.flatten ++ P).count q + (R.flatten ++ P).count p ∧
      ∀ j, j ≠ p → j ≠ q → (R.flatten ++ P).count j = (S.flatten ++ Q).count j := by
  let f := fun i : Nat => if i = p then q else i
  have hf (i : Nat) : Same τ.Dom (wire v i) (wire v (f i)) := by
    by_cases e : i = p
    · subst i;simpa [f] using he
    simpa [f,e] using Same.refl τ.Dom (wire v i)
  obtain ⟨hs,hc⟩ := h.join_inputs hp hq hne
  refine ⟨_,_,⟨⟨⟨hs,(hv.restrict ht.sub.dom).rename (f := f) (fun i _ => (hf i).symm),
    fun _ e => List.mem_of_mem_erase e, fun _ e => e,
    Routes.map (f := f) (fun i _ => hf i)⟩,ht.mono (by omega)⟩,?_⟩,?_,?_⟩
  · intro eq clean
    refine .ordinary (Limited.pair ht hi (by omega) (by decide) clean ha hp hq hr he
      (fun _ e ne _ => (List.mem_erase_of_ne ne).mpr e)) ?_ (Carried.rename (f := f) hf)
    intro paid i hy
    rw [flat_map_names,← List.map_append,count_merge_ne (h.sep hq hy).symm (h.sep hp hy).symm]
    exact paid _ hy
  · rw [flat_map_names,← List.map_append,count_merge hne]
  intro j hjp hjq
  rw [flat_map_names,← List.map_append,count_merge_ne hjq hjp]

theorem MeasuredPlan.perm (h : MeasuredPlan σ τ v X α u) (hp : X.Perm W) :
    MeasuredPlan σ τ v W α u := by
  intro T Z R P w hl hv ha hx hw
  rw [← fees_perm hp]
  exact h hl hv ha (fun _ he => hx _ (hp.mem_iff.mp he)) (fun _ he => hw _ (hp.mem_iff.mp he))

theorem SinglesPlan.cover (h : SinglesPlan τ ρ v W α) (hi : Inst11 σ)
    (nd : (p::q::W).Nodup) (ht : Toll σ τ 4)
    (he : Same τ.Dom (wire v p) (wire v q))
    (hr : Same σ.Dom (wire v p) (wire v q) → σ = τ)
    (hs : Toll ρ η 4) (hf : Fixed η.Dom (wire v q))
    (stay : Fixed ρ.Dom (wire v q) → ρ = η) :
    MeasuredPlan σ η v (p::q::W) α 1 := by
  intro X Y R P w hl hv ha hx hw
  obtain ⟨np,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨nq,_⟩ := List.nodup_cons.mp nd'
  have ne : p ≠ q := fun e => np (List.mem_cons.mpr (.inl e))
  have mem : q ∈ p::q::W := List.mem_cons_of_mem _ List.mem_cons_self
  rw [← hw _ List.mem_cons_self,← hw _ mem] at he hr
  rw [← hw _ mem] at hf stay
  obtain ⟨S,Q,m,count,keep⟩ := hl.measured_merge hv hi ha (hx _ List.mem_cons_self)
    (hx _ mem) ne ht he hr
  have sub (j) (hj : j ∈ W) := List.mem_cons_of_mem p (List.mem_cons_of_mem q hj)
  have off (j) (hj : j ∈ W) : j ≠ p := fun e => np (List.mem_cons_of_mem _ (e ▸ hj))
  obtain ⟨U,K,L,k,back⟩ := h m.move.lin m.move.holds (m.toStep.atoms ha)
    (fun {j} he => (List.mem_erase_of_ne (off j he)).mpr (hx _ (sub _ he)))
    (fun _ he => hw _ (sub _ he))
  obtain ⟨qu,eq⟩ := back _ ((List.mem_erase_of_ne ne.symm).mpr (hx _ mem)) nq
  obtain ⟨_,_,last,_⟩ := k.move.lin.measured_fix k.move.holds k.sub.inst
    ((k.toStep.atoms (m.toStep.atoms ha)) _ qu) qu hs (by decide) hf stay
  refine ⟨_,_,_,((m.trans k (.inr (.inl rfl))).trans last (.inr (.inl rfl))).mono ?_ (by simp)⟩
  rw [fees_head np (L := R.flatten ++ P) (fun _ _ => rfl),
    fees_head nq (fun i e => keep i (off _ e) (fun f => nq (f ▸ e)))]
  split <;> split <;> omega

/-! ## A pair can be merged before prescribing the blocking value -/

namespace CycleBlock
variable (h : CycleBlock σ n a q I J)
include h

theorem full_cost (pl : MeasuredPlan σ τ n.v (places n.X I) α 1)
    (hf : ∀ i ∈ places n.X I, Fixed τ.Dom (n.port i)) : α ≤ 0 := by
  apply Int.le_of_not_gt
  intro pos
  obtain ⟨U,Z,hm,hu⟩ := h.minor
  obtain ⟨hb,_,hc⟩ := h.precise hm hu
  obtain ⟨X,hx,nd,many⟩ := h.many
  obtain ⟨ρ,T,V,S,Q,hh,hk,_⟩ := h.block h.rows.perm h.rows.iso hm hu pl (.inl hf)
  exact h.no_multi_step h.pack (hk.mono (by omega) (by omega)) (fun _ e => (places.mem.mp
    (hx e)).2) nd many (fun _ e => (hf _ (hx e)).restrict hh.dom)

theorem paired (perm : (places n.X I).Perm (i::j::W)) (b : Bool) :
    ∃ ρ, Sub σ ρ ∧ MeasuredPlan σ ρ n.v (places n.X I) 1 1 ∧
      Same ρ.Dom (n.port i) (n.port j) ∧ (∀ l ∈ W, Fixed ρ.Dom (n.port l)) ∧
      ∀ x, ρ.Dom x → n.port q x = b := by
  have nd := perm.nodup_iff.mp h.unique
  obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨nj,nw⟩ := List.nodup_cons.mp nd'
  have ne : i ≠ j := fun e => ni (List.mem_cons.mpr (.inl e))
  have sub (l) (hl : l ∈ i::j::W) := (places.mem.mp (perm.mem_iff.mpr hl)).2
  have ix := sub i List.mem_cons_self
  have jx := sub j (List.mem_cons_of_mem _ List.mem_cons_self)
  have tail : Atoms σ n.v W := fun _ e =>
    h.fit.atoms _ (sub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)))
  obtain ⟨τ,rate,hr⟩ := pair_request h.fit.inst (h.fit.atoms _ ix) (h.fit.atoms _ jx)
  have pay : PairRate σ τ n.v i j := rate
  have mk {ρ c} (plan : SinglesPlan τ ρ n.v W c) :
      MeasuredPlan σ ρ n.v (places n.X I) (1+c) 1 := by
    refine MeasuredPlan.perm (choose_pair h.fit.inst (A := i::j::W) List.mem_cons_self
      (List.mem_cons_of_mem _ List.mem_cons_self) ne nd pay hr ?_) perm.symm
    rw [List.erase_cons_head,List.erase_cons_head]
    exact plan.plan
  rcases rate with ⟨ht,hs⟩|⟨ht,fi,fj⟩
  · obtain ⟨x,hx,test⟩ : ∃ x, τ.Dom x ∧ (n.port q x ≠ b → Fixed τ.Dom (n.port q)) := by
      by_cases good : ∃ x, τ.Dom x ∧ n.port q x = b
      · obtain ⟨x,hx,eq⟩ := good
        exact ⟨x,hx,fun ne => (ne eq).elim⟩
      exact ⟨_,base τ,fun _ => ⟨!b,fun y hy => by
        have hn : n.port q y ≠ b := fun e => good ⟨_,hy,e⟩
        exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ hn⟩⟩
    obtain ⟨ρ,c,hρ,plan,fix,hd⟩ := select_singles ht.sub.inst (tail.sub ht.sub) nw x hx
    obtain ⟨η,fee,fj,stay⟩ := single_request hρ.inst (hρ.atoms _ (ht.sub.atoms _ (h.fit.atoms j jx)))
    have hh : MeasuredPlan σ η n.v (places n.X I) c 1 :=
      MeasuredPlan.perm (plan.cover h.fit.inst nd ht hs hr fee fj stay) perm.symm
    have le := h.full_cost hh (by
      intro l hl
      rcases List.mem_cons.mp (perm.mem_iff.mp hl) with rfl|hl
      · exact (hs.restrict (sub_trans hρ fee.sub).dom).fixed fj
      rcases List.mem_cons.mp hl with rfl|hl
      · exact fj
      exact (fix _ hl).restrict fee.sub.dom)
    have eq : c = 0 := by omega
    obtain ⟨keep,var⟩ := hd eq
    have nonempty : W ≠ [] := by
      have := h.support.1
      rw [perm.length_eq] at this
      rintro rfl;simp at this
    have e : par n.v (places n.X I) = fun v => xor (xor (n.v v i) (n.v v j)) (par n.v W v) := by
      funext v
      rw [par,par_perm perm,Bool.xor_assoc];rfl
    have sum := h.support.2.restrict ht.sub.dom
    rw [e] at sum
    have block : n.port q x = b := by
      apply Classical.byContradiction
      intro hn
      apply var nonempty
      have f := Fixed.xor hs (sum.symm.fixed (test hn))
      have cancel : (fun v => xor (xor (n.v v i) (n.v v j))
          (xor (xor (n.v v i) (n.v v j)) (par n.v W v))) = par n.v W := by
        funext v;rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
      exact cancel ▸ f
    have fixed := (sum.restrict hρ.dom).fixed (Fixed.xor (hs.restrict hρ.dom) (Fixed.parity fix))
    refine ⟨ρ,sub_trans ht.sub hρ,?_,hs.restrict hρ.dom,fix,fun y hy => (fixed.eq hy keep).trans block⟩
    subst c
    exact mk plan
  obtain ⟨ρ,c,hρ,plan,fix,_⟩ := select_singles ht.sub.inst (tail.sub ht.sub) nw _ (base τ)
  have le := h.full_cost (mk plan) (by
    intro l hl
    rcases List.mem_cons.mp (perm.mem_iff.mp hl) with rfl|hl
    · exact fi.restrict hρ.dom
    rcases List.mem_cons.mp hl with rfl|hl
    · exact fj.restrict hρ.dom
    exact fix _ hl)
  omega

end CycleBlock

end KnuthNet
