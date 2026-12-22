import KnuthConjecture.Network.StopView

set_option autoImplicit false

/-! # Counting new primary contacts at conjunctions -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {P : List Nat} {q i j p : Nat} {t : Sig}
    {b : Bool} {f : Wiring} {g A B C : Box} {u w c e : Nat} {G H : Program} {o : Nat} {l : Net}
    {U : List Nat} {α : Int}

private theorem count_more {P : Nat → Bool} (hp : P i = false) (L : List Nat) :
    L.countP (fun e => P e || e == i) = L.countP P + L.count i := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons,List.countP_cons,List.count_cons,ih]
    by_cases eq : a = i
    · simp [eq,hp,Nat.add_assoc]
    simp [eq]
    split <;> omega

theorem Chain.keep_count (h : Chain U G o) (hl : Live G o) (ha : Action f G)
    (hk : ∀ A ∈ G, f A.dst ≠ none) (out : f o = some u) (P : Nat → Bool)
    (hp : ∀ i, P i = true → i ∈ U ∧ f i = some j) :
    (refs G o).countP P ≤ (refs (rewrite f G) u).count j := by
  induction G generalizing U P with
  | nil =>
    by_cases he : P o = true
    · have eq := Option.some.inj (out.symm.trans (hp o he).2)
      simp [refs,rewrite,he,eq]
    simp [refs,rewrite,he]
  | cons A G ih =>
    have tail := ih h.2.2.2 (hl.tail h) ha.tail (fun C hc =>
      hk _ (List.mem_cons_of_mem _ hc))
    have step := ha.head
    have kept := hk A List.mem_cons_self
    have prev := tail P (fun i hi =>
      ⟨List.mem_cons_of_mem _ (hp _ hi).1,(hp _ hi).2⟩)
    have more (eq : f A.dst = some j) : (refs G o).countP P + 1 ≤ (refs (rewrite f G) u).count j := by
      have hh := tail (fun i => P i || i == A.dst) (by
        intro i hi
        simp at hi
        rcases hi with hi|rfl
        · exact ⟨List.mem_cons_of_mem _ (hp _ hi).1,(hp _ hi).2⟩
        exact ⟨List.mem_cons_self,eq⟩)
      rw [count_more (Bool.eq_false_iff.mpr (fun e => h.2.2.1 (hp _ e).1))] at hh
      have := List.count_pos_iff.mpr (hl.first h)
      omega
    have ea (v) (ev : f A.a = some v) : P A.a = true → v = j :=
      fun hi => Option.some.inj (ev.symm.trans (hp _ hi).2)
    have eb (v) (ev : f A.b = some v) : P A.b = true → v = j :=
      fun hi => Option.some.inj (ev.symm.trans (hp _ hi).2)
    cases a : f A.a <;> cases b : f A.b <;>
      simp only [Box.step,a,b] at step
    · exact (kept step).elim
    · have no : P A.a ≠ true := fun e => by have := (hp _ e).2;rw [a] at this;contradiction
      simp only [refs,List.countP_cons,Bool.eq_false_iff.mpr no,Bool.false_eq_true,ite_false,rewrite,List.filterMap_cons,Box.image,a,b,Nat.add_zero]
      split
      · rename_i e;exact more ((step.resolve_right kept).trans (congrArg some (eb _ b e)))
      exact prev
    · have no : P A.b ≠ true := fun e => by have := (hp _ e).2;rw [b] at this;contradiction
      simp only [refs,List.countP_cons,Bool.eq_false_iff.mpr no,Bool.false_eq_true,ite_false,rewrite,List.filterMap_cons,Box.image,a,b,Nat.add_zero]
      split
      · rename_i e;exact more ((step.resolve_right kept).trans (congrArg some (ea _ a e)))
      exact prev
    have mono {p : Bool} {v : Nat} (e : p = true → v = j) :
        (if p = true then 1 else 0) ≤ if v = j then 1 else 0 := by
      by_cases h : p = true
      · simp [h,e h]
      simp [h]
    simp only [refs,List.countP_cons,rewrite,List.filterMap_cons,Box.image,a,b,List.count_cons,beq_iff_eq]
    unfold rewrite at prev
    exact Nat.add_le_add (Nat.add_le_add prev (mono (eb _ b))) (mono (ea _ a))

theorem Chain.relay_count (h : Chain U G o) (hl : Live G o) (ha : Action f G)
    (hk : ∀ A ∈ G, f A.dst ≠ none) (out : f o = some u) (ei : f e = some i) :
    (refs G o).count e ≤ (refs (rewrite f G) u).count i := by
  induction G generalizing U with
  | nil =>
    by_cases eq : o = e
    · subst o;simp [refs,rewrite,Option.some.inj (out.symm.trans ei)]
    simp [refs,rewrite,eq]
  | cons A G ih =>
    by_cases he : e ∈ U
    · rw [List.count_eq_countP]
      exact h.keep_count hl ha hk out _ (by simpa using And.intro he ei)
    have aa : A.a ≠ e := fun eq => he (eq ▸ h.1)
    have ab : A.b ≠ e := fun eq => he (eq ▸ h.2.1)
    have le := ih h.2.2.2 (hl.tail h) ha.tail (fun C hc => hk _ (List.mem_cons_of_mem _ hc))
    simp only [refs,List.count_cons,aa,ab,beq_iff_eq,ite_false,Nat.add_zero,rewrite,List.filterMap_cons]
    unfold rewrite at le
    cases A.image f with
    | none => exact le
    | some B => rw [refs,List.count_cons,List.count_cons];omega

/-! ## The partner of a surviving direct primary still has two uses -/

namespace FrontStop
variable (h : FrontStop σ τ n a q t p b g H m f k)
include h

theorem perm : n.G.Perm (g::H) := by
  apply List.perm_iff_count.mpr
  intro C
  rw [h.fit.run.chain.gates_nd.count,(List.nodup_cons.mpr ⟨h.gone,h.chain.gates_nd⟩).count]
  have iff : C ∈ n.G ↔ C ∈ g::H := by
    refine ⟨fun hc => List.mem_cons.mpr (Classical.or_iff_not_imp_left.mpr (h.first h.front hc)),?_⟩
    intro hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact h.gate
    exact h.subG hc
  simp [iff]

theorem after_count (he : e ∈ ids n.G) :
    (refs H n.o).count e = (refs n.G n.o).count e := by
  have off : ¬g.reads e := fun ge => h.fit.run.chain.sep (h.front.mem ge) he
  have ns := not_or.mp off
  rw [(refs_perm h.perm _).count_eq,refs]
  simp [Ne.symm ns.1,Ne.symm ns.2]

theorem partner (ha : A ∈ H) (ac : A.conj = true) (hi : i ∈ n.X)
    (ai : A.reads i) (ae : A.reads e) (ne : e ≠ i) :
    e ∈ ids n.G ∧ 2 ≤ (refs H n.o).count e := by
  have hx : i ∈ n.U := List.mem_append_left _ hi
  have hg := h.subG ha
  have he : e ∈ ids n.G := by
    apply (List.mem_append.mp (h.fit.run.chain.cover _ (ae.refs hg _))).resolve_left
    intro hu
    have mem (w) (hw : A.reads w) : w ∈ n.U := (ae.pair ai ne hw).elim
      (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hx)
    exact h.first_primary h.pack h.balance ⟨hg,ac,mem _ (.inl rfl),mem _ (.inr rfl)⟩ ai hi
  have no := (h.partner_large h.balance hi hg ac ai ae ne).2.2
  rw [h.after_count he]
  exact ⟨he,Nat.le_of_not_gt fun le => no (.inr ⟨he,by omega⟩)⟩

theorem kept_partner (ha : A ∈ H) (im : A.image f = some B) (bc : B.conj = true)
    (hi : i ∈ k.X) (ai : A.reads i) (fi : f i = some i) (bj : B.reads j) (ne : j ≠ i) :
    2 ≤ (refs k.G k.o).count j := by
  obtain ⟨e,ae,ej⟩ := Box.reads.preimage im bj
  have off : e ≠ i := fun eq => ne (Option.some.inj (ej.symm.trans (eq.symm ▸ fi)))
  have two := (h.partner ha ((Box.of_image im).2.2.2.trans bc) (h.old hi) ai ae off).2
  rw [h.gates]
  exact Nat.le_trans two (h.chain.relay_count h.live h.action h.kept h.out' ej)

theorem new_feed (hb : B ∈ k.G) (bc : B.conj = true) (hi : i ∈ k.X) (bi : B.reads i)
    (expense : k.d i ≠ 1 ∨ ∃ j, B.reads j ∧ j ≠ i ∧ (refs k.G k.o).count j ≤ 1) :
    NewFeed σ n q g H f i := by
  obtain ⟨A,ha,im⟩ := h.lift hb
  obtain ⟨e,ae,ei⟩ := Box.reads.preimage im bi
  have ac := (Box.of_image im).2.2.2.trans bc
  apply h.corrected h.max hi ha ac ae ei
  rintro rfl
  rcases expense with no|⟨j,bj,ne,le⟩
  · exact no (h.stayed hi ha ac ae im).1
  have := h.kept_partner ha im bc hi ae ei bj ne
  omega

theorem new_pair (hb : B ∈ k.G) (bc : B.conj = true) (hi : i ∈ k.X) (bi : B.reads i)
    (hj : j ∈ k.X) (bj : B.reads j) (ne : i ≠ j) (dj : k.d j = 1) :
    NewFeed σ n q g H f i := by
  apply h.new_feed hb bc hi bi
  rw [k.degree (List.mem_append_left _ hj)] at dj
  exact .inr ⟨j,bj,ne.symm,by omega⟩

theorem no_four (pf : PrivateFour τ k a i j u w A B) : False := by
  have nd := pf.nd
  simp only [List.nodup_cons,List.mem_cons] at nd
  have := h.two
    (h.new_pair pf.gate pf.conj pf.mem₁ pf.gq pf.mem₂ pf.gr (by grind) pf.degree₂)
    (h.new_pair pf.gate pf.conj pf.mem₂ pf.gr pf.mem₁ pf.gq (by grind) pf.degree₁)
    (h.new_pair pf.other pf.second pf.mem₃ pf.ti pf.mem₄ pf.tj (by grind) pf.degree₄)
  grind

/-! ## A corrected pair cannot occur in two different gates -/

theorem unique_and (hi : i ∈ k.X) (di : k.d i ≠ 1) (no : ¬Continuation g H f i)
    (hb : B ∈ k.G) (bc : B.conj = true) (bi : B.reads i)
    (hc : C ∈ k.G) (cc : C.conj = true) (ci : C.reads i) : B = C := by
  have one {B} (hb : B ∈ k.G) (bc : B.conj = true) (bi : B.reads i) :
      ∃ A ∈ H, A.image f = some B ∧ ∃ e, A.reads e ∧ Adjustable σ n q e := by
    obtain ⟨A,ha,im⟩ := h.lift hb
    obtain ⟨e,ae,ei⟩ := Box.reads.preimage im bi
    have ac := (Box.of_image im).2.2.2.trans bc
    have he := ae.refs ha n.o
    have hu := Classical.byContradiction fun off => no (h.via h.max hi he ei off)
    exact ⟨_,ha,im,_,ae,h.change hi he ei hu (by rintro rfl;exact di (h.stayed hi ha ac ae im).1)
      ⟨_,h.subG ha,ac,ae⟩⟩
  obtain ⟨A,ha,im,e,ae,adj⟩ := one hb bc bi
  obtain ⟨D,hd,id,u,du,adu⟩ := one hc cc ci
  have eq := (h.single_adjustment h.pack h.aux h.qp adj).2 adu
  subst u
  have le := (show PrivateWire n e from .inl adj.2.1).once
  have := List.count_pos_iff.mpr (ae.refs (h.subG ha) n.o)
  rw [(sole_of_count (o := n.o) (h.subG ha) ae (by omega)).only _ (h.subG hd) du] at id
  exact Option.some.inj (im.symm.trans id)

theorem twice (no : ¬LA k) (pa : PairedAt k A i j) : k.d i = 2 ∧ k.d j = 2 := by
  obtain ⟨ha,ac,hi,hj,ne,ai,aj⟩ := pa
  have obs := h.obstructed no
  apply (obs.same_degree ha ac hi hj ne ai aj).resolve_left
  rintro ⟨di,dj⟩
  obtain ⟨_,_,_,hc⟩ := obs.block hi ha ac ai
  obtain ⟨_,_,_,pf⟩ := hc.private_four di hj ne.symm aj dj
  exact h.no_four pf

theorem new_both (no : ¬LA k) (pa : PairedAt k A i j) :
    NewFeed σ n q g H f i ∧ NewFeed σ n q g H f j := by
  obtain ⟨di,dj⟩ := h.twice no pa
  obtain ⟨ha,ac,hi,hj,ne,ai,aj⟩ := pa
  exact ⟨h.new_feed ha ac hi ai (.inl (by omega)),h.new_feed ha ac hj aj (.inl (by omega))⟩

theorem same_gate (no : ¬LA k) (pa : PairedAt k A i j) (pb : PairedAt k B i j) : A = B := by
  obtain ⟨di,dj⟩ := h.twice no pa
  obtain ⟨ha,ac,hi,hj,ne,ai,aj⟩ := pa
  obtain ⟨hb,bc,_,_,_,bi,bj⟩ := pb
  by_cases hit : Continuation g H f i
  · exact h.unique_and hj (by omega) (fun hh => ne (h.one_reader hit hh)) ha ac aj hb bc bj
  exact h.unique_and hi (by omega) hit ha ac ai hb bc bi

end FrontStop

theorem Splice.control_sole (h : Splice σ τ n m k a q g p b f u i j A B w e)
    (pa : PairedAt n g q c) (ej : e = j) : Sole n.G n.o w A := by
  have start := h.starts ej
  obtain ⟨_,_,_,_,_,_,gi⟩ := (h.direct_shape pa ej).pair
  refine ⟨h.out h.xi,fun C hc cw => ?_⟩
  rcases h.reader hc cw h.xi with rfl | eq | st | fin
  · rcases h.arg.pair gi h.qi cw with rfl|rfl
    · have eq := h.xi;rw [h.mark] at eq;contradiction
    exact (h.one.resolve_right (fun he => he ej) rfl).elim
  · exact eq.1
  · exact (h.fit.run.chain.no_loop hc
      ((h.unique_start h.triangle.left h.triangle.left start (.inl st)).2 ▸ cw)).elim
  exact (h.direct_out start ej (fin.absorb _)).elim

end KnuthNet
