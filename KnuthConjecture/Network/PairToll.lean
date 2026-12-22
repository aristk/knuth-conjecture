import KnuthConjecture.Network.FaceTriple
import KnuthConjecture.Network.PhaseChange

set_option autoImplicit false

/-! # The cost of changing the selected pair of signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart Three

/-- An ordinary program on an affine face, obtained by transmitting
    signals, blocking gates and pruning unused gates and inputs. -/
structure Passage (σ τ : State145) (n m : Net) where
  l : Signal11
  b : Bool
  face : Face σ τ l b
  a : Nat → Nat
  d : Nat → Nat
  opt : Opt σ.Dom (target σ) (Input σ) n
  large : 20 ≤ phi11 σ
  reads : Reads σ n a
  eq : Equality τ m d
  before : n.Y = []
  after : m.Y = []
  val : m.v = n.v
  f : Wiring
  X : List Nat
  sub : X ⊆ n.X
  keep : m.X ⊆ X
  identity : ∀ i ∈ X, f i = some i
  arrive : Arrives f n.X X
  faithful : Faithful τ.Dom n.v f (n.X ++ ids n.G)
  output : f n.o = some m.o
  P : List Nat
  L : List Nat
  K : List Nat
  pay : Payment f n.G m.G X m.X P L K

namespace Passage

variable {σ τ : State145} {n m : Net} {u v i j r s q t p : Nat} {x y z : Bits}

theorem chain (h : Passage σ τ n m) : Chain n.X n.G n.o := by
  simpa [Net.U,h.before] using h.opt.run.chain

theorem chain' (h : Passage σ τ n m) : Chain m.X m.G m.o := by
  simpa [Net.U,h.after] using h.eq.opt.run.chain

theorem label (h : Passage σ τ n m) (hq : q ∈ m.X) :
    Same τ.Dom (n.port q) (coord (h.d q)) := by
  rw [Net.port,← h.val]
  exact (h.eq.reads q hq).2

theorem old_label (h : Passage σ τ n m) (hq : q ∈ n.X) :
    Same τ.Dom (n.port q) (coord (h.a q)) :=
  (h.reads q hq).2.restrict h.face.sub.dom

theorem injective (h : Passage σ τ n m) (hp : p ∈ n.X) (hq : q ∈ n.X)
    (he : h.a p = h.a q) : p = q :=
  h.reads.injective h.opt (nonconstant h.face.inst (by have := h.large; omega)) hp hq he

theorem original (h : Passage σ τ n m) (hg : Group τ m.X h.d m.G m.o u i j)
    (hq : q ∈ m.X) (he : h.d q = i) : h.a q = i := by
  have ha := h.label hq
  rw [he] at ha
  have hu := h.sub (h.keep hq)
  exact h.face.singleton (hg.direct.rel.perm (.swap _ _ _))
    (real_of_mem h.face.inst (h.reads _ hu).1) ((h.old_label hu).symm.trans ha)

theorem direct (h : Passage σ τ n m) (hg : Group τ m.X h.d m.G m.o u i j)
    (hq : q ∈ m.X) (he : h.d q = i) (t) (ht : t ∈ n.X) (hf : h.f t = some q) : t = q := by
  have hh := h.faithful t (List.mem_append_left _ ht)
  rw [hf] at hh
  have ha := h.label hq
  rw [he] at ha
  have eq := h.face.singleton (hg.direct.rel.perm (.swap _ _ _))
    (real_of_mem h.face.inst (h.reads _ ht).1) ((h.old_label ht).symm.trans (hh.trans ha))
  exact h.injective ht (h.sub (h.keep hq)) (eq.trans (h.original hg hq he).symm)

theorem charge_unread (h : Passage σ τ n m) (hg : Group τ m.X h.d m.G m.o u i j)
    (hq : q ∈ n.X) (he : h.a q = u) : q ∈ h.X ∧ 2 ≤ h.K.count q := by
  have ha := h.old_label hq
  rw [he] at ha
  have hb := h.faithful q (List.mem_append_left _ hq)
  have hu := hg.direct.rel.real _ (by simp : u ∈ [u,i,j])
  cases hf : h.f q with
  | none =>
    rw [hf] at hb
    exact (coord_varies h.face.sub.inst (h.face.clean.normal.realSub _ hu)
      (ha.symm.fixed (hb.fixed (Fixed.const _ _)))).elim
  | some t =>
    rw [hf] at hb
    have ht := h.arrive _ hq _ hf
    have ht' := h.sub ht
    have eq := h.face.singleton hg.direct.rel (real_of_mem h.face.inst (h.reads _ ht').1)
      ((h.old_label ht').symm.trans (hb.symm.trans ha))
    have hq' := h.injective ht' hq (eq.trans he.symm)
    subst t
    refine ⟨ht,h.pay.unused _ ht ?_⟩
    intro hm
    have hd := h.eq.read_real (List.mem_map.mpr ⟨q,hm,rfl⟩)
    have eu := h.face.singleton hg.direct.rel (h.face.old _ hd)
      ((h.label hm).symm.trans ha)
    exact hg.unread (List.mem_map.mpr ⟨q,hm,eu⟩)

theorem diff_label (h : Passage σ τ n m) (ht : t ∈ m.X) (hx : τ.Dom x) (hy : τ.Dom y) :
    n.v x t ≠ n.v y t ↔ x (h.d t) ≠ y (h.d t) :=
  ⟨fun ne he => ne ((h.label ht).agree hx hy he),
   fun ne he => ne ((h.label ht).symm.agree hx hy he)⟩

theorem out (h : Passage σ τ n m) (hx : τ.Dom x) (hy : τ.Dom y)
    (he : target σ x ≠ target σ y) : n.v x m.o ≠ n.v y m.o := by
  have sub := restriction_of_sub (inst11_of_inst37 h.face.inst) h.face.sub
  rw [← h.val]
  intro eq
  apply he
  rw [← (sub _ hx).2,← (sub _ hy).2]
  exact h.eq.opt.run.result.agree hx hy eq

theorem switch (h : Passage σ τ n m) (hg : Group τ m.X h.d m.G m.o u i j)
    (ht : Mobile σ h.l v r s) (ha : KnuthChart.Apart u i j v r s)
    (hp : p ∈ m.X) (hq : q ∈ m.X) (hpi : h.d p = i) (hqj : h.d q = j)
    (hu : u ∉ n.X.map h.a) : p ∈ h.P ∨ q ∈ h.L := by
  have g := h.face.mobile hg.direct
  have hi := h.face.inst
  have hl := h.face.linear
  have base' : ∃ x, σ.Dom x ∧ h.l x = h.b := ⟨_,(h.face.dom _).mp (base τ)⟩
  obtain ⟨x,a,hx,he,hm,ex,oa⟩ := g.visible ht hi hl ha base'
  obtain ⟨z,c,hz,he',hc,_,oc⟩ := (g.turn hl).visible ht hi hl ha.turn base'
  obtain ⟨y,d,hy,hy',hd,ey,od⟩ := g.visible ht hi hl ha (h.face.other hg.direct.rel)
  have x0 := (h.face.dom _).mpr ⟨hx,he⟩
  have x1 := (h.face.dom _).mpr (hm.translate hl hx he)
  have z0 := (h.face.dom _).mpr ⟨hz,he'⟩
  have z1 := (h.face.dom _).mpr (hc.translate hl hz he')
  have y1 := (hd.translate hl hy hy').1
  have hs : Sound τ.Dom n.v m.G := h.val ▸ h.eq.opt.run.sound
  have hf : Faithful τ.Dom n.v h.f (refs n.G n.o) :=
    fun t ht => h.faithful t (h.chain.cover _ ht)
  have hv := h.original hg hp hpi
  have hw := h.original hg.swap hq hqj
  have hp' := h.sub (h.keep hp)
  have hq' := h.sub (h.keep hq)
  have hj : i ∈ σ.Re := g.real.2.1
  have hdn := g.distinct
  have hf' := nonconstant h.face.clean (by have := h.eq.large; omega)
  have unique {r s} (hr : r ∈ m.X) (hs : s ∈ m.X) :=
    h.eq.reads.injective h.eq.opt hf' hr hs
  have heq : y i ≠ x i := h.face.phase hg.direct.rel x0 hy hy' ex ey
  refine h.pay.route.switch h.chain h.opt.run.sound h.chain' hs h.output hf
    (h.direct hg hp hpi) h.face.sub.dom (hg.gate _ hp _ hq hpi hqj) x0 x1 z0 z1 hy y1
    ?_ ?_ ?_ (h.out x0 x1 oa) (h.out z0 z1 oc)
    (fun e => od (h.opt.run.result.agree hy y1 e)) ?_ ?_ ?_ hp hq
  · intro t hmem hne
    have hh := (h.diff_label hmem x0 x1).mp hne
    apply unique hmem hq
    rw [hqj]
    apply Classical.byContradiction
    intro hn
    have ht := h.eq.read_real (List.mem_map.mpr ⟨t,hmem,rfl⟩)
    have htu : h.d t ≠ u := fun e => hg.unread (List.mem_map.mpr ⟨_,hmem,e⟩)
    exact hh (by simp [xorDir,hm.rest _ (h.face.old _ ht) hn htu])
  · intro t hmem
    rw [h.diff_label hmem z0 z1]
    constructor
    · intro he
      apply Classical.byContradiction
      intro hn
      obtain ⟨a,b⟩ := not_or.mp hn
      have ht := h.eq.read_real (List.mem_map.mpr ⟨t,hmem,rfl⟩)
      have hti : h.d t ≠ i := fun e => a (unique hmem hp (e.trans hpi.symm))
      have htj : h.d t ≠ j := fun e => b (unique hmem hq (e.trans hqj.symm))
      exact he (by simp [xorDir,hc.rest _ (h.face.old _ ht) htj hti])
    rintro (rfl | rfl) <;> simp [xorDir,hpi,hqj,hc.first,hc.second]
  · intro t hmem hne
    have hti : h.a t = j := by
      apply Classical.byContradiction
      intro hti
      have htu : h.a t ≠ u := fun e => hu (List.mem_map.mpr ⟨_,hmem,e⟩)
      have ht := real_of_mem hi (h.reads _ hmem).1
      exact hne ((h.reads _ hmem).2.agree hy y1 (by simp [coord,xorDir,hd.rest _ ht hti htu]))
    rw [h.injective hmem hq' (hti.trans hw.symm),h.identity _ (h.keep hq)]
  · exact (h.label hp).agree x0 x1 (by
      simp [coord,xorDir,hpi,hm.rest _ hj hdn.2.2 hdn.1])
  · intro e
    have hh := (h.reads p hp').2.symm.agree hy hx e
    exact heq (by simpa [coord,hv] using hh)
  exact (h.reads p hp').2.agree hy y1 (by
    simp [coord,xorDir,hv,hd.rest _ hj hdn.2.2 hdn.1])

#print axioms switch


theorem group (h : Passage σ τ n m) (hg : Group τ m.X h.d m.G m.o u i j)
    (ht : Mobile σ h.l v r s) (ha : KnuthChart.Apart u i j v r s) :
    ∃ W : List Nat, W.Nodup ∧ (∀ p ∈ W, h.a p ∈ [u,i,j]) ∧
      2 ≤ (W.map (fun p => h.K.count p)).sum := by
  by_cases hu : u ∈ n.X.map h.a
  · obtain ⟨p,hp,he⟩ := List.mem_map.mp hu
    exact ⟨[p], by simp, by simp [he], by simpa using (h.charge_unread hg hp he).2⟩
  obtain ⟨p,hp,hpi⟩ := List.mem_map.mp hg.first
  obtain ⟨q,hq,hqj⟩ := List.mem_map.mp hg.second
  have hn : p ≠ q := fun e => (h.face.mobile hg.direct).distinct.2.2
    (hpi.symm.trans ((congrArg _ e).trans hqj))
  have hl := h.switch hg ht ha hp hq hpi hqj hu
  have hr := h.switch hg.swap ht ha.swap hq hp hqj hpi hu
  have hk := h.pay.two (h.keep hp) (h.keep hq) hl hr
  exact ⟨[p,q], by simp [hn], by simp [h.original hg hp hpi,h.original hg.swap hq hqj],
    by simpa using hk⟩

theorem four (h : Passage σ τ n m) (hg : Group τ m.X h.d m.G m.o u i j)
    (ht : Group τ m.X h.d m.G m.o v r s) (ha : KnuthChart.Apart u i j v r s) :
    4 + m.G.length + m.X.length ≤ n.G.length + h.X.length := by
  obtain ⟨W,hw,sw,cw⟩ := h.group hg (h.face.mobile ht.direct) ha
  obtain ⟨V,hv,sv,cv⟩ := h.group ht (h.face.mobile hg.direct) ha.symm
  have hn : (W ++ V).Nodup := List.nodup_append.mpr ⟨hw,hv,fun p hp q hq e =>
    ha _ (sw p hp) _ (sv q hq) (congrArg h.a e)⟩
  have hh := List.length_filter_le (W ++ V).contains h.K
  rw [← count_over_subset hn,List.map_append,List.sum_append] at hh
  have := h.pay.total
  omega

theorem three (h : Passage σ τ n m) (hk : τ.Re.length + 3 = 2 * τ.Fp.length) :
    4 + m.G.length + m.X.length ≤ n.G.length + h.X.length := by
  have hr : m.R = [] := List.eq_nil_of_length_eq_zero (by
    have := h.eq.opt.run.lin.square.size
    rwa [h.after,List.length_nil] at this)
  obtain ⟨u,v,i,j,r,s,hg,ht,shape⟩ := classified h.eq hk h.after hr
  apply h.four hg ht
  have hn := h.face.clean.normal.Renodup
  have nodup : [u,v,i,j,r,s].Nodup := by
    rcases shape with ⟨t,hp,hb,_⟩ | ⟨w,d,t,hp,hb,_⟩
    · have h' := (hp.trans ((hb.cons _).cons _)).nodup_iff.mp hn
      exact (List.nodup_append.mp (show ([u,v,i,j,r,s] ++ [t]).Nodup from h')).1
    have hp' := hp.trans (((hb.cons _).cons _).cons _)
    have h' := (hp'.trans
      ((List.Perm.cons _ (List.Perm.cons _ (List.perm_middle (l₁ := [i,j,r,s])).symm)))).nodup_iff.mp hn
    exact (List.nodup_append.mp (show ([u,v,i,j,r,s] ++ [w,d,t]).Nodup from h')).1
  have eq : [u,v,i,j,r,s].Perm ([u,i,j] ++ [v,r,s]) :=
    (List.perm_middle (l₁ := [i,j])).symm.cons u
  exact (List.nodup_append.mp (eq.nodup_iff.mp nodup)).2.2

#print axioms three


end Passage
end KnuthNet
