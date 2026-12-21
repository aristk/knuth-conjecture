import KnuthConjecture.Network.PairExterior

set_option autoImplicit false

/-! # Transferring differences through bypassed wires -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n k : Net} {x y : Bits} {X : List Nat} {r : Row}
    {q i j p : Nat} {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ : Nat} {W : List Nat}
    {G : Program} {P₀ : Nat → Prop}

def EqualFeed (n : Net) (g : Box) (f : Wiring) (x y : Bits) (j : Nat) : Prop :=
  n.v x j = n.v y j ∧ ∀ e ∈ refs (n.G.erase g) n.o, f e = some j → n.v x e = n.v y e

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem transfer (hx : otherFace σ n a q b x) (hy : otherFace σ n a q b y)
    (safe : ¬Continuation g (n.G.erase g) f j ∨
      n.v x g.dst = n.v y g.dst ∧ n.v x j = n.v y j)
    (hr : e ∈ refs (n.G.erase g) n.o) (ej : f e = some j) :
    xor (n.v x e) (n.v y e) = xor (n.v x j) (n.v y j) := by
  let R (l : Nat) := l ∈ refs (n.G.erase g) n.o → f l = some j →
    xor (n.v x l) (n.v y l) = xor (n.v x j) (n.v y j)
  refine h.chain.induct_wires (P := R) ?_ ?_ e (h.chain.cover _ hr) hr ej
  · intro l hl ref eq
    rcases List.mem_cons.mp hl with rfl|hu
    · rw [h.marked] at eq;contradiction
    exact (h.inlet hu ref eq).2.2.diff hx hy
  intro C hc ia ib ref eq
  have ih (l) (cl : C.reads l) (lj : f l = some j) :
      xor (n.v x l) (n.v y l) = xor (n.v x j) (n.v y j) := by
    have r := cl.refs hc n.o
    rcases cl with rfl|rfl
    · exact ia r lj
    exact ib r lj
  by_cases mark : ∃ l, C.reads l ∧ f l = none
  · obtain ⟨l,cl,el⟩ := mark
    obtain ⟨w,relay⟩ := h.relay hc cl el eq
    have val := ih _ relay.arg relay.send
    have ok := h.fit.run.sound _ (h.sub hc)
    rcases h.marks (cl.refs hc _) el with e|e
    · subst l
      have rep := h.repeat_of_ref (cl.refs hc _)
      have vq : n.v x q = n.v y q :=
        h.prim.same.agree hx.1 hy.1 ((hx.2 rep).trans (hy.2 rep).symm)
      have diff := (Box.xor_same ok (h.second hc cl).1 cl relay.arg relay.ne).diff hx.1 hy.1
      rw [← val]
      exact diff.trans (by
        rw [xor_exchange,vq];simp)
    subst l
    have ⟨vg,vj⟩ := safe.resolve_left fun no => no ⟨_,hc,cl,eq⟩
    have vw := bxor_false145 (val.trans (by simp [vj]))
    obtain ⟨_,tab⟩ := Box.table ok
    have cv : n.v x C.dst = n.v y C.dst := tab.agree hx.1 hy.1 (by
      rcases Box.inputs cl relay.arg relay.ne with ⟨a,b⟩|⟨b,a⟩ <;> rw [a,b,vg,vw])
    simp [cv,vj]
  have ok (l) (cl : C.reads l) := Option.ne_none_iff_exists'.mp
    (show f l ≠ none from fun e => mark ⟨_,cl,e⟩)
  obtain ⟨u,ca⟩ := ok _ (.inl rfl)
  obtain ⟨w,cb⟩ := ok _ (.inr rfl)
  have im : C.image f = some {C with a := u,b := w} := by simp [Box.image,ca,cb]
  rw [Option.some.inj ((h.destination hc im).symm.trans eq)]

variable (hx : otherFace σ n a q b x) (hy : otherFace σ n a q b y)
include hx hy

theorem feed (eq : n.v x j = n.v y j)
    (safe : n.v x g.dst = n.v y g.dst ∨ ¬Continuation g (n.G.erase g) f j) :
    EqualFeed n g f x y j := by
  refine ⟨eq,fun _ hr ej => bxor_false145 ((h.transfer hx hy ?_ hr ej).trans (by simp [eq]))⟩
  exact safe.symm.imp_right fun eg => ⟨eg,eq⟩

theorem gate_equal (hc : C ∈ k.G) (cj : C.reads j) (cw : C.reads w) (ne : j ≠ w)
    (fj : EqualFeed n g f x y j) (fw : EqualFeed n g f x y w) : n.v x C.dst = n.v y C.dst := by
  obtain ⟨M,hm,im⟩ := h.lift hc
  obtain ⟨ma,mb,md,_⟩ := Box.of_image im
  obtain ⟨_,tab⟩ := Box.table (h.fit.run.sound _ (h.sub hm))
  have side (l) (ml : M.reads l) {u} (cu : C.reads u) (lu : f l = some u) : n.v x l = n.v y l := by
    rcases cj.pair cw ne cu with e|e
    · exact fj.2 _ (ml.refs hm _) (e ▸ lu)
    exact fw.2 _ (ml.refs hm _) (e ▸ lu)
  rw [← md]
  exact tab.agree hx.1 hy.1 (by
    rw [side _ (.inl rfl) (.inl rfl) ma,side _ (.inr rfl) (.inr rfl) mb])

theorem triple_equal (hr : r ∈ k.R) (pe : r.Perm [j,e,w])
    (diff : xor (n.v x j) (n.v y j) = xor (n.v x w) (n.v y w)) :
    n.v x e = n.v y e := by
  have hr' := h.holds _ hr
  have perm := pe.trans (List.Perm.swap _ _ _)
  rw [show par n.v r = par n.v [e,j,w] from funext (fun z => par_perm perm (n.v z))] at hr'
  change Fixed _ (fun z => xor (n.v z e) (xor (n.v z j) (xor (n.v z w) false))) at hr'
  simp only [Bool.xor_false] at hr'
  have he : Same (otherFace σ n a q b) (n.port e) (fun z => xor (n.v z j) (n.v z w)) := hr'
  exact he.agree hx hy (bxor_false145 (by rw [xor_exchange,diff];simp))

theorem mixer_equal (mix : Mixer k j w e) (ne : j ≠ w)
    (fj : EqualFeed n g f x y j) (fw : EqualFeed n g f x y w) : n.v x e = n.v y e := by
  rcases mix with ⟨C,hc,rfl,cj,cw⟩|⟨r,hr,pe⟩
  · exact h.gate_equal hx hy hc cj cw ne fj fw
  exact h.triple_equal hx hy hr pe (by simp [fj.1,fw.1])

theorem mixer_flip (mix : Mixer k j w e) (ne : j ≠ w)
    (linear : ∀ M ∈ k.G, M.dst = e → M.reads j → M.reads w → M.conj = false)
    (nj : ¬Continuation g (n.G.erase g) f j) (nw : ¬Continuation g (n.G.erase g) f w)
    (diff : xor (n.v x j) (n.v y j) = xor (n.v x w) (n.v y w)) : n.v x e = n.v y e := by
  rcases mix with ⟨C,hc,rfl,cj,cw⟩|⟨r,hr,pe⟩
  · obtain ⟨M,hm,im⟩ := h.lift hc
    obtain ⟨ma,mb,md,mc⟩ := Box.of_image im
    have nd : M.a ≠ M.b := by
      intro eq
      rw [eq,mb] at ma
      have := Option.some.inj ma
      rcases Box.inputs cj cw ne with ⟨a,b⟩|⟨b,a⟩ <;> grind
    have tab := Box.xor_same (h.fit.run.sound _ (h.sub hm))
      (mc.trans (linear C hc rfl cj cw)) (.inl rfl) (.inr rfl) nd
    have side (l) (ml : M.reads l) {u} (cu : C.reads u) (lu : f l = some u) :
        xor (n.v x l) (n.v y l) = xor (n.v x w) (n.v y w) := by
      rcases cj.pair cw ne cu with eq|eq
      · exact (h.transfer hx hy (.inl nj) (ml.refs hm _) (eq ▸ lu)).trans diff
      exact h.transfer hx hy (.inl nw) (ml.refs hm _) (eq ▸ lu)
    rw [← md]
    exact tab.agree hx.1 hy.1 (bxor_false145 (by
      rw [xor_exchange,side _ (.inl rfl) (.inl rfl) ma,side _ (.inr rfl) (.inr rfl) mb];simp))
  exact h.triple_equal hx hy hr pe diff

end PairFlow

/-! ## Values of the two fragment outputs on the other face -/

namespace PairExterior
variable (h : PairExterior σ τ n a q i g p b k f X W A B P₀ G)
include h

theorem linear_pair (hm : g.dst ∈ refs G n.o) (pa : PairedAt k A j w)
    (pj : P₀ j) (pw : P₀ w) (ne : e ≠ A.dst) :
    ∀ M ∈ k.G, M.dst = e → M.reads j → M.reads w → M.conj = false := by
  intro M hc md mj mw
  apply Bool.eq_false_iff.mpr
  intro mc
  have ⟨hj,hw,jw,_⟩ := pa.2.2
  exact (h.duplicate pa ⟨hc,mc,hj,hw,jw,mj,mw⟩
    (fun eq => ne (md.symm.trans (congrArg Box.dst eq.symm)))).1.elim
    (h.clear hm pj) (h.clear hm pw)

theorem last_primary (hm : g.dst ∈ refs G n.o) (sh : PairedShape τ k a u j w c e l₁ A B)
    (pj : P₀ j) (pw : P₀ w) (ne : e ≠ A.dst) : l₁ = c := by
  rcases sh.route with eq|⟨⟨M,hc,md,mc,mj,mw⟩,_⟩
  · exact eq
  have := h.linear_pair hm sh.pair pj pw ne _ hc md mj mw
  exact (Bool.noConfusion (mc.symm.trans this))

theorem equal_outputs (hx : otherFace σ n a q b x) (hy : otherFace σ n a q b y)
    (hg : n.v x g.dst = n.v y g.dst ∨ g.dst ∈ refs G n.o)
    (same : ∀ l ∈ k.X, a l ∈ X → x (a l) = y (a l)) :
    n.v x A.dst = n.v y A.dst ∧ n.v x B.dst = n.v y B.dst := by
  have on (l) (pl : P₀ l) (eq : n.v x l = n.v y l) : EqualFeed n g f x y l :=
    h.feed hx hy eq (hg.imp_right fun hm => h.clear hm pl)
  have read (l) (hl : l ∈ k.X) (al : a l ∈ X) : EqualFeed n g f x y l :=
    on _ (h.region.mem _ hl al) ((h.reads _ (h.old hl).1).2.agree hx.1 hy.1 (same _ hl al))
  have mixed {j w e} (mix : Mixer k j w e) (ne : j ≠ w) (pj : P₀ j) (ea : e ≠ A.dst)
      (be : B.reads e) (fj : EqualFeed n g f x y j) (fw : EqualFeed n g f x y w) :
      EqualFeed n g f x y e := on e (h.region.mixed mix pj ea
        (fun eq => h.eq.opt.run.chain.no_loop h.ends.2.1 (eq ▸ be))) (h.mixer_equal hx hy mix ne fj fw)
  cases h.piece with
  | four pf =>
    have nd := pf.nd
    simp at nd
    exact ⟨h.gate_equal hx hy pf.gate pf.gq pf.gr (by grind)
      (read _ pf.mem₁ (by simp)) (read _ pf.mem₂ (by simp)),
      h.gate_equal hx hy pf.other pf.ti pf.tj (by grind)
      (read _ pf.mem₃ (by simp)) (read _ pf.mem₄ (by simp))⟩
  | @selector u j w c e A B sel =>
    have fj := read _ sel.input (by simp)
    have fw := read _ sel.left (by simp)
    have fe := mixed sel.mixer sel.qi (h.region.mem _ sel.input (by simp))
      (fun eq => h.eq.opt.run.chain.no_loop sel.gate (eq ▸ sel.control)) sel.test fj fw
    exact ⟨h.gate_equal hx hy sel.gate sel.control sel.arg sel.xq fe fj,
      h.gate_equal hx hy sel.other sel.test sel.partner sel.xj fe (read _ sel.right (by simp))⟩
  | @pair u j w c e l A B sh ne _ _ =>
    obtain ⟨ha,_,hj,hw,jw,aj,aw⟩ := sh.pair
    have fj := read _ hj (by simp)
    have fw := read _ hw (by simp)
    have fc := read _ sh.right (by simp)
    have pj := h.region.mem _ hj (by simp)
    have pw := h.region.mem _ hw (by simp)
    have fe := mixed sh.mixer jw pj ne sh.tx fj fw
    have va := h.gate_equal hx hy ha aj aw jw fj fw
    refine ⟨va,h.gate_equal hx hy sh.gate sh.tx sh.ty sh.xy fe ?_⟩
    by_cases lc : l = c
    · exact lc.symm ▸ fc
    have eg := hg.resolve_right fun hm => lc (h.last_primary hm sh pj pw ne)
    obtain ⟨_,M,hm,_,md,ma,mc⟩ := sh.route.resolve_left lc
    have ac : A.dst ≠ c := fun eq => h.eq.fit.run.chain.sep (List.mem_append_left _ sh.right)
      (mem_ids.mpr ⟨_,ha,eq⟩)
    rw [← md]
    exact h.feed hx hy (h.gate_equal hx hy hm ma mc ac (h.feed hx hy va (.inl eg)) fc) (.inl eg)

end PairExterior

end KnuthNet
