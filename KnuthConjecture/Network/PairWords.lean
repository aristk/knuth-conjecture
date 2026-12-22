import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.PairTransfer

set_option autoImplicit false

/-! # Choosing two assignments with a common output coordinate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n k : Net} {x y : Bits} {X P T : List Nat} {R : Rows}
    {q i j p : Nat} {b : Bool} {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e : Nat}
    {W : List Nat} {G L : Program} {δ ε θ ν : Bool} {P₀ : Nat → Prop}

abbrev Setting (σ : State145) (q : Nat) (b : Bool) (X P : List Nat) : Domain :=
  AtPattern σ (q::X) (!(xor (σ.sign q) b)) P

def CommonBit (σ : State145) (q : Nat) (b : Bool) (X P : List Nat) (s : Sig) :=
  ∀ ⦃x y⦄, Setting σ q b X [] x → Setting σ q b X P y → s x = s y

structure PairChoice (σ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (b : Bool) (X : List Nat) (A B : Box) (G : Program) (P : List Nat) : Prop where
  pattern : Pattern (a q::X) P
  ne : P ≠ []
  active : n.d q = 2 → a q ∉ P
  first : A.dst ∈ refs G n.o
  second : B.dst ∈ refs G n.o
  common : CommonBit σ (a q) b X P (n.port A.dst) ∨ CommonBit σ (a q) b X P (n.port B.dst)
  extra : g.dst ∈ refs G n.o → (a q ∉ P ∧ a i ∉ P) ∨
    CommonBit σ (a q) b X P (n.port A.dst) ∧ CommonBit σ (a q) b X P (n.port B.dst)

theorem Setting.active (hx : Setting σ q b X P x) (off : q ∉ P) : x q = !b := by
  have eq := hx.2 _ List.mem_cons_self
  cases h : σ.sign q <;> simpa [signBit,xorDir,paint,off,h] using eq

theorem Setting.delta (hx : Setting σ q b X P x) (hy : Setting σ q b X T y)
    (hl : j ∈ X) :
    xor (x j) (y j) = xor (decide (j ∈ P)) (decide (j ∈ T)) := by
  have ix := hx.2 j (List.mem_cons_of_mem _ hl)
  have iy := hy.2 j (List.mem_cons_of_mem _ hl)
  unfold signBit xorDir at ix iy
  have eq : xor (xor (σ.sign j) (x j)) (xor (σ.sign j) (y j)) =
      xor (paint (!(xor (σ.sign q) b)) P j) (paint (!(xor (σ.sign q) b)) T j) := by rw [ix,iy]
  rw [xor_exchange] at eq
  by_cases a : j ∈ P <;> by_cases c : j ∈ T <;> simpa [paint,a,c] using eq

theorem Setting.same (hx : Setting σ q b X P x) (hy : Setting σ q b X T y)
    (hl : j ∈ X) (iff : j ∈ P ↔ j ∈ T) : x j = y j :=
  bxor_false145 ((hx.delta hy hl).trans (by simp [iff]))

theorem Setting.on_face (hx : Setting σ (a q) b X P x) (off : n.d q = 2 → a q ∉ P) :
    otherFace σ n a q b x := ⟨hx.1,fun e => hx.active (off e)⟩

variable {P₀ : Nat → Prop}
namespace PairExterior
variable (h : PairExterior σ τ n a q i g p b k f X W A B P₀ G)
include h

theorem first_equal (hx : σ.Dom x) (hy : σ.Dom y)
    (hq : x (a q) = y (a q)) (hi : x (a i) = y (a i)) : n.v x g.dst = n.v y g.dst := by
  have vq : n.v x q = n.v y q := h.prim.same.agree hx hy hq
  have vi : n.v x i = n.v y i := (h.reads _ h.other).2.agree hx hy hi
  obtain ⟨_,tab⟩ := Box.table (h.fit.run.sound _ h.gate)
  exact tab.agree hx hy (by
    rcases Box.inputs h.arg h.partner h.ne with ⟨a,b⟩|⟨b,a⟩ <;> rw [a,b,vq,vi])

theorem stable (hx : Setting σ (a q) b X P x) (hy : Setting σ (a q) b X P y)
    (off : n.d q = 2 → a q ∉ P) :
    n.v x g.dst = n.v y g.dst ∧ n.v x A.dst = n.v y A.dst ∧ n.v x B.dst = n.v y B.dst := by
  have hq : x (a q) = y (a q) := Bool.xor_right_inj.mp
    ((hx.2 _ List.mem_cons_self).trans (hy.2 _ List.mem_cons_self).symm)
  have eg := h.first_equal hx.1 hy.1 hq (hx.same hy h.fiveSigns.member Iff.rfl)
  exact ⟨eg,h.equal_outputs (hx.on_face off) (hy.on_face off) (.inl eg)
    (fun _ _ hl => hx.same hy hl Iff.rfl)⟩

theorem word (hp : Pattern (a q::X) P) (off : a q ∉ P) :
    ∃ δ ε, ∀ x, Setting σ (a q) b X P x → n.v x A.dst = δ ∧ n.v x B.dst = ε := by
  obtain ⟨z,hz,_⟩ := h.fiveSigns.pattern hp (base τ)
  exact ⟨_,_,fun x hx => (h.stable hx hz (fun _ => off)).2⟩

theorem distinguish (hm : g.dst ∉ refs G n.o)
    (hp : Pattern (a q::X) P) (ht : Pattern (a q::X) T) (off : a q ∉ P) (off' : a q ∉ T)
    (ne : P.length ≠ T.length)
    (v : ∀ x, Setting σ (a q) b X P x → n.v x A.dst = δ ∧ n.v x B.dst = ε)
    (w : ∀ x, Setting σ (a q) b X T x → n.v x A.dst = θ ∧ n.v x B.dst = ν) :
    ¬((A.dst ∈ refs G n.o → δ = θ) ∧ (B.dst ∈ refs G n.o → ε = ν)) := by
  rintro ⟨av,bv⟩
  have diff (d : Bool) : patternShift d P % 3 ≠ patternShift d T % 3 := by
    have := hp.even
    have := ht.even
    cases d <;> simp [patternShift,signZ] <;> omega
  obtain ⟨x,y,hx,hy,rest,sep⟩ := h.fiveSigns.separates hp ht (diff _)
  have eq := (Setting.active hx off).trans (Setting.active hy off').symm
  obtain ⟨ax,bx⟩ := v _ hx
  obtain ⟨ay',by'⟩ := w _ hy
  refine sep (h.agree hx.1 hy.1 eq ?_ (fun r => (hm r).elim)
    (fun r => ax.trans ((av r).trans ay'.symm)) (fun r => bx.trans ((bv r).trans by'.symm)))
  intro l hl outside
  rcases h.fiveSigns.split hl with e|e
  · rw [(List.mem_cons.mp e).resolve_right outside,eq]
  exact rest _ e

omit h in
private theorem three_words {L R : Prop} {a b c d e f : Bool}
    (ab : ¬((L → a = c) ∧ (R → b = d))) (ac : ¬((L → a = e) ∧ (R → b = f)))
    (bc : ¬((L → c = e) ∧ (R → d = f))) :
    L ∧ R ∧ ((a = c ∨ b = d) ∨ (a = e ∨ b = f)) := by
  have two : ∀ x y z : Bool, x = y ∨ x = z ∨ y = z := by
    intro x y z
    by_cases h : x = y
    · exact .inl h
    by_cases e : x = z
    · exact .inr (.inl e)
    exact .inr (.inr (same_other (Ne.symm e) (Ne.symm h)))
  have := two a c e
  have := two b d f
  grind

theorem internal (hm : g.dst ∉ refs G n.o) : ∃ P, PairChoice σ n a q i g b X A B G P := by
  have off := (List.nodup_cons.mp h.fiveSigns.names).1
  have nd := (List.nodup_cons.mp h.fiveSigns.names).2
  obtain ⟨T,ht,two,short⟩ : ∃ T, Pattern (a q::X) T ∧ T.length = 2 ∧ a q ∉ T := by
    obtain ⟨r,s,t,u,eq,_⟩ := h.fiveSigns.four
    rw [eq] at nd off ⊢
    simp at nd off
    exact ⟨[r,s],.two (by simp) (by simp) (by grind),rfl,by simp;grind⟩
  have big : Pattern (a q::X) X :=
    ⟨nd,fun _ e => List.mem_cons_of_mem _ e,.inr (.inr h.fiveSigns.size)⟩
  obtain ⟨a₁,a₂,va⟩ := h.word (.nil _) (by simp)
  obtain ⟨b₁,b₂,vb⟩ := h.word ht short
  obtain ⟨c₁,c₂,vc⟩ := h.word big off
  have sz := h.fiveSigns.size
  obtain ⟨ha,hb,common⟩ := three_words
    (h.distinguish hm (.nil _) ht (by simp) short (by simp [two]) va vb)
    (h.distinguish hm (.nil _) big (by simp) off (by simp [sz]) va vc)
    (h.distinguish hm ht big short off (by omega) vb vc)
  have make {P : List Nat} {d e : Bool} (hp : Pattern (a q::X) P) (ne : P ≠ [])
      (away : a q ∉ P) (word : ∀ x, Setting σ (a q) b X P x → n.v x A.dst = d ∧ n.v x B.dst = e)
      (share : a₁ = d ∨ a₂ = e) : PairChoice σ n a q i g b X A B G P := by
    refine ⟨hp,ne,fun _ => away,ha,hb,?_,fun seen => (hm seen).elim⟩
    exact share.imp (fun eq _ _ x y => (va _ x).1.trans (eq.trans (word _ y).1.symm))
      (fun eq _ _ x y => (va _ x).2.trans (eq.trans (word _ y).2.symm))
  rcases common with s|s
  · exact ⟨T,make ht (by intro eq;rw [eq] at two;contradiction) short vb s⟩
  exact ⟨X,make big (by intro eq;rw [eq] at sz;contradiction) off vc s⟩

end PairExterior

/-! ## Both fragment outputs are visible when the first AND is visible -/

namespace PairExterior
variable (h : PairExterior σ τ n a q i g p b k f X W A B P₀ G)
include h

theorem section_agree (hx : τ.Dom x) (hy : τ.Dom y)
    (same : ∀ l ∈ τ.Re, l ∉ X → x l = y l)
    (ha : A.dst ∈ refs G n.o → n.v x A.dst = n.v y A.dst)
    (hb : B.dst ∈ refs G n.o → n.v x B.dst = n.v y B.dst) : target τ x = target τ y := by
  obtain ⟨dx,xq⟩ := (h.face.dom _).mp hx
  obtain ⟨dy,yq⟩ := (h.face.dom _).mp hy
  have eq : x (a q) = y (a q) := xq.trans yq.symm
  apply (sub_target h.fit.inst h.face.sub).agree hx hy
  refine h.agree dx dy eq ?_ (fun _ => h.fixed.eq hx hy) ha hb
  intro l hl off
  by_cases ne : l = a q
  · rw [ne,eq]
  exact same _ ((h.cut.real _).mpr ⟨hl,ne⟩) off

theorem blocking (hc : C ∈ k.G) (cc : C.conj = true) (hj : j ∈ k.X) (cj : C.reads j) :
    ∃ d, Fixed (fun x => τ.Dom x ∧ signBit τ x (a j) = d) (n.port C.dst) := by
  obtain ⟨t,fix⟩ := Box.blocked_value (h.eq.opt.run.sound _ hc) cc cj
  obtain ⟨b,eq⟩ := h.eq.reads.phase_sign hj
  refine ⟨xor b t,?_⟩
  rw [h.val] at fix eq
  exact fix.restrict fun x hx => ⟨hx.1,by rw [eq _ hx.1,hx.2];simp⟩

theorem visible (hm : g.dst ∈ refs G n.o) : A.dst ∈ refs G n.o ∧ B.dst ∈ refs G n.o := by
  obtain ⟨u,w,c,j,eq,hf,hc,hj,ac,bc,aj,bc'⟩ :
      ∃ u w c j, X = [u,w,a c,a j] ∧ IndependentFour τ u w (a c) (a j) ∧ c ∈ k.X ∧ j ∈ k.X ∧
        A.conj = true ∧ B.conj = true ∧ A.reads j ∧ B.reads c := by
    cases h.piece with
    | four pf =>
      exact ⟨_,_,_,_,rfl,pf.group,pf.mem₄,pf.mem₁,pf.conj,pf.second,pf.gq,pf.tj⟩
    | selector sel =>
      exact ⟨_,_,_,_,rfl,sel.group,sel.right,sel.input,sel.first,sel.second,sel.arg,sel.partner⟩
    | pair sh ne _ _ =>
      have ⟨ha,ac,hj,hw,_,aj,_⟩ := sh.pair
      have lc := h.last_primary hm sh (h.region.mem _ hj (by simp))
        (h.region.mem _ hw (by simp)) ne
      exact ⟨_,_,_,_,rfl,sh.group,sh.right,hj,ac,sh.conj,aj,lc ▸ sh.ty⟩
  subst X
  obtain ⟨d,hd⟩ := h.blocking h.ends.1 ac hj aj
  obtain ⟨e,he⟩ := h.blocking h.ends.2.1 bc hc bc'
  constructor
  · apply Classical.byContradiction
    intro no
    obtain ⟨x,y,hx,hy,same,_,xb,_,_,yb,_,sep⟩ := hf.realize h.cut.clean
      h.fiveSigns.large true e true false e false
    have := sep (h.section_agree hx hy same (fun r => (no r).elim)
      (fun _ => he.eq ⟨hx,xb⟩ ⟨hy,yb⟩))
    rw [fourSum.major,fourSum.major] at this
    simp [major,signZ] at this
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,hx,hy,same,_,_,xa,_,_,ya,sep⟩ := hf.realize h.cut.clean
    h.fiveSigns.large true true d false false d
  have := sep (h.section_agree hx hy same (fun _ => hd.eq ⟨hx,xa⟩ ⟨hy,ya⟩)
    (fun r => (no r).elim))
  rw [fourSum.major,fourSum.major] at this
  simp [major,signZ] at this

theorem private_choice (hm : g.dst ∈ refs G n.o) (one : n.d q = 1) :
    PairChoice σ n a q i g b X A B G [a q,a i] := by
  have off (l) (hl : l ∈ k.X) : a l ∉ [a q,a i] := by
    obtain ⟨hl',nq⟩ := h.old hl
    have ni : l ≠ i := by
      rcases h.form with ⟨two,_⟩|⟨_,_,_,_,join,pr⟩
      · omega
      obtain ⟨mem,ne⟩ := pr.primary hl
      exact (join.old mem ne.symm).2.2
    have inj {i j : Nat} := h.reads.injective (i := i) (j := j) h.opt (nonconstant h.inst (by have := h.big;omega))
    simp [show a l ≠ a q from fun e => nq (inj hl' h.prim.input e),
      show a l ≠ a i from fun e => ni (inj hl' h.other e)]
  have ok : n.d q = 2 → a q ∉ [a q,a i] := by omega
  have same {x y} (hx : Setting σ (a q) b X [] x) (hy : Setting σ (a q) b X [a q,a i] y) :=
    h.equal_outputs (hx.on_face (by simp)) (hy.on_face ok) (.inr hm)
      (fun l hl mem => hx.same hy mem (by simp [off l hl]))
  obtain ⟨ha,hb⟩ := h.visible hm
  exact ⟨.two List.mem_cons_self (List.mem_cons_of_mem _ h.fiveSigns.member)
    (h.fiveSigns.ix h.fiveSigns.member).2.symm,by simp,ok,ha,hb,
    .inl (fun _ _ x y => (same x y).1),fun _ => .inr
      ⟨fun _ _ x y => (same x y).1,fun _ _ x y => (same x y).2⟩⟩

/-! ## A common coordinate with the first two primary signs fixed -/

variable (hm : g.dst ∈ refs G n.o)
include hm

theorem of_common (hj : j ∈ X) (hw : w ∈ X) (ne : j ≠ w) (away : a i ∉ [j,w])
    (same : CommonBit σ (a q) b X [j,w] (n.port A.dst) ∨
      CommonBit σ (a q) b X [j,w] (n.port B.dst)) :
    PairChoice σ n a q i g b X A B G [j,w] := by
  obtain ⟨ha,hb⟩ := h.visible hm
  have off : a q ∉ [j,w] := by simp [(h.fiveSigns.ix hj).2.symm,(h.fiveSigns.ix hw).2.symm]
  exact ⟨.two (List.mem_cons_of_mem _ hj) (List.mem_cons_of_mem _ hw) ne,by simp,
    fun _ => off,ha,hb,same,fun _ => .inl ⟨off,away⟩⟩

theorem unflipped (hx : Setting σ (a q) b X [] x) (hy : Setting σ (a q) b X P y)
    (off : a q ∉ P) (hj : j ∈ k.X) (mj : a j ∈ X) (nj : a j ∉ P) :
    EqualFeed n g f x y j :=
  h.feed (hx.on_face (by simp)) (hy.on_face (fun _ => off))
    ((h.reads _ (h.old hj).1).2.agree hx.1 hy.1 (hx.same hy mj (by simp [nj])))
    (.inr (h.clear hm (h.region.mem _ hj mj)))

theorem plain_common (hc : C ∈ k.G) (cj : C.reads j) (cw : C.reads w) (ne : j ≠ w)
    (hj : j ∈ k.X) (hw : w ∈ k.X) (mj : a j ∈ X) (mw : a w ∈ X)
    (off : a q ∉ P) (nj : a j ∉ P) (nw : a w ∉ P) : CommonBit σ (a q) b X P (n.port C.dst) :=
  fun _ _ hx hy => h.gate_equal (hx.on_face (by simp)) (hy.on_face (fun _ => off)) hc cj cw ne
    (h.unflipped hm hx hy off hj mj nj) (h.unflipped hm hx hy off hw mw nw)

theorem mixed_choice (eq : X = [u,a w,a c,a j]) (hj : j ∈ k.X) (hw : w ∈ k.X)
    (hc : c ∈ k.X) (jw : j ≠ w) (aj : A.reads j) (arg : A.reads w ∨ A.reads e)
    (be : B.reads e) (bc : B.reads c) (mix : Mixer k j w e) (ne : e ≠ A.dst)
    (linear : ∀ M ∈ k.G, M.dst = e → M.reads j → M.reads w → M.conj = false) :
    ∃ P, PairChoice σ n a q i g b X A B G P := by
  subst X
  have nd := h.fiveSigns.names
  simp at nd
  have pj := h.region.mem _ hj (by simp)
  have pw := h.region.mem _ hw (by simp)
  have pe := h.region.mixed mix pj ne (fun eq => h.eq.opt.run.chain.no_loop h.ends.2.1 (eq ▸ be))
  have free := mix.external h.eq.opt.run hj hw
  by_cases off : a i ∉ [u,a c]
  · have away : a q ∉ [u,a c] := by simp;grind
    refine ⟨[u,a c],h.of_common hm (by simp) (by simp) (by grind) off (.inl ?_)⟩
    intro x y hx hy
    have fj := h.unflipped hm hx hy away hj (by simp) (by simp;grind)
    have fw := h.unflipped hm hx hy away hw (by simp) (by simp;grind)
    have dx := hx.on_face (n := n) (by simp)
    have dy := hy.on_face (n := n) (fun _ => away)
    rcases arg with aw|ae
    · exact h.gate_equal dx dy h.ends.1 aj aw jw fj fw
    have fe := h.feed dx dy (h.mixer_equal dx dy mix jw fj fw) (.inr (h.clear hm pe))
    exact h.gate_equal dx dy h.ends.1 aj ae (fun eq => free (eq ▸ hj)) fj fe
  have away : a q ∉ [a j,a w] := by simp;grind
  have other : a i ∉ [a j,a w] := by simp at off ⊢;grind
  refine ⟨[a j,a w],h.of_common hm (by simp) (by simp) (by grind) other (.inr ?_)⟩
  intro x y hx hy
  have dx := hx.on_face (n := n) (by simp)
  have dy := hy.on_face (n := n) (fun _ => away)
  have fc := h.unflipped hm hx hy away hc (by simp) (by simp;grind)
  have diff : xor (n.v x j) (n.v y j) = xor (n.v x w) (n.v y w) := by
    have dj := (h.reads _ (h.old hj).1).2.diff hx.1 hy.1
    have dw := (h.reads _ (h.old hw).1).2.diff hx.1 hy.1
    refine dj.trans (Eq.trans ?_ dw.symm)
    exact (hx.delta hy (j := a j) (by simp)).trans
      (Eq.trans (by simp) (hx.delta hy (j := a w) (by simp)).symm)
  have fe := h.feed dx dy (h.mixer_flip dx dy mix jw linear (h.clear hm pj)
    (h.clear hm pw) diff) (.inr (h.clear hm pe))
  exact h.gate_equal dx dy h.ends.2.1 be bc (fun eq => free (eq.symm ▸ hc)) fe fc

theorem external : ∃ P, PairChoice σ n a q i g b X A B G P := by
  cases h.piece with
  | @four j w c e A B pf =>
    have nd := h.fiveSigns.names
    have nd' := pf.nd
    simp at nd nd'
    by_cases off : a i ∉ [a c,a e]
    · refine ⟨[a c,a e],h.of_common hm (by simp) (by simp) (by grind) off (.inl ?_)⟩
      exact h.plain_common hm pf.gate pf.gq pf.gr (by grind) pf.mem₁ pf.mem₂
        (by simp) (by simp) (by simp;grind) (by simp;grind) (by simp;grind)
    have away : a i ∉ [a j,a w] := by simp at off ⊢;grind
    refine ⟨[a j,a w],h.of_common hm (by simp) (by simp) (by grind) away (.inr ?_)⟩
    exact h.plain_common hm pf.other pf.ti pf.tj (by grind) pf.mem₃ pf.mem₄
      (by simp) (by simp) (by simp;grind) (by simp;grind) (by simp;grind)
  | selector sel =>
    refine h.mixed_choice hm rfl sel.input sel.left sel.right sel.qi sel.arg (.inr sel.control)
      sel.test sel.partner sel.mixer (fun eq => h.eq.opt.run.chain.no_loop sel.gate
        (eq ▸ sel.control)) ?_
    intro M mem _ mj mw
    exact Bool.eq_false_iff.mpr fun mc =>
      sel.qi (sel.separate _ mem mc _ sel.input mj _ sel.left mw)
  | pair sh ne _ _ =>
    have ⟨hj,hw,jw,aj,aw⟩ := sh.pair.2.2
    have pj := h.region.mem _ hj (by simp)
    have pw := h.region.mem _ hw (by simp)
    have eq := h.last_primary hm sh pj pw ne
    exact h.mixed_choice hm rfl hj hw sh.right jw aj (.inl aw) sh.tx (eq ▸ sh.ty)
      sh.mixer ne (h.linear_pair hm sh.pair pj pw ne)

omit hm in
theorem choice : ∃ P, PairChoice σ n a q i g b X A B G P := by
  by_cases seen : g.dst ∈ refs G n.o
  · rcases h.form with ⟨_,_⟩|⟨one,_⟩
    · exact h.external seen
    exact ⟨_,h.private_choice seen one⟩
  exact h.internal seen

end PairExterior

end KnuthNet
