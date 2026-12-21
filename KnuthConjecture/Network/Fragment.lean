import KnuthConjecture.Network.PairOrigins

set_option autoImplicit false

/-! # The three fragment shapes and their boundary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {x y : Bits} {X P : List Nat}
    {q i j p : Nat} {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}

inductive Fragment (σ : State145) (n : Net) (a : Nat → Nat) : List Nat → Box → Box → Prop where
  | four {q i j w : Nat} {A B : Box} (pf : PrivateFour σ n a q i j w A B) :
      Fragment σ n a [a i,a j,a w,a q] A B
  | selector {u q i j e : Nat} {A B : Box} (sel : ClosedSelector σ n a u q i j e A B) :
      Fragment σ n a [u,a i,a j,a q] A B
  | pair {u q i j e w : Nat} {A B : Box} (sh : PairedShape σ n a u q i j e w A B)
      (ne : e ≠ A.dst) (sole : Sole n.G n.o e B)
      (split : w ≠ j → Sole n.G n.o w B ∧ ∃ M ∈ n.G, M.dst = w ∧ Sole n.G n.o A.dst M) :
      Fragment σ n a [u,a i,a j,a q] A B

theorem SplitFeed.fragment (h : SplitFeed σ τ n m k a q g p b f u i j A B w e C) :
    Fragment σ n a [u,a i,a j,a q] g A := by
  have pair : PairedAt n g q i := ⟨h.gate,h.conj,h.prim.input,h.old_left,h.qi,h.arg,h.read_left⟩
  have shape : PairedShape σ n a u q i j w e g A :=
    ⟨h.independent,h.unread h.triangle,pair,h.swap.old_left,h.swap.qi,h.ij,h.outputs h.start,
      h.mixer,h.before,h.original,h.tx,h.ty,h.xy,.inr ⟨h.together,_,h.feeder,h.final_and,h.dst,
        h.first,h.second⟩⟩
  refine .pair shape (fun eq => by have := h.xi;rw [eq,h.fix] at this;contradiction)
    ⟨h.out h.xi,?_⟩ (fun _ => ⟨h.private_y,_,h.feeder,h.dst,h.private_g⟩)
  intro M hm mw
  rcases h.reader hm mw h.xi with rfl|e|st|fin
  · rcases h.arg.pair h.read_left h.qi mw with rfl|rfl
    · have eq := h.xi;rw [h.mark] at eq;contradiction
    exact (h.distinct rfl).elim
  · exact e.1
  · exact (h.fit.run.chain.no_loop hm
      ((h.unique_start h.triangle.left h.triangle.left h.start (.inl st)).2 ▸ mw)).elim
  exact (h.ij (h.unique_end fin h.finish).1).elim

theorem Splice.pair_fragment (h : Splice σ τ n m k a q g p b f u i j A B w e)
    (pa : PairedAt n g q c) (ej : e = j) : Fragment σ n a [u,a i,a j,a q] g A := by
  subst e
  exact .pair (h.direct_shape pa rfl) (fun eq => by
    have := h.xi;rw [eq,h.fix] at this;contradiction) (h.control_sole pa rfl)
    (fun no => (no rfl).elim)

theorem Obstructed.fragment (h : Obstructed σ n a) (hp : ¬AndPorts n) :
    ∃ X A B, Fragment σ n a X A B := by
  by_cases sep : SeparateAnd n
  · obtain ⟨_,_,_,_,_,_,_,sel⟩ := h.closed_selector sep hp
    exact ⟨_,_,_,.selector sel⟩
  apply Classical.byContradiction
  intro no
  apply sep
  intro A ha ac i hi ai j hj aj
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,_,hc⟩ := h.block hi ha ac ai
  rcases h.same_degree ha ac hi hj ne ai aj with ⟨di,dj⟩|⟨di,_⟩
  · obtain ⟨_,_,_,pf⟩ := hc.private_four di hj (Ne.symm ne) aj dj
    exact no ⟨_,_,_,.four pf⟩
  have pa : PairedAt n A i j := ⟨ha,ac,hi,hj,ne,ai,aj⟩
  obtain ⟨_,_,_,rep⟩ := hc.repeat di
  obtain ⟨_,x,y,_,_,l,r,sp⟩ := rep.some_splice
  by_cases ey : r = y
  · exact no ⟨_,_,_,sp.pair_fragment pa ey⟩
  by_cases ex : l = x
  · exact no ⟨_,_,_,sp.swap.pair_fragment pa ex⟩
  rcases sp.both ex ey with ⟨hs,he⟩|⟨hs,he⟩
  · obtain ⟨_,hh⟩ := sp.split hs he
    exact no ⟨_,_,_,hh.fragment⟩
  obtain ⟨_,hh⟩ := sp.swap.split hs he
  exact no ⟨_,_,_,hh.fragment⟩

/-! ## A fragment of two primary conjunctions must meet the blocked pair -/

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem obstruction' : Obstructed τ k a := (h.obstruction h.top).1

theorem fragment : ∃ X A B, Fragment τ k a X A B :=
  h.obstruction'.fragment (h.obstruction h.top).2

theorem changed_pair (pair : PairedAt k A l₁ l₂) (hu : Unforced σ (a l₁)) :
    PairChange n g q f l₁ := by
  obtain ⟨ha,ac,hx,hy,ne,ax,ay⟩ := pair
  apply h.change ha ac hx ax hu
  rcases h.obstruction'.same_degree ha ac hx hy ne ax ay with ⟨_,dy⟩|⟨dx,_⟩
  · rw [k.degree (List.mem_append_left _ hy)] at dy
    exact .inr ⟨_,ay,ne.symm,by omega⟩
  exact .inl (by omega)

theorem duplicate (pa : PairedAt k A l₁ l₂) (pb : PairedAt k B l₁ l₂) (ne : A ≠ B) :
    (Continuation g (n.G.erase g) f l₁ ∨ Continuation g (n.G.erase g) f l₂) ∧
    ¬(Unforced σ (a l₁) ∧ Unforced σ (a l₂)) := by
  obtain ⟨ha,ac,hx,hy,diff,ax,ay⟩ := pa
  obtain ⟨hb,bc,_,_,_,bx,by'⟩ := pb
  have x (nc : ¬Continuation g (n.G.erase g) f l₁) :
      ¬(Unforced σ (a l₁) ∨ ¬PairChange n g q f l₁) :=
    fun d => ne (h.unique_and hx ha ac ax hb bc bx nc d)
  have y (nc : ¬Continuation g (n.G.erase g) f l₂) :
      ¬(Unforced σ (a l₂) ∨ ¬PairChange n g q f l₂) :=
    fun d => ne (h.unique_and hy ha ac ay hb bc by' nc d)
  by_cases cx : Continuation g (n.G.erase g) f l₁
  · exact ⟨.inl cx,fun u => y (fun cy => diff (h.only cx cy)) (.inl u.2)⟩
  by_cases cy : Continuation g (n.G.erase g) f l₂
  · exact ⟨.inr cy,fun u => x cx (.inl u.1)⟩
  have only {l} (no : ¬Continuation g (n.G.erase g) f l)
      (u : ¬(Unforced σ (a l) ∨ ¬PairChange n g q f l)) : ∃ e, StartFeed n f q l e :=
    (Classical.byContradiction (fun d => u (.inr d)) : PairChange n g q f l).resolve_left no
  obtain ⟨_,hs⟩ := only cx (x cx)
  obtain ⟨_,ht⟩ := only cy (y cy)
  exact (diff (h.unique_start hx hy hs ht).1).elim

theorem meet_four (pf : PrivateFour τ k a j w c e A B) : a i ∈ [a w,a c,a e,a j] := by
  apply Classical.byContradiction
  intro off
  have un {e : Nat} := h.unforced (e := e) pf.group off
  have nd := pf.nd
  simp at nd
  have aj := h.changed_pair (A := A) (l₂ := w)
    ⟨pf.gate,pf.conj,pf.mem₁,pf.mem₂,by grind,pf.gq,pf.gr⟩ (un (e := a j) (by simp))
  have aw := h.changed_pair (A := A) (l₂ := j)
    ⟨pf.gate,pf.conj,pf.mem₂,pf.mem₁,by grind,pf.gr,pf.gq⟩ (un (e := a w) (by simp))
  have bc := h.changed_pair (A := B) (l₂ := e)
    ⟨pf.other,pf.second,pf.mem₃,pf.mem₄,by grind,pf.ti,pf.tj⟩ (un (e := a c) (by simp))
  have := h.two pf.mem₁ pf.mem₂ pf.mem₃ aj aw bc
  grind

theorem meet_pair (sh : PairedShape τ k a u j w c e l₁ A B) (off : e ≠ A.dst)
    (sole : Sole k.G k.o e B) : a i ∈ [u,a w,a c,a j] := by
  apply Classical.byContradiction
  intro miss
  have un {e : Nat} := h.unforced (e := e) sh.group miss
  have uj := un (e := a j) (by simp)
  have uw := un (e := a w) (by simp)
  have uc := un (e := a c) (by simp)
  obtain ⟨ha,ac,hj,hw,ne,aj,aw⟩ := sh.pair
  rcases sh.route with rfl|⟨⟨C,hc,ce,cc,cj,cw⟩,_⟩
  · have count := sole.bound h.eq.fit.run.chain sh.gate
      (h.eq.opt.different h.obstruction'.varies _ sh.gate)
    have last := h.change sh.gate sh.conj sh.right sh.ty uc (.inr ⟨_,sh.tx,sh.xy,count⟩)
    rcases h.two hj hw sh.right (h.changed_pair sh.pair uj)
        (h.changed_pair ⟨ha,ac,hw,hj,ne.symm,aw,aj⟩ uw) last with e | e | e
    · exact ne e
    · exact sh.qj e
    exact sh.ij e
  exact (h.duplicate sh.pair ⟨hc,cc,hj,hw,ne,cj,cw⟩
    (fun eq => off (ce.symm.trans (congrArg Box.dst eq.symm)))).2 ⟨uj,uw⟩

end PairFlow

/-! ## Projecting a two-output boundary back through the blocked pair -/

structure Region (n : Net) (a : Nat → Nat) (X : List Nat) (A B : Box) (P : Nat → Prop) : Prop where
  rows : ∀ L ∈ n.R, ∀ i ∈ L, P i → ∀ j ∈ L, P j
  out : ¬P n.o
  mem : ∀ l ∈ n.X, a l ∈ X → P l
  step : ∀ C ∈ n.G, ¬P C.dst → ∀ l, C.reads l → P l → C = A ∨ C = B

def outerWire (H : Program) (o : Nat) (f : Wiring) (P : Nat → Prop) (e : Nat) : Prop :=
  e ∈ refs H o ∧ ∀ j, f e = some j → ¬P j

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

variable {P₀ : Nat → Prop}

theorem aff_eq (he : e ∈ n.U) (hr : e ∈ refs (n.G.erase g) n.o) (ej : f e = some j)
    (hx : σ.Dom x) (hy : σ.Dom y) (hq : x (a q) = y (a q))
    (eq : n.v x j = n.v y j) : n.v x e = n.v y e := by
  rcases (h.inlet he hr ej).2.1 with rfl|⟨r,hr,er⟩
  · exact eq
  have vq := h.prim.same.agree hx hy hq
  exact (h.fit.run.row_xor hr (er.trans (List.Perm.swap _ _ _))).agree hx hy (by
    simp [Net.port,wire] at vq
    rw [eq,vq])

theorem equal_at (rg : Region k a X A B P₀)
    (hx : σ.Dom x) (hy : σ.Dom y) (hd : x (a q) = y (a q))
    (same : ∀ l ∈ σ.Re, l ∉ X → x l = y l)
    (he : e ∈ n.U) (out : outerWire (n.G.erase g) n.o f P₀ e) : n.v x e = n.v y e := by
  cases eq : f e with
  | none =>
    rcases h.marks out.1 eq with rfl|rfl
    · exact h.prim.same.agree hx hy hd
    exact (h.fit.run.chain.sep he (mem_ids.mpr ⟨_,h.gate,rfl⟩)).elim
  | some l =>
    have hz := h.cut.cut.shift.mpr ⟨difference_direction hx hy,by simp [xorDir,hd]⟩
    have hu := base τ
    have hv := dom_translate hu hz
    have v := h.eq.fit.run.enclosed P₀ rg.rows hu hv (by
      intro j hj pj
      have ne : a j ∉ X := fun e => pj (rg.mem _ hj e)
      have inX := h.read_real (List.mem_map_of_mem (h.old hj).1)
      exact bxor_false145 ((h.eq.reads.delta hz hu _ hj).trans (by simp [xorDir,same _ inX ne])))
      l (h.inlet he out.1 eq).1 (out.2 l eq)
    rw [h.val] at v
    have hf := h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ (h.subset (h.inlet he out.1 eq).1)
    have hh := hf.steady (difference_direction hx hy) (h.face.sub.dom _ hu) v x hx
    have id : xorDir x (xorDir x y) = y := by funext l; simp [xorDir]
    rw [id] at hh
    exact h.aff_eq he out.1 eq hx hy hd hh

theorem boundary (rg : Region k a X A B P₀) :
    Boundary n (outerWire (n.G.erase g) n.o f P₀) [g.dst,A.dst,B.dst] := by
  refine ⟨⟨answer_ref _ _,fun _ eq => Option.some.inj (h.out.symm.trans eq) ▸ rg.out⟩,?_⟩
  intro C hc he off
  have ch := h.erased hc (by rintro rfl;exact off (by simp))
  intro e ce
  refine ⟨ce.refs ch _,?_⟩
  intro j ej pj
  by_cases marked : ∃ w, C.reads w ∧ f w = none
  · obtain ⟨w,cw,ew⟩ := marked
    have send := h.passes ch cw ew ce (fun r => by rw [r,ej] at ew;contradiction)
    exact he.2 _ (send.trans ej) pj
  have ex (e) (ce : C.reads e) := Option.ne_none_iff_exists'.mp
    (show f e ≠ none from fun eq => marked ⟨_,ce,eq⟩)
  obtain ⟨l,ea⟩ := ex _ (.inl rfl)
  obtain ⟨d,eb⟩ := ex _ (.inr rfl)
  have im : C.image f = some {C with a := l,b := d} := by simp [Box.image,ea,eb]
  have mem : {C with a := l,b := d} ∈ k.G :=
    h.gates.mem_iff.mpr (List.mem_filterMap.mpr ⟨_,ch,im⟩)
  apply off
  rcases rg.step _ mem (he.2 _ (h.destination ch im)) _ (Box.reads.push im ce ej) pj with e|e
  · have he := congrArg Box.dst e
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl he)))
  have he := congrArg Box.dst e
  exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_singleton.mpr he))))

theorem observe (out : TwoOutputs k a X A B)
    (hx : σ.Dom x) (hy : σ.Dom y) (same : ∀ l ∈ σ.Re, l ∉ X → x l = y l)
    (hd : x (a q) = y (a q)) (mg : n.v x g.dst = n.v y g.dst)
    (ja : n.v x A.dst = n.v y A.dst) (kb : n.v x B.dst = n.v y B.dst) :
    target σ x = target σ y := by
  obtain ⟨P,rows,o,m,step⟩ := out
  have rg : Region k a X A B P := ⟨rows,o,m,step⟩
  refine (h.boundary rg).observe h.fit.run hx hy
    (fun _ hu he => h.equal_at rg hx hy hd same hu he) ?_
  intro l hl
  simp at hl
  rcases hl with rfl|rfl|rfl <;> assumption

end PairFlow

end KnuthNet
