import KnuthConjecture.Network.PairFlow

set_option autoImplicit false

/-! # Changes to the primary inputs of a gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n k : Net} {z : Bits} {r : Row} {q i j p : Nat}
    {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {l : Net} {α : Int} {e₁ e₂ : Nat}

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem row_aux (hj : j ∈ k.X) (hr : r ∈ n.R) (e' : r.Perm [q,e,j]) : e ∈ n.Y := by
  obtain ⟨w,hw,hm,_⟩ := (h.fit.run.lin.square.perm (List.perm_cons_erase hr)).pick
  have := e'.mem_iff.mp hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at this
  rcases this with rfl | rfl | rfl
  · exact (h.fit.run.lin.out hw h.prim.input).elim
  · exact hw
  exact (h.fit.run.lin.out hw (h.old hj).1).elim

theorem row_short (hj : j ∈ k.X) (hr : r ∈ n.R) (e' : r.Perm [q,e,j]) : n.d e ≤ 2 :=
  Nat.le_of_not_gt (fun hd =>
    h.no_pair_sum (h.row_aux hj hr e') hd h.prim.input (h.old hj).1 (h.old hj).2.symm
      (h.fit.run.row_xor hr (e'.trans (List.Perm.swap _ _ _))))

theorem unique_start (hi : l₁ ∈ k.X) (hj : j ∈ k.X)
    (hx : StartFeed n f q l₁ e₁) (hy : StartFeed n f q j e₂) : l₁ = j ∧ e₁ = e₂ := by
  have two {t e₁ l₁} (he : GateFeed n f q l₁ e₁) (ht : t ∈ n.G) (eq : t.dst = e₁) (tq : t.reads q) :=
    Net.two_uses h.gate h.arg ht tq (fun e => by
      have hh := he.out
      rw [← eq,← e,h.marked] at hh
      contradiction) (List.mem_append_left _ h.prim.input) (h.degrees h.prim.input).2
  rcases hx with hx | ⟨R,hr,er⟩ <;> rcases hy with hy | ⟨S,hs,es⟩
  · obtain ⟨t,ht,ex,tq,ti⟩ := hx.gate
    obtain ⟨l,hl,ey,lq,lj⟩ := hy.gate
    have e := (two hx ht ex tq).2.2 _ hl lq
    have ne : l ≠ g := fun eq => by
      have := hy.out;rw [← ey,eq,h.marked] at this;contradiction
    obtain rfl := e.resolve_left ne
    exact ⟨Box.receives.eq lq (h.mark_q (lq.refs (h.erased hl ne) _)) ti lj,ex.symm.trans ey⟩
  · obtain ⟨t,ht,ex,tq,_⟩ := hx.gate
    exact ((two hx ht ex tq).1 (List.mem_flatten.mpr ⟨_,hs,es.mem_iff.mpr (by simp)⟩)).elim
  · obtain ⟨l,hl,ey,lq,_⟩ := hy.gate
    exact ((two hy hl ey lq).1 (List.mem_flatten.mpr ⟨_,hr,er.mem_iff.mpr (by simp)⟩)).elim
  have e : R = S := by
    apply Classical.byContradiction
    intro ne
    have pe := (List.perm_cons_erase hr).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hs)).cons _)
    have hc := (h.degrees h.prim.input).2
    rw [n.degree (List.mem_append_left _ h.prim.input),pe.flatten.count_eq] at hc
    simp only [List.flatten_cons,List.count_append,er.count_eq,es.count_eq,List.count_cons,
      beq_self_eq_true,ite_true] at hc
    have := List.count_pos_iff.mpr (h.arg.refs h.gate n.o)
    omega
  subst S
  have tail := (er.symm.trans es).cons_inv
  have eq := List.mem_cons.mp (tail.mem_iff.mp List.mem_cons_self)
  have ex := eq.resolve_right (fun e => h.fit.run.lin.out (h.row_aux hi hr er)
    ((List.mem_singleton.mp e).symm ▸ (h.old hj).1))
  subst e₂
  exact ⟨List.mem_singleton.mp (tail.cons_inv.mem_iff.mp List.mem_cons_self),rfl⟩

theorem path (hr : e ∈ refs (n.G.erase g) n.o) (ej : f e = some j) (hj : j ∈ k.X) :
    e = j ∨ StartFeed n f q j e ∨ GateFeed n f g.dst j e := by
  rcases h.source hr ej with ⟨hu,_⟩|⟨_,hd⟩|⟨A,u,rfl,r⟩|⟨A,u,rfl,r⟩
  · exact (h.inlet hu hr ej).2.1.imp_right (fun hs => .inl (.inr hs))
  · exact (h.eq.opt.run.chain.sep (List.mem_append_left _ hj) hd).elim
  · exact .inr (.inl (.inl ⟨ej,A,h.sub r.gate,rfl,r.mark,
      r.arg.elim (fun e => .inl (e ▸ r.send)) (fun e => .inr (e ▸ r.send))⟩))
  exact .inr (.inr ⟨ej,A,h.sub r.gate,rfl,r.mark,
    r.arg.elim (fun e => .inl (e ▸ r.send)) (fun e => .inr (e ▸ r.send))⟩)

theorem reader (feed : GateFeed n f g.dst j e) : Continuation g (n.G.erase g) f j := by
  obtain ⟨A,ha,rfl,ag,_⟩ := feed.gate
  exact ⟨_,h.erased ha (fun e => h.fit.run.chain.no_loop ha (e.symm ▸ ag)),ag,feed.out⟩

theorem simple (hr : e ∈ refs (n.G.erase g) n.o) (ej : f e = some j) (hj : j ∈ k.X)
    (no : ¬Continuation g (n.G.erase g) f j) :
    e = j ∨ ∃ r ∈ n.R, r.Perm [q,e,j] := by
  rcases h.path hr ej hj with rfl|hs|he
  · exact .inl rfl
  · apply Or.inr
    apply hs.resolve_left
    intro feed
    obtain ⟨A,ha,rfl,aq,_⟩ := feed.gate
    have ne : A ≠ g := by rintro rfl;rw [h.marked] at ej;contradiction
    have ht := h.erased ha ne
    obtain ⟨u,relay⟩ := h.relay ht aq (h.mark_q (aq.refs ht _)) ej
    have off : u ∉ n.U := by
      intro hu
      have mem (l) (hl : A.reads l) : l ∈ n.U :=
        (aq.pair relay.arg relay.ne hl).elim (fun e => e.symm ▸ List.mem_append_left _ h.prim.input)
          (fun e => e.symm ▸ hu)
      exact Bool.false_ne_true ((h.second ht aq).1.symm.trans
        (h.top.pack A ha (mem _ (.inl rfl)) (mem _ (.inr rfl))))
    rcases h.source (relay.arg.refs ht _) relay.send with hu|he|⟨B,_,eq,r⟩|⟨B,_,_,r⟩
    · exact off hu.1
    · exact h.eq.fit.run.chain.sep (List.mem_append_left _ hj) he.2
    · obtain rfl := (h.second ht aq).2.2 _ r.gate r.mark
      exact h.fit.run.chain.no_loop ha (eq.symm ▸ relay.arg)
    exact no r.reader
  exact (no (h.reader he)).elim

end PairFlow

/-! ## An untouched quartet forbids original blocking signs at the AND inputs -/

def Unforced (σ : State145) (j : Nat) : Prop := ∀ b, ¬BlockingSign σ j b

def PairChange (n : Net) (g : Box) (q : Nat) (f : Wiring) (j : Nat) : Prop :=
  Continuation g (n.G.erase g) f j ∨ ∃ e, StartFeed n f q j e

theorem _root_.KnuthChart.IndependentFour.even (hf : IndependentFour τ u j w c) (hz : Shift τ z) :
    parityOver [u,j,w,c] z = false := by
  have one (x) (hx : τ.Dom x) : parityOver [u,j,w,c] (signBit τ x) = true := by
    have := hf.fourth_eq hx
    simp [parityOver,this,fourth]
  have eq := one _ (dom_translate (base τ) hz)
  have change : signBit τ (xorDir τ.x0 z) = xorDir (signBit τ τ.x0) z := by
    funext l;simp [signBit,xorDir]
  rw [change] at eq
  unfold xorDir at eq
  rw [parityOver_xor,one _ (base τ)] at eq
  simpa using eq

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem unforced (hf : IndependentFour τ u j w c) (ex : a i ∉ [u,j,w,c]) (inX : e ∈ [u,j,w,c]) :
    Unforced σ e := by
  intro d hs
  obtain ⟨_,_,bl,_,free⟩ := h.swap
  obtain ⟨z,hz,ze,_,rest⟩ := hs.pair (bl.sign free) (fun eq => ex (eq ▸ inX))
  obtain ⟨W,hw⟩ := hf.group
  have sub (l) (hl : l ∈ [u,j,w,c]) : l ∈ σ.Re ∧ l ≠ a q :=
    (h.cut.real _).mp (hw.mem_iff.mpr (List.mem_append_left W hl))
  have hq := rest _ h.prim.real (sub e inX).2.symm (h.real_ne h.other h.ne.symm).symm
  have even := hf.even (h.cut.cut.shift.mpr ⟨hz,hq⟩)
  have nd := (List.nodup_append.mp
    (show ([u,j,w,c] ++ W).Nodup from hw.nodup_iff.mp h.cut.clean.normal.Renodup)).1
  have zero : parityOver ([u,j,w,c].erase e) z = false := by
    apply par_zero
    intro l hl
    have ⟨ne,hl⟩ := (List.Nodup.mem_erase_iff nd).mp hl
    exact rest _ (sub l hl).1 ne (fun eq => ex (eq ▸ hl))
  rw [par_perm (List.perm_cons_erase inX)] at even
  change xor (z e) (parityOver ([u,j,w,c].erase e) z) = false at even
  simp [zero,ze] at even

theorem two (hx : l₁ ∈ k.X) (hy : l₂ ∈ k.X) (hz : j ∈ k.X)
    (cx : PairChange n g q f l₁) (cy : PairChange n g q f l₂) (cz : PairChange n g q f j) :
    l₁ = l₂ ∨ l₁ = j ∨ l₂ = j := by
  rcases cx with a|⟨_,a⟩ <;> rcases cy with b|⟨_,b⟩ <;> rcases cz with c|⟨_,c⟩
  all_goals first
    | exact .inl (h.only a b)
    | exact .inr (.inl (h.only a c))
    | exact .inr (.inr (h.only b c))
    | exact .inl (h.unique_start hx hy a b).1
    | exact .inr (.inl (h.unique_start hx hz a c).1)
    | exact .inr (.inr (h.unique_start hy hz b c).1)

theorem original (hj : j ∈ k.X) (ej : f e = some j) (hr : e ∈ refs (n.G.erase g) n.o)
    (no : ¬PairChange n g q f j) : e = j := by
  rcases h.path hr ej hj with rfl|hs|he
  · rfl
  · exact (no (.inr ⟨_,hs⟩)).elim
  exact (no (.inl (h.reader he))).elim

theorem private_input (hj : j ∈ k.X) (ha : A ∈ n.G.erase g) (ac : A.conj = true)
    (aj : A.reads j) (u : Unforced σ (a j)) : n.d j = 1 := by
  have := h.degrees (h.old hj).1
  by_cases eq : n.d j = 2
  · obtain ⟨_,sign,_⟩ := h.primary_block (h.old hj).1 (h.sub ha) ac aj (.inl eq)
    exact (u _ sign).elim
  omega

theorem unique_and (hj : j ∈ k.X) (hb : B ∈ k.G) (bc : B.conj = true) (bj : B.reads j)
    (hc : C ∈ k.G) (cc : C.conj = true) (cj : C.reads j)
    (no : ¬Continuation g (n.G.erase g) f j)
    (u : Unforced σ (a j) ∨ ¬PairChange n g q f j) : B = C := by
  obtain ⟨A,ha,im⟩ := h.lift hb
  obtain ⟨M,hm,img⟩ := h.lift hc
  obtain ⟨e,ae,ej⟩ := Box.reads.preimage im bj
  obtain ⟨w,mw,wj⟩ := Box.reads.preimage img cj
  have ac := (Box.of_image im).2.2.2.trans bc
  have mc := (Box.of_image img).2.2.2.trans cc
  have same (aj : A.reads j) (mj : M.reads j) : B = C := by
    obtain rfl := h.and_unique (h.old hj).1 (h.sub ha) ac aj (h.sub hm) mc mj
    exact Option.some.inj (im.symm.trans img)
  rcases u with u|np
  · have off {N} (hn : N ∈ n.G.erase g) (nc : N.conj = true) (nj : N.reads j)
        {l} {r : Row} (hr : r ∈ n.R) (he : r.Perm [q,l,j]) : False :=
      (Net.private_reader (h.old hj).1 (h.private_input hj hn nc nj u) (h.sub hn) nj).1
        (List.mem_flatten.mpr ⟨_,hr,he.mem_iff.mpr (by simp)⟩)
    rcases h.simple (ae.refs ha _) ej hj no with rfl|⟨r,hr,er⟩ <;>
      rcases h.simple (mw.refs hm _) wj hj no with rfl|⟨s,hs,es⟩
    · exact same ae mw
    · exact (off ha ac ae hs es).elim
    · exact (off hm mc mw hr er).elim
    obtain rfl := (h.unique_start hj hj (.inr ⟨_,hr,er⟩) (.inr ⟨_,hs,es⟩)).2
    have le := h.row_short hj hr er
    have hi := h.row_aux hj hr er
    rw [n.degree (List.mem_append_right _ hi)] at le
    have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,hr,er.mem_iff.mpr
      (show e ∈ [q,e,j] by simp)⟩)
    have := List.count_pos_iff.mpr (ae.refs (h.sub ha) n.o)
    obtain rfl := (sole_of_count (o := n.o) (h.sub ha) ae (by omega)).only _ (h.sub hm) mw
    exact Option.some.inj (im.symm.trans img)
  exact same (h.original hj ej (ae.refs ha _) np ▸ ae) (h.original hj wj (mw.refs hm _) np ▸ mw)

theorem origin_partner (ha : A ∈ n.G.erase g) (ac : A.conj = true)
    (hj : j ∈ n.X) (aj : A.reads j) (ae : A.reads e) (ne : e ≠ j) (u : Unforced σ (a j)) :
    2 ≤ (refs (n.G.erase g) n.o).count e := by
  have no (he : e ∈ n.X ∨ PrivateWire n e) : False := by
    obtain ⟨_,hs,_⟩ := h.primary_block hj (h.sub ha) ac aj (.inr ⟨_,ae,ne,he⟩)
    exact u _ hs
  have hid : e ∈ ids n.G := by
    apply (List.mem_append.mp (h.fit.run.chain.cover _ (ae.refs (h.sub ha) _))).resolve_left
    intro hu
    have mem (l) (hl : A.reads l) : l ∈ n.U :=
      (ae.pair aj ne hl).elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ List.mem_append_left _ hj)
    exact no (.inl (h.top.first_input h.top.unbalanced
      ⟨h.sub ha,ac,mem _ (.inl rfl),mem _ (.inr rfl)⟩ ae))
  have large : 2 ≤ (refs n.G n.o).count e := Nat.le_of_not_gt fun le =>
    no (.inr (.inr ⟨hid,by omega⟩))
  have off := not_or.mp (show ¬g.reads e from fun ge => h.fit.run.chain.sep (h.first.mem ge) hid)
  rw [(refs_perm (List.perm_cons_erase h.gate) _).count_eq,refs] at large
  simpa [Ne.symm off.1,Ne.symm off.2] using large

theorem change (hb : B ∈ k.G) (bc : B.conj = true) (hj : j ∈ k.X) (bj : B.reads j)
    (un : Unforced σ (a j))
    (cost : 2 ≤ k.d j ∨ ∃ l, B.reads l ∧ l ≠ j ∧ (refs k.G k.o).count l ≤ 1) :
    PairChange n g q f j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨A,ha,im⟩ := h.lift hb
  obtain ⟨e,ae,ej⟩ := Box.reads.preimage im bj
  obtain rfl := h.original hj ej (ae.refs ha _) no
  have ac := (Box.of_image im).2.2.2.trans bc
  rcases cost with hd|⟨l,bl,ne,le⟩
  · obtain ⟨off,sole⟩ := Net.private_reader (h.old hj).1 (h.private_input hj ha ac ae un) (h.sub ha) ae
    have sub : Sole (n.G.erase g) n.o e A := ⟨sole.out,fun _ e => sole.only _ (h.sub e)⟩
    have le := sub.bound h.chain ha
      (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (h.sub ha))
    have low := count_rewrite h.out (fun _ hr ef => h.original hj ef hr no)
    rw [k.degree (List.mem_append_left _ hj),h.no_row hj off,(refs_perm h.gates _).count_eq] at hd
    omega
  obtain ⟨w,aw,wl⟩ := Box.reads.preimage im bl
  have nw : w ≠ e := fun eq => ne (Option.some.inj (wl.symm.trans (eq.symm ▸ ej)))
  have := h.origin_partner ha ac (h.old hj).1 ae aw nw un
  have := h.relay_count wl
  omega

end PairFlow

end KnuthNet
