import KnuthConjecture.Network.SevenSensitive

set_option autoImplicit false

/-! # Two hidden leaves exclude the exceptional projection -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n : Net} {v : Values} {x y : Bits} {X Y P : List Nat}
    {r : Row} {q i j p : Nat} {g : Box} {e : Nat} {W : List Nat} {D : Domain} {s : Sig} {s₁ : Row}

private theorem count_high (nd : W.Nodup)
    (step : ∀ t ∈ W, (t ∈ X ∧ 2 ≤ P.count t) ∨ (t ∈ Y ∧ 3 ≤ P.count t)) :
    W.length ≤ excess P X 1 + excess P Y 2 := by
  induction W generalizing X Y with
  | nil => simp
  | cons t W ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp nd
    have ne (w) (hw : w ∈ W) : w ≠ t := fun e => off (e ▸ hw)
    have rest (w) (hw : w ∈ W) := step _ (List.mem_cons_of_mem _ hw)
    rw [List.length_cons]
    rcases step _ List.mem_cons_self with ⟨ht,hd⟩|⟨ht,hd⟩
    · rw [excess_erase P 1 ht]
      have := ih (X := X.erase t) (Y := Y) nd fun w hw =>
        (rest w hw).imp_left fun a => ⟨(List.mem_erase_of_ne (ne w hw)).mpr a.1,a.2⟩
      omega
    rw [excess_erase P 2 ht]
    have := ih (X := X) (Y := Y.erase t) nd fun w hw =>
      (rest w hw).imp_right fun a => ⟨(List.mem_erase_of_ne (ne w hw)).mpr a.1,a.2⟩
    omega

namespace RarePair
variable (h : RarePair σ n a q i j r p g e s₁ W)
include h

theorem seven_relation (dj : n.d j = 1) : SevenRelation σ := ⟨h.inst,h.rank6,h.seven,h.full dj⟩

theorem wide_missing (dj : n.d j = 1) (pe : PrivateEnd n e s₁) (sm : SmallSaving n e)
    (len : 4 ≤ s₁.length) : ∃ t ∈ σ.Re, t ∉ n.X.map a := by
  have wt := pe.low h.toMainCase sm
  unfold rowWeight at wt
  have di : n.d i = 2 := h.repeat_one.resolve_right (by omega)
  have nd := h.basic.normal.distinct _ pe.row
  have high : (i :: s₁.erase e).length ≤ excess n.L n.X 1 + excess n.L n.Y 2 := by
    refine count_high (List.nodup_cons.mpr
      ⟨fun he => h.disjoint (List.mem_of_mem_erase he),nd.erase _⟩) ?_
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact .inl ⟨h.left,Nat.le_of_eq di.symm⟩
    obtain ⟨ne,hw⟩ := nd.mem_erase_iff.mp hw
    rcases List.mem_append.mp (h.fit.run.lin.rows w (List.mem_flatten.mpr ⟨_,pe.row,hw⟩)) with hx|hy
    · refine .inl ⟨hx,?_⟩
      have := h.degrees hx
      change 2 ≤ n.d w
      exact Nat.le_of_not_gt fun low => by
        have := List.length_pos_of_mem (privateInputs.mem.mpr
          ⟨hw,hx,show (n.R.flatten ++ n.P).count w = 1 from (show n.d w = 1 by omega)⟩)
        omega
    exact .inr ⟨hy,pe.branch h.toMainCase hy ne.symm hw⟩
  rw [List.length_cons,List.length_erase_of_mem pe.mem] at high
  apply Classical.byContradiction
  intro hn
  have le := nodup_length_le145 _ (n.X.map a) h.inst.normal.Renodup (fun t ht =>
    Classical.byContradiction fun e => hn ⟨t,ht,e⟩)
  rw [h.seven,List.length_map] at le
  have := h.fit.run.beta h.basic
  have := h.price16
  unfold Net.price at *
  omega

theorem short (dj : n.d j = 1) (pe : PrivateEnd n e s₁) (sm : SmallSaving n e) :
    s₁.length = 3 := by
  have := h.basic.normal.wide _ pe.row
  apply Classical.byContradiction
  intro hn
  have len : 4 ≤ s₁.length := by omega
  obtain ⟨t,ht,off⟩ := h.wide_missing dj pe sm len
  have seven := h.seven_relation dj
  have ne : a j ≠ t := fun e => off (e ▸ List.mem_map_of_mem h.right)
  obtain ⟨z,hz,zj,zt,rest⟩ := seven.flip h.pair.right ht ne
  have keep (w) (hw : w ∈ n.X) (nj : w ≠ j) : z (a w) = false :=
    rest _ (h.read_real (List.mem_map_of_mem hw)) (fun e => nj
      (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hw h.right e))
      (fun e => off (e ▸ List.mem_map_of_mem hw))
  have stay := h.off_mate dj hz keep
  have lin := h.opt.affine _ (h.first.mem h.other)
  have varies : ¬Fixed (MatchOn σ (a j) t) (n.port e) := by
    intro fixed
    obtain ⟨p,hp,diff⟩ := h.fit.inst.distinct _ (h.inst.normal.realSub _ h.pair.right)
      _ (h.inst.normal.realSub _ ht) ne
    have hl := boolLinear_pair114 (a j) t
    have odd : xor11 (a j) t (σ.dir p) = true := bne_iff_ne.mpr diff
    have fix := fixed.restrict fun _ e =>
      match_eq.mpr ((cut_dom11 h.fit.inst hl hp odd (xor (σ.sign (a j)) (σ.sign t)) _).mp e)
    exact h.wide_end h.max pe len ⟨_,h.pair.right,_,ht,
      (Affine.on_half hl lin h.fit.inst hp odd fix).resolve_left h.varies_mate⟩
  obtain ⟨d,block⟩ := Box.blocked_value (h.fit.run.sound _ h.first.gate) h.first.conj h.other
  obtain ⟨x,hx,he,diff⟩ := seven.sensitive h.pair.right ht ne hz zj zt rest lin varies stay d
  obtain ⟨_,tail⟩ := h.tail
  exact diff (tail.single_answer dj hz keep hx.1
    (block.eq ⟨hx.1,he⟩ ⟨dom_translate hx.1 hz,(stay _ hx.1).symm.trans he⟩))

end RarePair

/-! ## A single leaf on each side of the private conjunction -/

theorem Runs.agree_used (h : Runs D s n) (hx : D x) (hy : D y)
    (hi : ∀ t ∈ n.X, 0 < n.d t → n.v x t = n.v y t) : s x = s y := by
  let W := n.X.filter (fun t => decide (n.d t = 0))
  apply (h.omit_unused W (by
    intro t ht
    exact List.count_eq_zero.mp (of_decide_eq_true (List.mem_filter.mp ht).2))).agree hx hy
  intro t ht
  obtain ⟨hm,off⟩ := mem_omit.mp (show t ∈ omitNames W n.X from ht)
  exact hi _ hm (Nat.pos_of_ne_zero fun eq => off (List.mem_filter.mpr ⟨hm,decide_eq_true eq⟩))

namespace RarePair
variable (h : RarePair σ n a q i j r p g e s₁ W)
include h

theorem leaf (dj : n.d j = 1) :
    ∃ u v, u ∈ n.X ∧ u ≠ i ∧ u ≠ j ∧ n.d u = 1 ∧ (u = e ∨ u ∈ s₁) ∧
      v ∈ σ.Re ∧ v ≠ a i ∧ v ≠ a j ∧ v ≠ a u ∧
      ∀ z, Shift σ z → z v = false → ∀ x, σ.Dom x →
        xor (n.v x e) (n.v (xorDir x z) e) = z (a u) := by
  rcases h.mate with ⟨_,hx,hd⟩|⟨pe,sm⟩
  · obtain ⟨v,hv,off⟩ := (h.seven_relation dj).spare (W := [a i,a j,a e]) (by simp)
    simp at off
    refine ⟨e,v,hx,h.ie.symm,h.je.symm,hd,.inl rfl,hv,off.1,off.2.1,off.2.2,?_⟩
    intro z hz _ x hx'
    exact h.reads.delta hz hx' _ hx
  obtain ⟨u,t,pr⟩ : ∃ u t, s₁.Perm [e,u,t] ∧ u ∈ n.X ∧ t ∈ n.X ∧ u ≠ t ∧ n.d u = 1 := by
    rcases h.mate_pair pe sm (h.short dj pe sm) with ⟨u,t,p',mate⟩|⟨I,J,cy,_,hj⟩
    · rcases mate.single_input with du|dt
      · exact ⟨u,t,mate.row,mate.left,mate.right,mate.ne,du⟩
      exact ⟨t,u,mate.reverse.row,mate.right,mate.left,mate.ne.symm,dt⟩
    have := cy.twice _ hj
    omega
  obtain ⟨pr,hx,ht,ne,du⟩ := pr
  have us := pr.mem_iff.mpr (by simp : u ∈ [e,u,t])
  have ts := pr.mem_iff.mpr (by simp : t ∈ [e,u,t])
  have inj {w} := h.reads.injective (j := w) h.opt (nonconstant h.inst (by have := h.big;omega)) ht
  refine ⟨u,a t,hx,fun eq => h.disjoint (eq ▸ us),fun eq => h.reverse.disjoint (eq ▸ us),
    du,.inr us,h.read_real (List.mem_map_of_mem ht),fun e => h.disjoint (inj h.left e ▸ ts),
    fun e => h.reverse.disjoint (inj h.right e ▸ ts),fun e => ne (inj hx e).symm,?_⟩
  intro z hz zt x hσ
  have same := pe.xor_reads h.toMainCase hx ht pr
  exact (same.diff hσ (dom_translate hσ hz)).trans (by
    have hl : BoolLinearForm (xor11 (a u) (a t)) := boolLinear_pair114 _ _
    rw [hl.map_xor,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    simp [xor11,zt])

end RarePair

/-! ## Two hidden leaves cannot supply the seven-sign test -/

theorem Box.opposite_block (ho : g.ok D v) (hc : g.conj = true) (gq : g.reads q)
    (ge : g.reads e) (ne : q ≠ e) :
    ∃ b, Fixed (fun x => D x ∧ xor (v x q) (v x e) = b) (wire v g.dst) := by
  obtain ⟨c,d,u,hh⟩ := Box.and_phases ho hc gq ge ne
  refine ⟨!(xor c d),u,?_⟩
  rintro x ⟨hx,he⟩
  change v x g.dst = _
  rw [hh x hx]
  cases c <;> cases d <;> cases eq : v x q <;> cases ee : v x e <;> simp [eq,ee] at he ⊢

namespace RarePair
variable (h : RarePair σ n a q i j r p g e s₁ W)
include h

theorem impossible (dj : n.d j = 1) : False := by
  obtain ⟨u,v,ux,ui,uj,du,loc,hv,vi,vj,vu,delta⟩ := h.leaf dj
  have full := h.seven_relation dj
  have inj {w t} := h.reads.injective (i := w) (j := t) h.opt (nonconstant h.inst (by have := h.big;omega))
  have au := h.read_real (List.mem_map_of_mem ux)
  have ij := h.pair.ne h.pivot h.odd
  have iu : a i ≠ a u := fun e => ui (inj h.left ux e).symm
  have ju : a j ≠ a u := fun e => uj (inj h.right ux e).symm
  obtain ⟨z,hz,zj,zu,off⟩ := full.flip h.pair.right au ju
  let L : Sig := fun x => xor (n.v x q) (n.v x e)
  have lin : Affine σ.Dom L :=
    (h.opt.affine _ (h.first.mem h.arg)).xor (h.opt.affine _ (h.first.mem h.other))
  have diff {w x : Bits} (hw : Shift σ w) (wv : w v = false) (hx : σ.Dom x) :
      xor (L x) (L (xorDir x w)) = xor (xor (w (a i)) (w (a j))) (w (a u)) := by
    unfold L
    rw [xor_exchange,delta _ hw wv _ hx]
    have eq := h.value.diff hx (dom_translate hx hw)
    change xor (n.v x q) (n.v (xorDir x w) q) = _ at eq
    have hl : BoolLinearForm (xor11 (a i) (a j)) := boolLinear_pair114 _ _
    rw [eq,hl.map_xor,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    rfl
  have zv := off _ hv vj vu
  have even (x) (hx : σ.Dom x) : L x = L (xorDir x z) := by
    apply bxor_false145
    rw [diff hz zv hx,off _ h.pair.left ij iu,zj,zu]
    rfl
  have varies : ¬Fixed (MatchOn σ (a j) (a u)) L := by
    intro fixed
    obtain ⟨τ,_,_,_,dom,_⟩ := full.match_chart h.pair.right au ju
    obtain ⟨t,ht,away⟩ := full.spare (W := [a i,a j,a u,v]) (by simp)
    simp at away
    obtain ⟨w,hw,wi,_,rest⟩ := full.flip h.pair.left ht (Ne.symm away.1)
    have wj := rest _ h.pair.right ij.symm (Ne.symm away.2.1)
    have wu := rest _ au iu.symm (Ne.symm away.2.2.1)
    have wv := rest _ hv vi (Ne.symm away.2.2.2)
    have hx := (dom _).mp (base τ)
    have hy : MatchOn σ (a j) (a u) (xorDir τ.x0 w) :=
      ⟨dom_translate hx.1 hw,by simpa [signBit,xorDir,wj,wu] using hx.2⟩
    have eq := diff hw wv hx.1
    rw [fixed.eq hx hy,Bool.xor_self,wi,wj,wu] at eq
    contradiction
  obtain ⟨d,block⟩ := Box.opposite_block (h.fit.run.sound _ h.first.gate) h.first.conj
    h.arg h.other h.apart
  obtain ⟨x,hx,he,nt⟩ := full.sensitive h.pair.right au ju hz zj zu off lin varies even d
  have hy := dom_translate hx.1 hz
  have same := block.eq ⟨hx.1,he⟩ ⟨hy,(even _ hx.1).symm.trans he⟩
  obtain ⟨k,tail⟩ := h.tail
  apply nt
  apply tail.run.agree_used hx.1 hy
  rw [tail.value']
  intro w hw hd
  rw [tail.inputs] at hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact same
  obtain ⟨we,wx⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hw
  have wj : w ≠ j := by rintro rfl;have := tail.right_degree;omega
  have wu : w ≠ u := by
    rintro rfl
    have := List.count_pos_iff.mpr (loc.resolve_left we)
    have := tail.degree ((List.mem_erase_of_ne we).mpr wx)
    omega
  have zw := off _ (h.read_real (List.mem_map_of_mem wx))
    (fun e => wj (inj wx h.right e)) (fun e => wu (inj wx ux e))
  exact bxor_false145 ((h.reads.delta hz hx.1 w wx).trans zw)

end RarePair

theorem ClosePair.impossible (h : ClosePair σ n a q i j r p g e s₁) : False := by
  obtain ⟨W,rare⟩ := h.rare
  exact h.single_input.elim rare.rev.impossible rare.impossible

#print axioms ClosePair.impossible

end KnuthNet
