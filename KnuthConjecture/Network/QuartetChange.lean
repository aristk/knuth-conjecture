import KnuthConjecture.Network.JoinGate

set_option autoImplicit false

/-! # A second representation of each point of the equalized triple

The primary q and just one of the signed summands of the triple
change together. Their signs are opposite, so the answer is unchanged.
-/

namespace KnuthNet.HighPair

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m t : Net} {a : Nat → Nat} {q p l r u i j : Nat}
  {W : List Nat} {b : Bool} {z : Bits} {g : Box}
  (h : HighPair σ τ n m a q p l r u i j b W)
include h

theorem flip (he : EqualTriple σ ρ W u (a i) (a j)) (hs : Solo ρ (a q) z) :
    ∃ w, Shift σ w ∧ (∀ t ∈ W, w t = z t) ∧
      ∀ x, ρ.Dom x → target σ (xorDir x w) = target ρ x := by
  obtain ⟨hl,hr⟩ := Face.product h.face h.direct he
  have zs := hs.shift.lift he.sub
  have zi := (hl.shift hs.shift).trans hs.flip
  have zj := (hr.shift hs.shift).trans hs.flip
  have rel := h.direct.rel
  have zu : z u = true := by
    have hh := h.face.frequency (h.face.old _ rel.pair.left) (h.face.old _ rel.pair.right)
      (h.face.old _ (rel.real _ List.mem_cons_self))
      (fun _ hw => rel.pair.dir (coordinateEvaluation_boolLinear _) hw) zs
    simpa [zi,zj,input11,hs.flip] using hh.symm
  obtain ⟨v,hv⟩ := (h.face.mobile h.direct).left
  let w := xorDir z v
  have rest (t) (ht : t ∈ W) : w t = z t := by
    have nd := (List.nodup_append.mp
      (show ([u,a i,a j] ++ W).Nodup from h.perm.nodup_iff.mp h.inst.normal.Renodup)).2.2
    have hh := hv.rest t (h.perm.mem_iff.mpr (by simp [ht]))
      (fun e => nd _ (by simp : a i ∈ [u,a i,a j]) _ ht e.symm)
      (fun e => nd _ List.mem_cons_self _ ht e.symm)
    simp [w,xorDir,hh]
  refine ⟨w,zs.add hv.shift,rest,?_⟩
  have wj : w (a j) = true := by
    have mob := h.face.mobile h.direct
    simp [w,xorDir,zj,hv.rest _ mob.real.2.2 mob.distinct.2.2.symm mob.distinct.2.1]
  have wi : w (a i) = false := by simp [w,xorDir,zi,hv.first]
  have wu : w u = false := by simp [w,xorDir,zu,hv.second]
  have wq := (rest _ h.main).trans hs.flip
  have hw := (List.perm_cons_erase h.main)
  intro x hx
  obtain ⟨hx',ei,ej⟩ := (he.dom x).mp hx
  have eq := h.product hx'
  rw [ei,ej,Bool.xor_self,Bool.xor_false] at eq
  have same (t) (ht : w t = false) : term σ (xorDir x w) t = term σ x t := by
    simp [term,signBit,xorDir,ht]
  have swap (t) (ht : w t = true) : term σ (xorDir x w) t = signZ (!(signBit σ x t)) := by
    simp [term,signBit,xorDir,ht]
  have other (t) (ht : t ∈ W.erase (a q)) : term σ (xorDir x w) t = term σ x t := by
    have nd := (List.nodup_append.mp
      (show ([u,a i,a j] ++ W).Nodup from h.perm.nodup_iff.mp h.inst.normal.Renodup)).2.1
    obtain ⟨ne,hm⟩ := nd.mem_erase_iff.mp ht
    exact same t ((rest t hm).trans (hs.rest _ (he.real ▸ hm) ne))
  rw [he.answer x hx]
  apply Bool.eq_iff_iff.mpr
  rw [target_iff h.fit.inst,target_iff h.fit.inst,sum_map_perm_int145 _ h.perm,
    sum_map_perm_int145 (term σ x) h.perm]
  simp only [List.map_cons,List.sum_cons,same _ wi,same _ wu,swap _ wj,
    sum_map_perm_int145 _ hw]
  rw [List.map_congr_left other,swap _ wq]
  simp only [term,ej,eq,Bool.not_not]
  omega

theorem toggle (he : EqualTriple σ ρ W u (a i) (a j)) (hs : Solo ρ (a q) z)
    (join : Joined m t g l r) (run : Runs σ.Dom (target σ) t) :
    ∃ w, Shift σ w ∧ (∀ x, ρ.Dom x → target σ (xorDir x w) = target ρ x) ∧
      ∀ x, ρ.Dom x → ∀ e ∈ t.X, xor (t.v x e) (t.v (xorDir x w) e) =
        decide (e = q ∨ e = g.dst) := by
  obtain ⟨w,hw,rest,ans⟩ := h.flip he hs
  have inj {e} (hm : e ∈ n.X) := h.reads.injective h.opt
    (nonconstant h.inst (by have := h.big; omega)) hm h.prim.input
  have ordinary (e) (ht : e ∈ t.X) (hn : e ≠ g.dst) :
      e ∈ n.X ∧ w (a e) = z (a e) ∧ z (a e) = decide (e = q) := by
    obtain ⟨hm,ne,ne'⟩ := join.old ht hn
    have hx := (h.rest _ hm ne ne').1
    have hh := h.real _ hm ne ne'
    refine ⟨hx,rest _ hh,?_⟩
    by_cases hq : e = q
    · simp [hq,hs.flip]
    simp [hq,hs.rest _ (he.real ▸ hh) (fun v => hq (inj hx v))]
  have change (x) (hx : ρ.Dom x) (e) (ht : e ∈ t.X) (hn : e ≠ g.dst) :
      xor (t.v x e) (t.v (xorDir x w) e) = decide (e = q) := by
    obtain ⟨hm,eq,et⟩ := ordinary e ht hn
    rw [join.val,h.val,h.reads.delta hw (he.sub _ hx) e hm,eq,et]
  have fixed (v) (hv : v ∈ [l,r]) : Fixed ρ.Dom (t.port v) := by
    rw [Net.port,join.val]
    exact (h.on_section he).2 _ hv
  have const (v) (hv : v ∈ [l,r]) (x y) (hx : ρ.Dom x) (hy : ρ.Dom y) :
      t.v (xorDir x w) v = t.v (xorDir y w) v := by
    have subw (x) (hx : ρ.Dom x) := dom_translate (he.sub _ hx) hw
    have same (e) (hm : e ∈ n.X) :
        xor (n.v (xorDir x w) e) (n.v (xorDir y w) e) = xor (n.v x e) (n.v y e) := by
      change xor (n.port e _) (n.port e _) = xor (n.port e _) (n.port e _)
      rw [(h.reads _ hm).2.diff (subw _ hx) (subw _ hy),(h.reads _ hm).2.diff (he.sub _ hx)
        (he.sub _ hy)]
      unfold coord xorDir
      rw [xor_exchange,Bool.xor_self,Bool.xor_false]
    have same' : Same σ.Dom (m.port v) (fun x =>
        xor (n.v x q) (n.v x (if v = l then i else j))) := by
      have nd := h.dist
      simp at nd hv
      rcases hv with rfl | rfl
      · simpa using h.first_wire
      simpa [Ne.symm nd.2] using h.second_wire
    have ht : (if v = l then i else j) ∈ n.X := by split <;> first | exact h.left | exact h.right
    have ef : m.v x v = m.v y v := by rw [← join.val]; exact (fixed v hv).eq hx hy
    apply bxor_false145
    rw [join.val]
    change xor (m.port v _) (m.port v _) = false
    change m.port v x = m.port v y at ef
    rw [same'.diff (subw _ hx) (subw _ hy),xor_exchange,same _ h.prim.input,same _ ht,
      ← xor_exchange,← same'.diff (he.sub _ hx) (he.sub _ hy),ef,Bool.xor_self]
  have opposite (x) (hx : ρ.Dom x) : t.v x g.dst ≠ t.v (xorDir x w) g.dst := by
    have ma : g.a ∈ [l,r] ∧ g.b ∈ [l,r] := by
      rcases join.pair with ⟨a',b'⟩ | ⟨a',b'⟩ <;> simp [a',b']
    obtain ⟨F,op⟩ := Box.table (h.run.sound _ join.gate)
    have kv (x y) (hx : ρ.Dom x) (hy : ρ.Dom y) : t.v x g.dst = t.v y g.dst := by
      rw [join.val]
      apply op.agree (he.sub _ hx) (he.sub _ hy)
      rw [← join.val]
      exact (show ∀ {a b c d}, a = b → c = d → F a c = F b d from fun ha hb => by rw [ha,hb]) ((fixed _ ma.1).eq hx hy) ((fixed _ ma.2).eq hx hy)
    have kv' (x y) (hx : ρ.Dom x) (hy : ρ.Dom y) :
        t.v (xorDir x w) g.dst = t.v (xorDir y w) g.dst := by
      rw [join.val]
      apply op.agree (dom_translate (he.sub _ hx) hw) (dom_translate (he.sub _ hy) hw)
      rw [← join.val]
      exact (show ∀ {a b c d}, a = b → c = d → F a c = F b d from fun ha hb => by rw [ha,hb]) (const _ ma.1 x y hx hy) (const _ ma.2 x y hx hy)
    intro eq
    obtain ⟨y,hy,hy',diff⟩ := free_sensitive (inst11_of_inst37 he.clean)
      (by have := he.price; have := h.big; omega) hs.real hs.shift hs.flip hs.rest
    apply diff
    rw [← ans _ hy,he.answer _ hy']
    apply run.agree (dom_translate (he.sub _ hy) hw) (he.sub _ hy')
    intro e ht
    by_cases hn : e = g.dst
    · rw [hn,kv' _ _ hy hx,← eq,kv _ _ hx hy']
    obtain ⟨hm,_,ez⟩ := ordinary e ht hn
    suffices eq : xor (t.v y e) (t.v (xorDir y w) e) = xor (t.v y e) (t.v (xorDir y z) e) from
      Bool.xor_right_inj.mp eq
    rw [change _ hy _ ht hn,join.val,h.val,← ez,h.reads.delta (hs.shift.lift he.sub) (he.sub _ hy) _ hm]
  refine ⟨w,hw,ans,fun x hx e ht => ?_⟩
  by_cases hn : e = g.dst
  · rw [hn]
    simp [bne_iff_ne.mpr (opposite _ hx)]
  simp [hn,change x hx e ht hn]

#print axioms flip
#print axioms toggle

end KnuthNet.HighPair
