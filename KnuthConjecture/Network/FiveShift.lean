import KnuthConjecture.Network.FiveStart
import KnuthConjecture.Network.SoloPair

set_option autoImplicit false

/-! # The two bottom XORs must have a common input

Change just the first XOR mask while the second XOR blocks. This
preserves the answer. If the two input pairs were disjoint, the
two free signs of the first pair would detect the change.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Nat → Sig}
  {p q g : Box} {i j : Nat} {G : Program} {U : List Nat} {o : Nat}
  {x y z u v : Bits} {D : Domain} {l : Values}

theorem Chain.mask_diff (hc : Chain U G o) (hs : Sound D l G) (hx : D x) (hy : D y)
    (w : Bits) (read : ∀ i ∈ U, xor (l x i) (l y i) = w i)
    (rule : ∀ g ∈ G, w g.dst = if g.conj then false else xor (w g.a) (w g.b))
    (ok : ∀ g ∈ G, g.conj = true →
      l x g.dst = l y g.dst ∨ (w g.a = false ∧ w g.b = false)) :
    xor (l x o) (l y o) = w o := by
  induction G generalizing U with
  | nil => exact read _ hc
  | cons g G ih =>
    refine ih hc.2.2.2 hs.tail ?_ (fun _ h => rule _ (List.mem_cons_of_mem _ h))
      (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · have ha := read _ hc.1
      have hb := read _ hc.2.1
      have good := hs.head
      rw [rule _ List.mem_cons_self]
      split
      · rename_i h
        rcases ok _ List.mem_cons_self h with eq | ⟨eq,eq'⟩
        · rw [eq,Bool.xor_self]
        have la := bxor_false145 (ha.trans eq)
        have lb := bxor_false145 (hb.trans eq')
        obtain ⟨f,hf⟩ := Box.table good
        have same : l x g.dst = l y g.dst := hf.agree hx hy (by rw [la,lb])
        simp [same]
      rename_i h
      rw [Box.ok,Op,ite_eq_right h] at good
      exact (good.diff hx hy).trans ((xor_exchange _ _ _ _).trans (by simp only [wire,ha,hb]))
    exact read _ hi

namespace FiveGates

variable (h : FiveGates σ n a b)
include h

theorem injective (hi : i ∈ n.X) (hj : j ∈ n.X) (e : a i = a j) : i = j :=
  h.reads.injective h.opt (nonconstant h.inst (by have := h.large;omega)) hi hj e

theorem xor_form (hp : BottomXor n p) :
    Same σ.Dom (n.port p.dst) (xor11 (a p.a) (a p.b)) := by
  have good := h.fit.run.sound p hp.mem
  rw [Box.ok,hp.gate] at good
  exact Same.trans good ((h.reads _ hp.left).2.xor (h.reads _ hp.right).2)

theorem xor_mask (hp : BottomXor n p) (z : Bits) :
    b p.dst z = xor (z (a p.a)) (z (a p.b)) := by
  rw [h.masks.rule _ hp.mem,hp.gate,h.masks.input _ hp.left,h.masks.input _ hp.right]
  rfl

theorem xor_delta (hp : BottomXor n p) (hz : Shift σ z) (hx : σ.Dom x) :
    xor (n.v x p.dst) (n.v (xorDir x z) p.dst) = b p.dst z := by
  apply ((h.xor_form hp).diff hx (dom_translate hx hz)).trans
  rw [h.xor_mask hp]
  simp [xor11,xorDir,Bool.xor_left_comm,Bool.xor_comm]

theorem xor_both (hp : BottomXor n p) (c : Bool) : ∃ x, σ.Dom x ∧ n.v x p.dst = c := by
  obtain ⟨z,hz,_,he,_⟩ := h.isolate hp.mem hp.gate
  have ch := (h.xor_delta hp hz (base σ)).trans he
  by_cases e : n.v σ.x0 p.dst = c
  · exact ⟨_,base σ,e⟩
  refine ⟨_,dom_translate (base σ) hz,?_⟩
  rw [Bool.eq_not_of_ne e] at ch
  symm
  simpa using ch

theorem blocked (d : FirstProduct n g p q) (hz : Shift σ z)
    (fix : ∀ r ∈ n.G, r ≠ p → b r.dst z = false) :
    ∃ c, ∀ x, σ.Dom x → n.v x q.dst = c → target σ x = target σ (xorDir x z) := by
  obtain ⟨c,stop⟩ := Box.blocked_value (h.fit.run.sound _ d.mem) d.gate d.right
  refine ⟨c,fun x hx block => ?_⟩
  have hy := dom_translate hx hz
  have stable : n.v x q.dst = n.v (xorDir x z) q.dst :=
    bxor_false145 ((h.xor_delta d.snd hz hx).trans
      (fix _ d.snd.mem (fun e => d.ne (congrArg Box.dst e.symm))))
  have eq := stop.eq ⟨hx,block⟩ ⟨hy,stable.symm.trans block⟩
  have diff := h.masks.chain.mask_diff h.fit.run.sound hx hy (fun i => b i z)
    (fun i hi => (h.reads.delta hz hx i hi).trans (congrFun (h.masks.input i hi).symm z))
    (fun t ht => by rw [h.masks.rule _ ht];split <;> rfl) (by
      intro t ht hc
      by_cases e : t = g
      · exact .inl (e.symm ▸ eq)
      have same (i) (hr : t.reads i) : b i z = false := by
        obtain ⟨r,mem,rfl⟩ := h.source ht hc hr
        exact fix _ mem fun he => e (d.sole.only _ ht (he ▸ hr))
      exact .inr ⟨same _ (.inl rfl),same _ (.inr rfl)⟩)
  have last : b n.o z = false := by
    rcases List.mem_append.mp h.masks.chain.answer with prim | hm
    · exact (h.reads.no_output h.fit.run h.inst (by have := h.large;omega) prim).elim
    obtain ⟨r,hr,he⟩ := mem_ids.mp hm
    rw [← he]
    exact fix _ hr (fun e => d.sole.out ((congrArg Box.dst e.symm).trans he))
  exact h.fit.run.result.agree hx hy (bxor_false145 (diff.trans last))

theorem solo (hi : i ∈ n.X) (hu : Solo σ (a i) u) (hj : j ∈ n.X) (ne : j ≠ i) :
    u (a j) = false :=
  hu.rest _ (real_of_mem h.inst (h.reads _ hj).1) (fun e => ne (h.injective hj hi e))

theorem common (d : FirstProduct n g p q) : ∃ i, p.reads i ∧ q.reads i := by
  apply Classical.byContradiction
  intro disjoint
  obtain ⟨z,hz,_,change,fix⟩ := h.isolate d.fst.mem d.fst.gate
  obtain ⟨c,stop⟩ := h.blocked d hz fix
  obtain ⟨x,hx,hc⟩ := h.xor_both d.snd c
  have stable (i) (hr : p.reads i) (u) (hu : Solo σ (a i) u) (t) (ht : σ.Dom t) :
      n.v (xorDir t u) q.dst = n.v t q.dst := by
    have unchanged (j) (hj : q.reads j) : u (a j) = false :=
      h.solo (d.fst.input hr) hu (d.snd.input hj) (fun e => disjoint ⟨_,hr,e ▸ hj⟩)
    symm
    apply bxor_false145
    rw [h.xor_delta d.snd hu.shift ht,h.xor_mask d.snd,
      unchanged _ (.inl rfl),unchanged _ (.inr rfl)]
    rfl
  have no (i j) (hi : p.reads i) (hj : p.reads j) (fi : z (a i) = true)
      (fj : z (a j) = false) : False := by
    obtain ⟨u,hu⟩ := h.independent_solo h.signs (d.fst.input hi)
    obtain ⟨v,hv⟩ := h.independent_solo h.signs (d.fst.input hj)
    have hxu := dom_translate hx hu.shift
    have keep := (stable i hi u hu x hx).trans hc
    apply hu.split hv h.inst fi fj x
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact stop _ hx hc
    · exact stop _ hxu keep
    · exact stop _ (dom_translate hx hv.shift) ((stable j hj v hv _ hx).trans hc)
    exact stop _ (dom_translate hxu hv.shift) ((stable j hj v hv _ hxu).trans keep)
  rw [h.xor_mask d.fst] at change
  cases e : z (a p.a) with
  | false => exact no _ _ (.inr rfl) (.inl rfl) (by simpa [e] using change) e
  | true => exact no _ _ (.inl rfl) (.inr rfl) e (by simpa [e] using change)

#print axioms common

end FiveGates

end KnuthNet
