import KnuthConjecture.Network.FiveShift

set_option autoImplicit false

/-! # A shared input of the first two XORs is impossible

Keep the other two inputs at a parity making the literals of the
AND opposite. Toggling the shared variable now has no effect, yet
the test is sensitive to that variable on this parity face.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Nat → Sig}
  {p q g : Box} {i j k : Nat} {x y : Bits}

namespace FiveGates

variable (h : FiveGates σ n a b)
include h

theorem form (hp : BottomXor n p) (hi : p.reads i) (hj : p.reads j) (ne : j ≠ i) :
    Same σ.Dom (n.port p.dst) (xor11 (a i) (a j)) := by
  apply (h.xor_form hp).trans
  apply Same.of_eq
  intro t _
  rcases Box.inputs hi hj ne.symm with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [xor11,l,r,Bool.xor_comm]

theorem sides (d : FirstProduct n g p q) (hi : p.reads i) (hi' : q.reads i)
    (hj : p.reads j) (hk : q.reads k) (nj : j ≠ i) (nk : k ≠ i) :
    j ≠ k ∧ Same σ.Dom (fun t => xor (n.v t p.dst) (n.v t q.dst)) (xor11 (a j) (a k)) := by
  have eq := (h.form d.fst hi hj nj).xor (h.form d.snd hi' hk nk)
  have he : Same σ.Dom (fun t => xor (n.v t p.dst) (n.v t q.dst))
      (xor11 (a j) (a k)) := eq.trans (Same.of_eq (by intro t _; unfold xor11;rw [xor_exchange];simp))
  refine ⟨?_,he⟩
  intro e
  have fixed : Fixed σ.Dom (fun t => xor (n.v t p.dst) (n.v t q.dst)) :=
    he.fixed ⟨false,fun t _ => by simp [xor11,e]⟩
  obtain ⟨z,hz,_,change,fix⟩ := h.isolate d.fst.mem d.fst.gate
  have qt := fix _ d.snd.mem (fun e => d.ne (congrArg Box.dst e.symm))
  have same := fixed.eq (base σ) (dom_translate (base σ) hz)
  have hq := bxor_false145 ((h.xor_delta d.snd hz (base σ)).trans qt)
  have hp := (h.xor_delta d.fst hz (base σ)).trans change
  simp [hq] at same
  simp [same] at hp

theorem stop (d : FirstProduct n g p q) (hi : p.reads i) (hi' : q.reads i)
    (hx : σ.Dom x) (hy : σ.Dom y) (rest : ∀ t ∈ n.X, t ≠ i → n.v x t = n.v y t)
    (eq : n.v x g.dst = n.v y g.dst) : target σ x = target σ y := by
  have two := (Net.two_uses d.fst.mem hi d.snd.mem hi'
    (fun e => d.ne (congrArg Box.dst e)) (List.mem_append_left _ (d.fst.input hi))
    (h.twice _ (d.fst.input hi))).2
  apply h.fit.run.result.agree hx hy
  apply Classical.byContradiction
  intro diff
  have bad : n.o = i ∨ n.o = p.dst ∨ n.o = q.dst := by
    refine h.masks.chain.track_change h.fit.run.sound hx hy
      (fun t => t = i ∨ t = p.dst ∨ t = q.dst)
      (fun t ht he => .inl (Classical.byContradiction fun ne => he (rest t ht ne))) ?_ diff
    intro t ht ne changed
    have only (r) (hr : t.reads r) (e : r = i ∨ r = p.dst ∨ r = q.dst) :
        t.dst = i ∨ t.dst = p.dst ∨ t.dst = q.dst := by
      rcases e with rfl | rfl | rfl
      · exact .inr ((two.2 t ht hr).imp (congrArg Box.dst) (congrArg Box.dst))
      · exact (ne ((d.sole.only t ht hr).symm ▸ eq)).elim
      exact (ne ((d.other.only t ht hr).symm ▸ eq)).elim
    exact changed.elim (only _ (.inl rfl)) (only _ (.inr rfl))
  exact bad.elim (Ne.symm two.1) (fun u => u.elim (Ne.symm d.sole.out) (Ne.symm d.other.out))

theorem impossible : False := by
  obtain ⟨g,p,q,d⟩ := h.first
  obtain ⟨i,hi,hi'⟩ := h.common d
  obtain ⟨j,hj,nj⟩ := hi.other (h.diff d.fst.mem)
  obtain ⟨k,hk,nk⟩ := hi'.other (h.diff d.snd.mem)
  obtain ⟨ne,same⟩ := h.sides d hi hi' hj hk nj nk
  obtain ⟨r,s,t,gate⟩ := Box.and_phases (h.fit.run.sound _ d.mem) d.gate d.left d.right d.ne
  obtain ⟨c,phase⟩ := same.phase
  let l := xor11 (a j) (a k)
  let e := xor c (xor r (!s))
  have off (x) (hx : σ.Dom x) (he : l x = e) : n.v x g.dst = t := by
    have ph : xor (n.v x p.dst) (n.v x q.dst) = xor r (!s) := by
      rw [phase x hx]
      change xor c (l x) = _
      simp [he,e]
    have opp : xor (xor r (n.v x p.dst)) (xor s (n.v x q.dst)) = true := by
      rw [xor_exchange,ph]
      simp
    rw [gate _ hx]
    cases a' : xor r (n.v x p.dst) <;> simp [a'] at opp ⊢
    simp [opp]
  have form : BoolLinearForm l := boolLinear_pair114 _ _
  have mem := d.fst.input hi
  have mj := d.fst.input hj
  have mk := d.snd.input hk
  obtain ⟨u,hu⟩ := h.independent_solo h.signs mem
  obtain ⟨v,hv⟩ := h.independent_solo h.signs mj
  obtain ⟨m,hm,ho⟩ := hv.shift.pivot form (by
    simp [l,xor11,hv.flip,h.solo mj hv mk ne.symm])
  have zero : l u = false := by simp [l,xor11,h.solo mem hu mj nj,h.solo mem hu mk nk]
  obtain ⟨x,hx,he,diff⟩ := hu.sensitive h.inst
    (by rw [h.signs,h.dim];decide) form hm ho zero e
  have hy := dom_translate hx hu.shift
  apply diff
  refine h.stop d hi hi' hx hy (fun j hj nj =>
    bxor_false145 ((h.reads.delta hu.shift hx j hj).trans (h.solo mem hu hj nj)))
    ((off x hx he).trans (off _ hy ?_).symm)
  rw [form.map_xor,he,zero,Bool.xor_false]

#print axioms impossible

end FiveGates

theorem Equality.five_ordinary (h : Equality σ n a) (ip : Below Sharp σ)
    (hd : σ.Fp.length = 5) (hm : σ.Re.length = 5) (hb : Balanced σ)
    (hy : n.Y = []) : Symmetry σ n a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,bad⟩ := h.five_gates ip hd hm hb hy hn
  exact bad.impossible

end KnuthNet
