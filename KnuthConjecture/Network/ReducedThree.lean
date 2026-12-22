import KnuthConjecture.Network.ComparatorRank

set_option autoImplicit false

/-! # The residual instance on fixing three independent signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {U W B T : List Nat} {v u w : Bits} {c : Bool}

theorem solo_view (hv : View σ τ W) (hw : τ.Re = W) (hm : i ∈ W) (hs : Solo σ i v) :
    ∃ z, Solo τ i z := by
  obtain ⟨z,hz,he⟩ := hv.extend _ hs.shift
  refine ⟨_,hv.new hm,hz,(he _ hm).trans hs.flip,fun w he' hn => ?_⟩
  rw [hw] at he'
  exact (he _ he').trans (hs.rest _ (hv.old he') hn)

structure ReducedThree (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig)
    (p i j k : Nat) (U W : List Nat) : Prop extends Comparator σ n a q l p i j k U W where
  clean : Inst37 τ
  rank : τ.Fp.length + 3 = σ.Fp.length
  price : phi11 τ = phi11 σ - 12
  terms : τ.Re = W
  constant : bias τ % 3 = bias σ % 3
  signs : ∀ t ∈ W, τ.sign t = σ.sign t
  dom : ∀ w, τ.Dom w → σ.Dom w ∧ signBit σ w i = false ∧
    signBit σ w j = false ∧ signBit σ w k = false

theorem Comparator.drop (h : Comparator σ n a q l p i j k U W) :
    ∃ τ, ReducedThree σ τ n a q l p i j k U W := by
  have := h.large
  obtain ⟨⟨_,hi⟩,⟨_,hj⟩,⟨_,hk⟩⟩ := h.free
  obtain ⟨η,e,r1,f1,p1,h1,d1,_⟩ := hi.drop h.inst (by omega) h.real false (bias σ)
  obtain ⟨_,s1⟩ := solo_view h1 r1 (by simp) hj
  obtain ⟨_,s2⟩ := solo_view h1 r1 (by simp) hk
  obtain ⟨ρ,r,r2,f2,p2,h2,d2,_⟩ := s1.drop e (by omega)
    (List.Perm.of_eq r1) false (bias σ)
  obtain ⟨_,s3⟩ := solo_view h2 r2 (by simp) s2
  obtain ⟨τ,t,r3,f3,p3,h3,d3,co⟩ := s3.drop r (by omega)
    (List.Perm.of_eq r2) false (bias σ)
  refine ⟨τ,h,t,by omega,by omega,r3,co,?_,?_⟩
  · intro w hw
    exact (h3.signs w hw).trans ((h2.signs w (by simp [hw])).trans (h1.signs w (by simp [hw])))
  intro w hw
  obtain ⟨hr,hk⟩ := (d3 w).mp hw
  obtain ⟨he,hj⟩ := (d2 w).mp hr
  obtain ⟨hs,hi⟩ := (d1 w).mp he
  unfold signBit xorDir at hj hk
  rw [h2.signs k (by simp),h1.signs k (by simp)] at hk
  rw [h1.signs j (by simp)] at hj
  exact ⟨hs,hi,hj,hk⟩

def mixed (τ : State145) (l : Sig) (c : Bool) (x : Bits) : Bool :=
  decide ((bias τ + (τ.Re.map (term τ x)).sum + signZ (xor (l x) c)) % 3 = 0)

def response (τ : State145) (l : Sig) (b c : Bool) (x : Bits) :=
  if b then target τ x else mixed τ l c x

namespace ReducedThree
variable (h : ReducedThree σ τ n a q l p i j k U W)
include h

theorem varies : ¬Fixed τ.Dom (target τ) := by
  have := h.large
  have := h.price
  exact nonconstant h.clean (by omega)

theorem responds (he : ∀ t ∈ W, u t = w t)
    (ht : signBit σ u i = signBit σ u j) (hb : (signBit σ u i == signBit σ u k) = b)
    (hc : b = false → signBit σ u i = xor (l w) c) :
    response τ l b c w = target σ u := by
  have eq : (W.map (term σ u)).sum = (τ.Re.map (term τ w)).sum := by
    rw [h.terms,List.map_congr_left (f := term σ u) (g := term τ w) (by
      intro t e; simp [term,signBit,xorDir,he t e,h.signs t e])]
  have := h.constant
  apply Bool.eq_iff_iff.mpr
  rw [target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ h.real]
  simp only [List.map_cons,List.sum_cons,eq]
  cases b
  · simp only [response,Bool.false_eq_true,ite_false,mixed,decide_eq_true_eq]
    have hn := beq_eq_false_iff_ne.mp hb
    have := hc rfl
    simp only [term,← ht,Bool.eq_not_of_ne (Ne.symm hn),this]
    cases xor (l w) c <;> simp [signZ] <;> try omega
  simp only [response,ite_true,target_iff (inst11_of_inst37 h.clean),term,← ht,← beq_iff_eq.mp hb]
  omega

#print axioms Comparator.drop
theorem choices :
    ∃ e f, ∀ b c w, τ.Dom w → ∃ u, σ.Dom u ∧ n.v u p = xor e b ∧ n.v u q = xor f c ∧
      (∀ t ∈ U, n.v u t = n.v w t) ∧ response τ l b c w = target σ u := by
  obtain ⟨z,hz,zi,zj,zk,rest,odd⟩ := h.complement
  obtain ⟨v,hv⟩ := h.free.2.2
  obtain ⟨e,he⟩ := h.logic.phase
  obtain ⟨f,hf⟩ := h.paid.phase
  obtain ⟨ij,ik,jk,ni,nj,nk⟩ := h.distinct
  have vi := hv.rest i (h.real.mem_iff.mpr (by simp)) ik
  have vj := hv.rest j (h.real.mem_iff.mpr (by simp)) jk
  refine ⟨e,xor f (l v),fun b c w hw => ?_⟩
  obtain ⟨sw,wi,wj,wk⟩ := h.dom _ hw
  let t := if b then w else xorDir w v
  have ht : σ.Dom t := by unfold t;split;exact sw;exact dom_translate sw hv.shift
  have tw (x) (hx : x ∈ W) : t x = w x := by
    cases b <;> simp [t,xorDir,hv.rest _ (h.old hx) (fun e => nk (e ▸ hx))]
  have ti : signBit σ t i = false := by
    cases b <;> simp [t,signBit,xorDir,vi] at wi ⊢ <;> exact wi
  have tj : signBit σ t j = false := by
    cases b <;> simp [t,signBit,xorDir,vj] at wj ⊢ <;> exact wj
  have tk : signBit σ t k = !b := by
    cases b <;> simp [t,signBit,xorDir,hv.flip] at wk ⊢ <;> simp [wk]
  let d := xor (l t) (xor (l v) c)
  let u := if d then xorDir t z else t
  have hy : σ.Dom u := by unfold u;split;exact dom_translate ht hz;exact ht
  have uw (x) (hx : x ∈ W) : u x = w x := by unfold u; cases d <;> simp [xorDir,rest _ hx,tw _ hx]
  have uu (x) (hx : z x = true) : signBit σ u x = xor (signBit σ t x) d := by
    unfold u
    cases hd : d <;> simp [signBit,xorDir,hx]
  have ui := uu _ zi
  have uj := uu _ zj
  have uk := uu _ zk
  rw [ti,Bool.false_xor] at ui
  rw [tj,Bool.false_xor] at uj
  rw [tk] at uk
  have hb : (signBit σ u i == signBit σ u k) = b := by
    rw [ui,uk];cases b <;> cases d <;> rfl
  refine ⟨u,hy,(he _ hy).trans ?_,(hf _ hy).trans ?_,?_,
    h.responds uw (ui.trans uj.symm) hb ?_⟩
  · simp [allThree,← ui.trans uj.symm,hb]
  · have eq : l u = xor (l t) d := by
      unfold u
      split <;> rename_i hd
      · rw [h.linear.map_xor,odd,hd]
      rw [Bool.eq_false_iff.mpr hd,Bool.xor_false]
    rw [eq]
    simp [d]
  · intro j hj
    exact (h.read _ hj).2.agree hy sw (uw _ (h.read j hj).1)
  intro no
  rw [ui]
  simp [d,t,no,h.linear.map_xor]

#print axioms choices

end ReducedThree
end KnuthNet
