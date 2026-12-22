import KnuthConjecture.LowerBound.HBlock

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false

def Pair9 (gd : GateDef) (u v : Wire) : Prop :=
  (gd.lhs = u ∧ gd.rhs = v) ∨ (gd.rhs = u ∧ gd.lhs = v)

namespace Pair9
variable {gd : GateDef} {u v : Wire}

theorem swap (p : Pair9 gd u v) : Pair9 gd v u := by
  rcases p with ⟨l,r⟩ | ⟨r,l⟩
  · exact .inr ⟨r,l⟩
  · exact .inl ⟨l,r⟩

theorem read (p : Pair9 gd u v) : gd.lhs = u ∨ gd.rhs = u :=
  p.imp And.left And.left

theorem ne (p : Pair9 gd u v) (nd : gd.lhs ≠ gd.rhs) : u ≠ v := by
  intro e
  apply nd
  rcases p with ⟨l,r⟩ | ⟨r,l⟩ <;> rw [l,r,e]

theorem ok {C : Circuit} {d : Nat} {hd : d < C.length}
    (p : Pair9 C[d] u v) (wf : WF C) : wireRefOk d u := by
  have hw := WFFrom_get 0 C wf d hd
  rcases p.read with e | e
  · rw [← e]; simpa using hw.1
  · rw [← e]; simpa using hw.2

theorem value {C : Circuit} {d : Nat} {hd : d < C.length}
    (p : Pair9 C[d] u v) (wf : WF C) {a : Bool} (fn : C[d].fn = .xorLike a)
    (x : Nat → Bool) : gv11 C d x = xor (xor (wv11 C x u) (wv11 C x v)) a := by
  rw [gv_eval11 wf hd,fn]
  rcases p with ⟨l,r⟩ | ⟨r,l⟩
  · rw [l,r]; rfl
  · rw [l,r,Bool.xor_comm (wv11 C x u)]; rfl

end Pair9
namespace C9
open X11
variable {σ : State145} {m d e : Nat} {a b c : Bool}

abbrev Reads (g : GateDef) (w : Wire) := g.lhs = w ∨ g.rhs = w

structure Fork (σ : State145) (m d e : Nat) (a b c : Bool) : Prop where
  hm : m < σ.c.length
  first : ∀ j (hj : j < σ.c.length), j < m → ∃ t, σ.c[j].fn = .xorLike t
  dm : d < m
  em : e < m
  ne : d ≠ e
  pd : ports145 σ.c (.gate d) = 1
  pe : ports145 σ.c (.gate e) = 1
  pos : (σ.c[m].lhs = .gate d ∧ σ.c[m].rhs = .gate e ∧ σ.c[m].fn = .andLike a b c) ∨
    (σ.c[m].rhs = .gate d ∧ σ.c[m].lhs = .gate e ∧ σ.c[m].fn = .andLike b a c)

theorem Fork.swap (f : Fork σ m d e a b c) : Fork σ m e d b a c := by
  refine ⟨f.hm,f.first,f.em,f.dm,f.ne.symm,f.pe,f.pd,?_⟩
  rcases f.pos with ⟨l,r,t⟩ | ⟨l,r,t⟩
  · exact .inr ⟨r,l,t⟩
  · exact .inl ⟨r,l,t⟩

theorem Fork.pair (f : Fork σ m d e a b c) : Pair9 (σ.c[m]'(f.hm)) (.gate d) (.gate e) :=
  f.pos.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)

theorem Fork.dl (f : Fork σ m d e a b c) : d < σ.c.length := Nat.lt_trans f.dm f.hm

theorem Fork.lin (f : Fork σ m d e a b c) (h : Min11 σ) : LinGate11 σ.c d :=
  linGate_of_prefix11 h.inst.pre.wf m f.first d f.dm f.dl

theorem Fork.eval (f : Fork σ m d e a b c) (h : Min11 σ) (v : Point) :
    gv11 σ.c m v = xor (and (xor (gv11 σ.c d v) a) (xor (gv11 σ.c e v) b)) c := by
  rw [gv_eval11 h.inst.pre.wf f.hm]
  rcases f.pos with ⟨l,r,t⟩ | ⟨l,r,t⟩
  · rw [l,r,t]; rfl
  · rw [l,r,t,evalGate,Bool.and_comm]; rfl

theorem only {j k : Nat} {w : Wire} (hj : j < σ.c.length) (hk : k < σ.c.length)
    (read : Reads σ.c[j] w) (one : ports145 σ.c w = 1) (r : Reads σ.c[k] w) : k = j := by
  apply Classical.byContradiction
  intro ne
  have pos := one_le_ports145 (mem_removeAt_idx11 σ.c j k hk ne) r
  have eq := ports_removeAt_eq145 w σ.c j hj
  rcases read with h | h <;> rw [ite_eq_left h] at eq <;> omega

theorem Fork.sole (f : Fork σ m d e a b c) {j : Nat} (hj : j < σ.c.length)
    (read : Reads σ.c[j] (.gate d)) : j = m :=
  only f.hm hj f.pair.read f.pd read

theorem Fork.next (f : Fork σ m d e a b c) (h : Min11 σ) : m+1 < σ.c.length := by
  apply Nat.lt_of_not_ge
  intro le
  have last : circuitOutput σ.c = gv11 σ.c m := funext fun v =>
    getLastD_eq_getD145 _ m (by rw [runCircuitAux_length]; have := f.hm; omega) false
  obtain ⟨p,hp,ho⟩ := h.lin_pivot11 f.dl (f.lin h)
  let l := lsig11 σ.c d
  obtain ⟨u,cheap⟩ : ∃ u, cost11 σ l p u ≤ 6 := by
    have := cost_avg11 h.inst l hp false
    by_cases q : cost11 σ l p false ≤ 6
    · exact ⟨_,q⟩
    · exact ⟨!false,by omega⟩
  have lin := linGate_boolLinear11 h.inst.pre.wf (f.lin h)
  have ht := netCutSub h.inst lin hp ho u
  have high : 10 < phi11 (cut11 σ l p u) := by
    have := h.size5.2.2.2
    unfold cost11 at cheap; omega
  have eq (v) (hv : (cut11 σ l p u).Dom v) :
      circuitOutput (cut11 σ l p u).c v =
      xor (and (xor (xor u (gv11 σ.c d (fun _ => false))) a) (xor (gv11 σ.c e v) b)) c := by
    rw [ht.target v hv,last,f.eval h,gv_cut11 _ _ ((cut_dom11 h.inst lin hp ho u v).mp hv).2]
  apply Int.not_le.mpr high
  apply affine11_out _ ht.inst
  cases s : xor (xor u (gv11 σ.c d (fun _ => false))) a with
  | false =>
    apply outAffine_of_linear11 (l := fun _ => false) ⟨rfl,fun _ _ => rfl⟩ c
    intro v hv; rw [eq v hv,s]; simp
  | true =>
    apply outAffine_of_linear11 (linGate_boolLinear11 h.inst.pre.wf (f.swap.lin h))
      (xor (gv11 σ.c e (fun _ => false)) (xor b c))
    intro v hv
    rw [eq v hv,s,gv_dom11 σ.c e v]
    simp

theorem Fork.high (f : Fork σ m d e a b c) (h : Min11 σ) : 19 ≤ phi11 σ := by
  have := f.next h
  have := f.dm
  have := f.em
  have := f.ne
  have := h.size5.1
  have bad := h.bad
  unfold pot11 vWeight37 at bad
  omega

theorem firstFork (h : Min11 σ) : ∃ m d e a b c, Fork σ m d e a b c := by
  let P (k : Nat) := ∃ hk : k < σ.c.length, ∃ a b c, σ.c[k].fn = .andLike a b c
  have pre (k : Nat) (hk : k < σ.c.length) (hn : ¬ P k) :
      ∃ a, σ.c[k].fn = .xorLike a := by
    cases t : σ.c[k].fn with
    | xorLike a => exact ⟨_,rfl⟩
    | andLike a b c => exact (hn ⟨hk,a,b,c,t⟩).elim
  have ex : ∃ j, P j := by
    apply Classical.byContradiction
    intro no
    have pos := h.size.1
    let j := σ.c.length - 1
    have hj : j < σ.c.length := by unfold j; omega
    have lin := linGate_of_prefix11 h.inst.pre.wf σ.c.length
      (fun k hk _ => pre k hk (fun e => no ⟨k,e⟩)) j hj hj
    have out : circuitOutput σ.c = gv11 σ.c j := funext fun v =>
      getLastD_eq_getD145 _ j (by rw [runCircuitAux_length]; unfold j; omega) false
    exact nonaffine11 h.inst h.bad (outAffine_of_linear11
      (linGate_boolLinear11 h.inst.pre.wf lin) (gv11 σ.c j (fun _ => false))
      (fun v _ => by rw [out]; exact gv_dom11 _ _ _))
  obtain ⟨m,⟨hm,a,b,c,fn⟩,mn⟩ := exists_firstConst145 P ex
  have first := fun j hj lt => pre j hj (mn j lt)
  have priv (w : Wire) (r : Reads σ.c[m] w) : ports145 σ.c w = 1 := by
    have := one_le_ports145 (List.getElem_mem hm) r
    apply Nat.le_antisymm _ this
    apply Nat.le_of_not_gt
    intro hp
    cases w with
    | const t => exact r.elim ((h.operands hm).1 t).1 ((h.operands hm).1 t).2
    | inp i => exact h.case3 hm a b c fn r hp
    | gate j => exact h.case8Closed hm first a b c fn r hp
  have pl := priv _ (.inl rfl)
  have pr := priv _ (.inr rfl)
  obtain ⟨hl,hr⟩ := wf_operands145 σ.c h.inst.pre.wf m hm
  obtain ⟨nc,ne⟩ := h.operands hm
  cases l : σ.c[m].lhs with
  | const t => exact ((nc t).1 l).elim
  | inp i => exact (h.case4 hm a b c fn _ (.inl ⟨l,rfl⟩) pr).elim
  | gate d =>
    cases r : σ.c[m].rhs with
    | const t => exact ((nc t).2 r).elim
    | inp i => exact (h.case4 hm a b c fn _ (.inr ⟨r,rfl⟩) pl).elim
    | gate e =>
      rw [l] at hl pl
      rw [r] at hr pr
      exact ⟨m,d,e,a,b,c,hm,first,hl,hr,fun eq => ne (by rw [l,r,eq]),pl,pr,.inl ⟨l,r,fn⟩⟩

end C9
