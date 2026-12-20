import KnuthConjecture.Network.ThreePorts

set_option autoImplicit false

/-! # Independent changes within each of the three groups -/

namespace KnuthChart

open KnuthMatrix KnuthNet

/-- A direction changing precisely the two indicated real signs. -/
def FlipPair (σ : State145) (i j : Nat) : Prop :=
  ∃ z, Shift σ z ∧ z i = true ∧ z j = true ∧
    ∀ l ∈ σ.Re, l ≠ i → l ≠ j → z l = false

structure Direct (σ : State145) (u i j : Nat) : Prop where
  rel : Relates σ [u,i,j]
  left : FlipPair σ i u
  right : FlipPair σ j u

variable {σ : State145} {i j u : Nat} {B : List Nat}

theorem Direct.swap (h : Direct σ u i j) : Direct σ u j i :=
  ⟨h.rel.perm ((List.Perm.swap _ _ _).cons _),h.right,h.left⟩

private theorem flip_other (h : FreeOn σ B) (hi : i ∈ B) (hj : j ∈ B)
    (hu : Relates σ [u,i,j]) (ho : ∀ v ∈ σ.Re, v ∉ B → v ≠ u →
      ∃ r ∈ B, ∃ s ∈ B, r ≠ i ∧ s ≠ i ∧ PairAt σ (input11 v) r s) : FlipPair σ i u := by
  obtain ⟨z,hz,hz'⟩ := h.unit i
  have hn : j ≠ i := Ne.symm (fun e => (List.nodup_cons.mp
    (List.nodup_cons.mp hu.nd).2).1 (List.mem_singleton.mpr e))
  refine ⟨z, hz, by simp [hz' _ hi, unitDir], ?_, ?_⟩
  · have := hu.pair.dir (coordinateEvaluation_boolLinear _) hz
    simpa [hz' _ hi, hz' _ hj, unitDir, hn, input11] using this.symm
  intro v hv he he'
  by_cases hm : v ∈ B
  · simp [hz' _ hm, unitDir, he]
  obtain ⟨r, hr, s, hs, hr', hs', h'⟩ := ho v hv hm he'
  have := h'.dir (coordinateEvaluation_boolLinear _) hz
  simpa [hz' _ hr, hz' _ hs, unitDir, hr', hs', input11] using this.symm

theorem FreeOn.direct (h : FreeOn σ B) (hi : i ∈ B) (hj : j ∈ B)
    (hu : Relates σ [u,i,j]) (ho : ∀ v ∈ σ.Re, v ∉ B → v ≠ u →
      ∃ r ∈ B, ∃ s ∈ B, r ≠ i ∧ s ≠ i ∧ r ≠ j ∧ s ≠ j ∧ PairAt σ (input11 v) r s) :
    Direct σ u i j := by
  refine ⟨hu, flip_other h hi hj hu ?_, flip_other h hj hi
    (hu.perm ((List.Perm.swap _ _ _).cons _)) ?_⟩
  · intro v hv hm he
    obtain ⟨r, hr, s, hs, a,b,_,_,hp⟩ := ho v hv hm he
    exact ⟨_,hr,_,hs,a,b,hp⟩
  intro v hv hm he
  obtain ⟨r, hr, s, hs, _,_,a,b,hp⟩ := ho v hv hm he
  exact ⟨_,hr,_,hs,a,b,hp⟩

end KnuthChart

namespace KnuthNet.Three

open KnuthMatrix KnuthChart TableSearch

variable {σ : State145} {n : Net} {a : Nat → Nat} {G : Program}
  {o i j r s d t u v w : Nat} {V : Values} {R : List Nat}

/-- A direct summand together with its actual input positions. -/
structure Group (σ : State145) (X : List Nat) (a : Nat → Nat)
    (G : Program) (o u i j : Nat) : Prop where
  direct : Direct σ u i j
  unread : u ∉ X.map a
  first : i ∈ X.map a
  second : j ∈ X.map a
  gate : Together X a G o i j

theorem Group.swap (h : Group σ n.X a G o u i j) : Group σ n.X a G o u j i :=
  ⟨h.direct.swap,h.unread,h.second,h.first,h.gate.swap⟩

theorem exchange (R : List Nat) :
    (i :: j :: r :: s :: R).Perm (r :: s :: i :: j :: R) :=
  (List.perm_append_comm (l₁ := [i,j]) (l₂ := [r,s])).append_right R

theorem Reading.five_group (h : Reading σ n a G V o)
    (hp : σ.Re.Perm (u :: v :: n.X.map a)) (hb : (n.X.map a).Perm [i,j,r,s,t])
    (hu : Relates σ [u,i,j]) (hv : Relates σ [v,r,s]) :
    Group σ n.X a G o u i j := by
  have hn := hp.nodup_iff.mp h.inst.normal.Renodup
  have hd := hb.nodup_iff.mp (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
  have hi := hb.mem_iff.mpr (show i ∈ [i,j,r,s,t] by simp)
  have hj := hb.mem_iff.mpr (show j ∈ [i,j,r,s,t] by simp)
  refine ⟨h.free.direct hi hj hu ?_, fun e => (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ e),
    hi,hj,h.five_match hp hb hu hv⟩
  intro y hy he he'
  have eq : y = v := by simpa [hp.mem_iff,he,he'] using hy
  subst y
  simp at hd
  exact ⟨r,hb.mem_iff.mpr (by simp),s,hb.mem_iff.mpr (by simp),
    by omega,by omega,by omega,by omega,hv.pair⟩

theorem Reading.six_group (h : Reading σ n a G V o)
    (hp : σ.Re.Perm (u :: v :: w :: n.X.map a)) (hb : (n.X.map a).Perm [i,j,r,s,d,t])
    (hu : Relates σ [u,i,j]) (hv : Relates σ [v,r,s]) (hw : Relates σ [w,d,t]) :
    Group σ n.X a G o u i j := by
  have hn := hp.nodup_iff.mp h.inst.normal.Renodup
  have hd := hb.nodup_iff.mp (List.nodup_cons.mp
    (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2).2
  have hi := hb.mem_iff.mpr (show i ∈ [i,j,r,s,d,t] by simp)
  have hj := hb.mem_iff.mpr (show j ∈ [i,j,r,s,d,t] by simp)
  refine ⟨h.free.direct hi hj hu ?_, fun e => (List.nodup_cons.mp hn).1
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)), hi,hj,(h.six_match hp hb hu hv hw).2⟩
  intro y hy he he'
  have eq : y = v ∨ y = w := by simpa [hp.mem_iff,he,he'] using hy
  simp at hd
  rcases eq with rfl | rfl
  · exact ⟨r,hb.mem_iff.mpr (by simp),s,hb.mem_iff.mpr (by simp),
      by omega,by omega,by omega,by omega,hv.pair⟩
  exact ⟨d,hb.mem_iff.mpr (by simp),t,hb.mem_iff.mpr (by simp),
    by omega,by omega,by omega,by omega,hw.pair⟩

def Classified (σ : State145) (X : List Nat) (a : Nat → Nat) (G : Program) (o : Nat) : Prop :=
  ∃ u v i j r s, Group σ X a G o u i j ∧ Group σ X a G o v r s ∧
    ((∃ t, σ.Re.Perm (u :: v :: X.map a) ∧ (X.map a).Perm [i,j,r,s,t] ∧
      (bias σ + signZ (triple σ u i j) + signZ (triple σ v r s)) % 3 = 0) ∨
    (∃ w d t, σ.Re.Perm (u :: v :: w :: X.map a) ∧ (X.map a).Perm [i,j,r,s,d,t] ∧
      Group σ X a G o w d t ∧ (bias σ + signZ (triple σ u i j) + signZ (triple σ v r s) +
        signZ (triple σ w d t)) % 3 = 0))

theorem Reading.classify (h : Reading σ n a G V o) (he : Equality σ n a)
    (hk : σ.Re.length + 3 = 2 * σ.Fp.length) : Classified σ n.X a G o := by
  rcases he.three_groups hk with ⟨_,u,v,i,j,r,s,t,hp,hb,hu,hv,hs⟩ |
    ⟨_,u,v,w,i,j,r,s,d,t,hp,hb,hu,hv,hw⟩
  · exact ⟨u,v,i,j,r,s,h.five_group hp hb hu hv,
      h.five_group (hp.trans (.swap _ _ _)) (hb.trans (exchange _)) hv hu,
      .inl ⟨_,hp,hb,hs⟩⟩
  have hu' := hu.relates h.inst (hp.mem_iff.mpr (by simp))
  have hv' := hv.relates h.inst (hp.mem_iff.mpr (by simp))
  have hw' := hw.relates h.inst (hp.mem_iff.mpr (by simp))
  refine ⟨u,v,i,j,r,s,h.six_group hp hb hu' hv' hw',
    h.six_group (hp.trans (.swap _ _ _)) (hb.trans (exchange _)) hv' hu' hw',
    .inr ⟨w,d,t,hp,hb,?_,(h.six_match hp hb hu' hv' hw').1⟩⟩
  exact h.six_group (hp.trans (((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)))
    (hb.trans ((((exchange []).cons j).cons i).trans (exchange _))) hw' hu' hv'

#print axioms Reading.classify

theorem classified (h : Equality σ n a) (hk : σ.Re.length + 3 = 2 * σ.Fp.length)
    (hy : n.Y = []) (hr : n.R = []) : Classified σ n.X a n.G n.o := by
  obtain ⟨hd,_,_,hp⟩ := h.three_size hk
  have hc : Chain n.X n.G n.o := by simpa [Net.U, hy] using h.opt.run.chain
  have hu : ∀ i ∈ n.X, i ∈ refs n.G n.o := by
    intro i hi
    have hu := h.opt.used i hi
    simpa [Net.L, hr, Net.P, mem_ports, Net.U, hy, hi] using hu
  have hg : n.G.length ≤ n.X.length := by
    have hv := h.price
    simp [Net.price, Net.gates, hr] at hv
    omega
  have ha : Active σ.Dom (target σ) n.X n.G n.v n.o :=
    ⟨hc, h.opt.run.sound, h.opt.run.result, h.opt.live, hu, h.opt.run.lin.inputs,
     h.opt.different (nonconstant h.inst (by omega))⟩
  have rd : Reading σ n a n.G n.v n.o := ⟨h.inst, h.free hd, fun _ => h.read_real,
    ha, hg, fun i hi => (h.reads i hi).2⟩
  exact rd.classify h hk

#print axioms classified


end KnuthNet.Three
