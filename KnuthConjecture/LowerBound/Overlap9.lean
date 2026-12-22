import KnuthConjecture.LowerBound.HBlock

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)

def Isolated11 (σ : State145) (i j : Nat) :=
  (∀ a ∈ σ.S, ¬ X11.Same σ (input11 a) (xor11 i j)) ∧
  ∀ a ∈ σ.S, ∀ b ∈ σ.S, a ≠ b → X11.Same σ (xor11 a b) (xor11 i j) →
    (a = i ∧ b = j) ∨ (a = j ∧ b = i)

namespace Overlap11
variable {σ : State145} {i j k p q : Nat} {f g : Signal11}

private theorem lin (i j : Nat) : BoolLinearForm (xor11 i j) := by
  refine ⟨rfl, fun u v => ?_⟩
  simp only [xor11, xorDir, Bool.xor_assoc, Bool.xor_left_comm]

private theorem linAdd (hf : BoolLinearForm f) (hg : BoolLinearForm g) :
    BoolLinearForm (fun v => xor (f v) (g v)) := by
  refine ⟨by simp [hf.zero,hg.zero], fun u v => ?_⟩
  simp only [hf.map_xor,hg.map_xor,Bool.xor_assoc,Bool.xor_left_comm]

private def Van (F : List Nat) (d : Nat → Nat → Bool) (f : Signal11) :=
  ∀ t ∈ F, f (d t) = false

private theorem liftVan (hf : BoolLinearForm f) {F : List Nat} {d : Nat → Nat → Bool}
    (gp : g (d p) = true) (h : Van (F.erase p) (pivotDirection g d p) f) :
    Van F d f ∨ Van F d (fun v => xor (f v) (g v)) := by
  have aux (t) (ht : t ∈ F) (ne : t ≠ p) :=
    h t ((List.mem_erase_of_ne ne).mpr ht)
  cases e : f (d p) with
  | false =>
    left
    intro t ht
    by_cases ne : t = p
    · exact ne.symm ▸ e
    have a := aux t ht ne
    unfold pivotDirection at a
    split at a
    · simpa only [hf.map_xor,e,Bool.xor_false] using a
    · exact a
  | true =>
    right
    intro t ht
    by_cases ne : t = p
    · simp [ne,e,gp]
    have a := aux t ht ne
    unfold pivotDirection at a
    cases z : g (d t) <;> simpa [z,hf.map_xor,e] using a

private theorem vanSame (hf : BoolLinearForm f) (hg : BoolLinearForm g)
    (h : Van σ.Fp σ.dir (fun v => xor (f v) (g v))) : X11.Same σ f g := by
  refine ⟨xor (f σ.x0) (g σ.x0), ?_⟩
  rintro v ⟨mask,rfl⟩
  have e := lin_span_zero11 (linAdd hf hg) (chartDirs σ.Fp σ.dir) (by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    exact h t ht) mask
  have u := bxor_false145 e
  change f (xorDir σ.x0 _) = xor (g (xorDir σ.x0 _)) _
  rw [hf.map_xor,hg.map_xor,u]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  rw [← Bool.xor_assoc (g σ.x0), Bool.xor_self, Bool.false_xor]

private theorem kernel (hf : BoolLinearForm f) (e : xor11 i j (σ.dir p) = true)
    (u : xor11 i k (pivotDirection (xor11 i j) σ.dir p q) = true)
    (h : Van ((σ.Fp.erase p).erase q)
        (pivotDirection (xor11 i k) (pivotDirection (xor11 i j) σ.dir p) q) f) :
    Van σ.Fp σ.dir f ∨ X11.Same σ f (xor11 i j) ∨ X11.Same σ f (xor11 i k) ∨
      X11.Same σ f (xor11 j k) := by
  rcases liftVan hf u h with h | h
  · rcases liftVan hf e h with v | v
    · exact .inl v
    · exact .inr (.inl (vanSame hf (lin i j) v))
  · rcases liftVan (linAdd hf (lin i k)) e h with v | v
    · exact .inr (.inr (.inl (vanSame hf (lin i k) v)))
    · refine .inr (.inr (.inr (vanSame hf (lin j k) ?_)))
      intro t ht
      have m := v t ht
      simp only [xor11,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] at m ⊢
      rw [← Bool.xor_assoc (σ.dir t i),Bool.xor_self,Bool.false_xor] at m
      exact m

private theorem twoPivots (h : Inst11 σ) (hi : i ∈ σ.S) (hj : j ∈ σ.S)
    (hk : k ∈ σ.S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ p ∈ σ.Fp, xor11 i j (σ.dir p) = true ∧
      ∃ q ∈ σ.Fp.erase p, xor11 i k (pivotDirection (xor11 i j) σ.dir p q) = true := by
  obtain ⟨p,hp,e⟩ := h.distinct i hi j hj ij
  have eq : xor11 i j (σ.dir p) = true := bne_iff_ne.mpr e
  refine ⟨p,hp,eq,?_⟩
  apply Classical.byContradiction
  intro hn
  have v : Van (σ.Fp.erase p) (pivotDirection (xor11 i j) σ.dir p) (xor11 i k) :=
    fun t ht => Bool.eq_false_iff.mpr (fun z => hn ⟨t,ht,z⟩)
  rcases liftVan (lin i k) eq v with z | z
  · obtain ⟨t,ht,ne⟩ := h.distinct i hi k hk ik
    exact ne (bxor_false145 (z t ht))
  · obtain ⟨t,ht,ne⟩ := h.distinct j hj k hk jk
    have ex := bxor_false145 (z t ht)
    exact ne (Bool.xor_right_inj.mp ex.symm)

private def row (σ : State145) (i j k p q : Nat) :=
  pivotDirection (xor11 i k) (pivotDirection (xor11 i j) σ.dir p) q

private theorem keepEq (d : Nat → Nat → Bool) (x : Signal11) (r s : Nat)
    (a : d r i = d r j) (b : d s i = d s j) :
    pivotDirection x d r s i = pivotDirection x d r s j := by
  unfold pivotDirection
  split
  · simp only [xorDir,a,b]
  · exact b

private theorem collapse (h : Inst11 σ) (hi : i ∈ σ.S) (ij : i ≠ j) (ik : i ≠ k)
    (a : Isolated11 σ i j) (b : Isolated11 σ i k) (c : Isolated11 σ j k)
    (hp : p ∈ σ.Fp) (e : xor11 i j (σ.dir p) = true)
    (hq : q ∈ σ.Fp.erase p)
    (u : xor11 i k (pivotDirection (xor11 i j) σ.dir p q) = true) :
    let S := (σ.S.erase j).erase k
    let P := (σ.Fp.erase p).erase q
    ∃ F dir, DirectionChart F dir ∧ F.length = P.length ∧ (∀ t ∈ F, t ∈ S) ∧
      (∀ m ∈ S, ∃ t ∈ F, dir t m = true) ∧
      (∀ m ∈ S, ∀ n ∈ S, m ≠ n → ∃ t ∈ F, dir t m ≠ dir t n) ∧
      (∀ x0 v, CosetPts x0 (chartDirs F dir) v ↔ CosetPts x0 (chartDirs P (row σ i j k p q)) v) := by
  intro S P
  let d := row σ i j k p q
  have hc : DirectionChart P d := directionChart_pivot _ _
    (directionChart_pivot _ _ h.pre.chart p hp) q hq
  have all (m) (hm : m ∈ S) : m ≠ k ∧ m ≠ j ∧ m ∈ σ.S :=
    ((h.pre.Snodup.erase j).mem_erase_iff.mp hm).imp_right h.pre.Snodup.mem_erase_iff.mp
  have nz (m) (hm : m ∈ S) : zeroCol145 P d m = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    have mv := (all m hm).2.2
    have v : Van P d (input11 m) := (zeroCol_true145 _ _ _).mp hz
    rcases kernel (f := input11 m) (coordinateEvaluation_boolLinear m) e u v with h0 | h1 | h2 | h3
    · obtain ⟨t,ht,htm⟩ := h.nonzero m mv
      exact Bool.false_ne_true ((h0 t ht).symm.trans htm)
    · exact a.1 m mv h1
    · exact b.1 m mv h2
    · exact c.1 m mv h3
  have sep (m) (hm : m ∈ S) (n) (hn : n ∈ S) (ne : m ≠ n) : colEq145 P d m n ≠ true := by
    intro hz
    obtain ⟨mk,mj,mv⟩ := all _ hm
    obtain ⟨nk,nj,nv⟩ := all _ hn
    have v : Van P d (xor11 m n) := by
      intro t ht
      rw [xor11,(colEq_true145 _ _ _ _).mp hz t ht,Bool.xor_self]
    rcases kernel (lin m n) e u v with h0 | h1 | h2 | h3
    · obtain ⟨t,ht,htm⟩ := h.distinct m mv n nv ne
      exact htm (bxor_false145 (h0 t ht))
    · exact (a.2 m mv n nv ne h1).elim (fun e => nj e.2) (fun e => mj e.1)
    · exact (b.2 m mv n nv ne h2).elim (fun e => nk e.2) (fun e => mk e.1)
    · exact (c.2 m mv n nv ne h3).elim (fun e => nk e.2) (fun e => mk e.1)
  obtain ⟨F,dir,cf,hs,len,sub,mx,_⟩ := exists_max145 [] S (by simp) _ P d rfl hc
    (fun _ _ _ _ hx => by cases hx)
  refine ⟨F,dir,cf,len,?_,?_,?_,hs⟩
  · intro t ht
    apply Classical.byContradiction
    intro bad
    have hi' : i ∈ S := (List.mem_erase_of_ne ik).mpr ((List.mem_erase_of_ne ij).mpr hi)
    have z := mx t ht bad i hi'
    have one : dir t t = true := by simp [cf.coordinate t ht t ht,unitDir]
    have tm : t ∈ σ.S := by
      rcases sub t ht with e | e
      · exact h.pre.pivotsSub t (List.mem_of_mem_erase (List.mem_of_mem_erase e))
      · exact (bad e).elim
    have eq : colEq145 P d i t = true := by
      apply (colEq_true145 _ _ _ _).mpr
      intro l _
      by_cases tj : t = j
      · subst t
        have h1 := pivotDirection_kernel (lin i j) σ.dir p e l
        have h2 := pivotDirection_kernel (lin i j) σ.dir p e q
        exact keepEq _ _ _ _ (bxor_false145 h2) (bxor_false145 h1)
      have tk : t = k := Classical.byContradiction (fun ne =>
        bad ((List.mem_erase_of_ne ne).mpr ((List.mem_erase_of_ne tj).mpr tm)))
      subst t
      exact bxor_false145 (pivotDirection_kernel (lin i k) _ q u l)
    rw [← colEq_same145 _ _ _ _ hc cf hs] at eq
    have := (colEq_true145 _ _ _ _).mp eq t ht
    rw [z,one] at this
    contradiction
  · intro m hm
    apply (zeroCol_false145 _ _ _).mp
    rw [zeroCol_same145 _ _ _ _ hc cf hs]
    exact nz m hm
  · intro m hm n hn ne
    apply Classical.byContradiction
    intro bad
    apply sep m hm n hn ne
    rw [← colEq_same145 _ _ _ _ hc cf hs]
    exact (colEq_true145 _ _ _ _).mpr (fun t ht =>
      Classical.byContradiction (fun h => bad ⟨t,ht,h⟩))

private def bit (b : Bool) : Nat := if b then 1 else 0
private def sign' (s : Nat → Bool) (i : Nat) (a : Nat) : Bool :=
  if a = i then !(s a) else s a

private theorem wt (s v : Nat → Bool) (i : Nat) :
    (wcontrib s i v + bit (s i)) % 3 = bit (xor (v i) (s i)) := by
  cases a : s i <;> cases b : v i <;> simp [wcontrib,bit,a,b]

private theorem phaseEq (s v : Nat → Bool) (t : Bool)
    (e : xor11 i j v = xor (xor (s i) t) (s j)) :
    xor (xor (v i) (s i)) t = xor (v j) (s j) := by
  unfold xor11 at e
  apply (Bool.xor_left_inj (z := v j)).mp
  rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_comm (v j) (s j), Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]
  rw [← Bool.xor_assoc (s i) t, Bool.xor_comm (xor (s i) t) (v j),← Bool.xor_assoc,e]
  rw [Bool.xor_comm _ (xor (s i) t),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

private def rem (R : List Nat) (i j k : Nat) := ((R.erase j).erase k).erase i
private def residue (σ : State145) (i j k : Nat) :=
  σ.r + bit (σ.sign i) + bit (σ.sign j) + bit (σ.sign k)
private def residue' (σ : State145) (i j k : Nat) :=
  residue σ i j k + 6 - 1 - bit (!(σ.sign i))

private theorem target (h : σ.Pre) (hi : i ∈ σ.Re) (hj : j ∈ σ.Re) (hk : k ∈ σ.Re)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (v : Nat → Bool) (t : Bool)
    (e : xor (xor (v i) (σ.sign i)) t = xor (v j) (σ.sign j))
    (f : xor (xor (v i) (σ.sign i)) t = xor (v k) (σ.sign k)) :
    GMOD3 σ.sign σ.r σ.Re v =
      if t then GMOD3 (sign' σ.sign i) (residue' σ i j k) ((σ.Re.erase j).erase k) v
      else GMOD3 σ.sign (residue σ i j k) (rem σ.Re i j k) v := by
  have ki := (List.mem_erase_of_ne jk.symm).mpr hk
  have ii := (List.mem_erase_of_ne ik).mpr ((List.mem_erase_of_ne ij).mpr hi)
  have old := wsumOver_erase_eq σ.sign σ.Re j hj v
  have wm : wsumOver (sign' σ.sign i) (rem σ.Re i j k) v =
      wsumOver σ.sign (rem σ.Re i j k) v := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    have ne := (((h.Renodup.erase j).erase k).mem_erase_iff.mp ha).1
    simp [wcontrib,sign',ne]
  rw [wsumOver_erase_eq _ _ k ki,wsumOver_erase_eq _ _ i ii] at old
  have new := wsumOver_erase_eq (sign' σ.sign i) _ i ii v
  unfold rem at wm ⊢
  rw [wm] at new
  have wi := wt σ.sign v i
  have wj := wt σ.sign v j
  have wk := wt σ.sign v k
  rw [← e] at wj
  rw [← f] at wk
  cases t
  · simp only [Bool.xor_false, Bool.false_eq_true,ite_false,GMOD3,
      residue] at wj wk ⊢
    apply Bool.eq_iff_iff.mpr
    constructor <;> intro he <;> apply decide_eq_true
    all_goals have := of_decide_eq_true he; omega
  · have wi' := wt (sign' σ.sign i) v i
    rw [show sign' σ.sign i i = !(σ.sign i) by simp [sign']] at wi'
    simp only [Bool.xor_not] at wi'
    have one : bit (xor (v i) (σ.sign i)) + bit (!(xor (v i) (σ.sign i))) = 1 := by
      cases xor (v i) (σ.sign i) <;> rfl
    have le : bit (!(σ.sign i)) ≤ 1 := by unfold bit; split <;> omega
    simp only [Bool.xor_true,ite_true,GMOD3,residue',residue] at wj wk ⊢
    apply Bool.eq_iff_iff.mpr
    constructor <;> intro he <;> apply decide_eq_true
    all_goals have := of_decide_eq_true he; omega

private theorem finalLoss {S : List Nat} (h : Min11 σ) (hi : i ∈ σ.S) (hj : j ∈ σ.S)
    (hk : k ∈ σ.S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ri : referencesInput σ.c i = true) (rj : referencesInput σ.c j = true)
    (rk : referencesInput σ.c k = true) {d : Circuit}
    (rd : ∀ u, referencesInput d u = true → referencesInput σ.c u = true ∧
      u ≠ i ∧ u ≠ j ∧ u ≠ k) (nd : S.Nodup) :
    (S.filter (referencesInput d)).length + 3 ≤ reads145 σ := by
  let L := S.filter (referencesInput d)
  have no (u) (hu : u ∈ L) := rd u (List.mem_filter.mp hu).2
  have uniq : (i :: j :: k :: L).Nodup := by
    have ni : i ∉ L := fun e => (no i e).2.1 rfl
    have nj : j ∉ L := fun e => (no j e).2.2.1 rfl
    have nk : k ∉ L := fun e => (no k e).2.2.2 rfl
    simp [ij,ik,jk,ni,nj,nk,show L.Nodup from nd.filter _]
  refine nodup_length_le145 _ _ uniq ?_
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact List.mem_filter.mpr ⟨hi,ri⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact List.mem_filter.mpr ⟨hj,rj⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · exact List.mem_filter.mpr ⟨hk,rk⟩
  have e := (no u hu).1
  exact List.mem_filter.mpr ⟨h.inst.pre.covers u e,e⟩

end Overlap11
open Overlap11

/-- On signed equality the three original terms cancel. The parallel slice
with the first signed bit flipped certifies that deleting the unused group
does not lower dimension. -/
theorem Min11.overlap11 {σ : State145} (h : Min11 σ) (high : 19 ≤ phi11 σ) {i j k : Nat}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ri : referencesInput σ.c i = true) (rj : referencesInput σ.c j = true)
    (rk : referencesInput σ.c k = true)
    (a : Isolated11 σ i j) (b : Isolated11 σ i k) (c : Isolated11 σ j k)
    (d : Bool → Circuit) (wf : ∀ t, WF (d t))
    (rd : ∀ t u, referencesInput (d t) u = true → referencesInput σ.c u = true ∧
      u ≠ i ∧ u ≠ j ∧ u ≠ k)
    (len : (d false).length + 3 ≤ σ.c.length)
    (out : ∀ t v, σ.Dom v → xor (xor (v i) (σ.sign i)) t = xor (v j) (σ.sign j) →
      xor (xor (v i) (σ.sign i)) t = xor (v k) (σ.sign k) →
      circuitOutput (d t) v = circuitOutput σ.c v) : False := by
  have pre := h.inst.pre
  have hi := pre.covers _ ri
  have hj := pre.covers _ rj
  have hk := pre.covers _ rk
  have real (t) (ht : t ∈ σ.S) : t ∈ σ.Re := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨p,hp,_,u,le⟩ := fix_aux11 h.inst ht hn
    exact (Int.not_le.mpr (h.cost_pos _ hp u)) le
  have ir := real _ hi
  have jr := real _ hj
  have kr := real _ hk
  obtain ⟨p,hp,e,q,hq,u⟩ := twoPivots h.inst hi hj hk ij ik jk
  obtain ⟨F,dir,cf,lf,sub,nz,sep,span⟩ := collapse h.inst hi ij ik a b c hp e hq u
  let ab (t : Bool) (x : Nat) := xor (xor (σ.sign i) t) (σ.sign x)
  let A (t : Bool) := sect145 σ (xor11 i j) p (ab t j)
  let B (t : Bool) := sect145 (A t) (xor11 i k) q (ab t k)
  let S := (σ.S.erase j).erase k
  let R := (σ.Re.erase j).erase k
  have src : ∀ t m, referencesInput (d t) m = true → m ∈ S := by
    intro t m hm
    obtain ⟨hr,_,mj,mk⟩ := rd _ _ hm
    exact (List.mem_erase_of_ne mk).mpr ((List.mem_erase_of_ne mj).mpr (pre.covers _ hr))
  have hs : S.Nodup := (pre.Snodup.erase j).erase k
  have hr : R.Nodup := (pre.Renodup.erase j).erase k
  have xr : ∀ t ∈ R, t ∈ S := by
    intro t ht
    obtain ⟨tk,ht'⟩ := (pre.Renodup.erase j).mem_erase_iff.mp ht
    obtain ⟨tj,ht''⟩ := pre.Renodup.mem_erase_iff.mp ht'
    exact (List.mem_erase_of_ne tk).mpr ((List.mem_erase_of_ne tj).mpr (pre.realSub _ ht''))
  have ir' : i ∈ R := (List.mem_erase_of_ne ik).mpr ((List.mem_erase_of_ne ij).mpr ir)
  have corr (t : Bool) (v) (hv : CosetPts (B t).x0 (chartDirs F dir) v) :
      circuitOutput (d t) v =
        if t then GMOD3 (sign' σ.sign i) (residue' σ i j k) R v
        else GMOD3 σ.sign (residue σ i j k) (R.erase i) v := by
    have dom : (B t).Dom v := (span _ _).mp hv
    have ca : (A t).Pre := sect145_pre pre _ hp _
    obtain ⟨ha,hb⟩ := (sect145_dom ca.chart (lin i k) hq u (ab t k) v).mp dom
    obtain ⟨hv',e1⟩ := (sect145_dom pre.chart (lin i j) hp e (ab t j) v).mp ha
    have ei := phaseEq σ.sign v t (i := i) (j := j) e1
    have ek := phaseEq σ.sign v t (i := i) (j := k) hb
    rw [out t v hv' ei ek,pre.output hv']
    exact target pre ir jr kr ij ik jk v t ei ek
  let ρ : State145 := ⟨d false,σ.sign,residue σ i j k,(B false).x0,S,R.erase i,F,dir⟩
  let τ : State145 := ⟨d true,sign' σ.sign i,residue' σ i j k,(B true).x0,S,R,F,dir⟩
  have hρ : Inst11 ρ := by
    refine ⟨⟨wf false,hs,hr.erase _,fun t ht => xr _ (List.mem_of_mem_erase ht),
      src false,cf,sub,?_⟩,nz,sep⟩
    exact (CorrectOnCoset_iff_pts _ _ _ _ _ _).mpr (corr false)
  have hτ : Inst11 τ := by
    refine ⟨⟨wf true,hs,hr,xr,src true,cf,sub,?_⟩,nz,sep⟩
    exact (CorrectOnCoset_iff_pts _ _ _ _ _ _).mpr (corr true)
  have dim : F.length + 2 = σ.Fp.length := by
    have lp := List.length_erase_of_mem hp
    have lq := List.length_erase_of_mem hq
    have := List.length_pos_of_mem hq
    omega
  have lS : S.length + 2 = σ.S.length := by
    have k1 := (List.mem_erase_of_ne jk.symm).mpr hk
    have l1 := List.length_erase_of_mem hj
    have l2 := List.length_erase_of_mem k1
    have := List.length_pos_of_mem k1
    unfold S
    omega
  have lR : R.length + 2 = σ.Re.length := by
    have k1 := (List.mem_erase_of_ne jk.symm).mpr kr
    have l1 := List.length_erase_of_mem jr
    have l2 := List.length_erase_of_mem k1
    have := List.length_pos_of_mem k1
    unfold R
    omega
  have eq : σ.S.length = σ.Re.length := by
    have le := nodup_length_le145 _ _ pre.Renodup pre.realSub
    have z := no_aux11 h
    unfold aux145 at z
    omega
  have h1 : 10 < phi11 τ := by
    simp only [phi11,aux145,τ] at high ⊢
    omega
  have h0 : phi11 σ - phi11 ρ = 12 := by
    have l0 := List.length_erase_of_mem ir'
    have := List.length_pos_of_mem ir'
    simp only [phi11,aux145,ρ]
    omega
  have no (t) : referencesInput (d t) i = false :=
    Bool.eq_false_iff.mpr (fun hm => (rd t _ hm).2.1 rfl)
  obtain ⟨ω,hw,_,lf',_,_,ph,w,_⟩ := erase_aux11 hρ hτ rfl rfl rfl (xr i ir')
    hr.not_mem_erase ir' (no false) (no true) (hτ.accepts h1)
  have loss := h.loss hw (show ω.Fp.length < σ.Fp.length from by
    rw [lf']; change F.length < _; omega)
  have read := finalLoss h hi hj hk ij ik jk ri rj rk (rd false) hs
  have ew : vWeight37 ρ = (d false).length + (S.filter (referencesInput (d false))).length := rfl
  have ew' : vWeight37 σ = σ.c.length + reads145 σ := rfl
  omega
