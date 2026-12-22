import KnuthConjecture.LowerBound.HBlock

set_option autoImplicit false
namespace C9
variable {σ : State145} {d p k i j : Nat}

def Coll (σ : State145) (d i j : Nat) : Prop :=
  i ∈ σ.S ∧ j ∈ σ.S ∧ i ≠ j ∧ X11.Same σ (xor11 i j) (gv11 σ.c d)

theorem isolated (h : Min11 σ) (hd : LinGate11 σ.c d) (hij : Coll σ d i j)
    (unique : ∀ a b, Coll σ d a b → (a = i ∧ b = j) ∨ (a = j ∧ b = i)) :
    (∀ a ∈ σ.S, ¬ X11.Same σ (input11 a) (xor11 i j)) ∧
    ∀ a ∈ σ.S, ∀ b ∈ σ.S, a ≠ b → X11.Same σ (xor11 a b) (xor11 i j) →
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  obtain ⟨_,_,_,s,hg⟩ := hij
  constructor
  · rintro a ha ⟨t,ht⟩
    apply h.separate hd.xor.choose (.inp a) trivial (by simpa using ha) (xor s t)
    intro v hv
    change gv11 σ.c d v = xor (input11 a v) (xor s t)
    rw [ht v hv, hg v hv, Bool.xor_assoc _ s t, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rintro a ha b hb ne ⟨t,ht⟩
    exact unique a b ⟨ha,hb,ne,xor s t,fun v hv => by rw [ht v hv,hg v hv,Bool.xor_assoc]⟩

theorem colOfFixed {P : State145} (h : P.Pre) (hf : X11.Fixed P (xor11 i j)) :
    colEq145 P.Fp P.dir i j = true := by
  obtain ⟨a,ha⟩ := hf
  have h0 : P.Dom P.x0 := ⟨[], by funext u; rw [spanShift_eq_dotB, dotB_nil_right, Bool.xor_false]⟩
  have e0 := ha _ h0
  rw [colEq_lin145 _ _ h.chart.nodup]
  intro v
  have e := ha _ (show P.Dom (pt145 P.Fp P.dir P.x0 v) from pt145_mem _ _ _ _)
  simp only [xor11,pt145] at e e0
  rw [Bool.xor_assoc, Bool.xor_left_comm (lin145 _ _ _ i), ← Bool.xor_assoc, e0] at e
  have ef : xor (lin145 P.Fp P.dir v i) (lin145 P.Fp P.dir v j) = false := by
    apply bxor_cancel145 (c := a)
    rw [Bool.xor_comm _ a, e, Bool.false_xor]
  exact bxor_cancel145 (ef.trans (Bool.xor_self _).symm)

theorem colOfColl (h : Min11 σ) (hd : LinGate11 σ.c d) (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c d (σ.dir p) = true) (e : Bool) (hc : Coll σ d i j) :
    colEq145 (σ.Fp.erase p) (pivotDirection (lsig11 σ.c d) σ.dir p) i j = true := by
  obtain ⟨_,_,_,a,ha⟩ := hc
  apply colOfFixed (sect145_pre h.inst.pre (lsig11 σ.c d) hp e)
  refine ⟨xor (xor e (gv11 σ.c d (fun _ => false))) a,fun v hv => ?_⟩
  obtain ⟨dom,eq⟩ := (sect145_dom h.inst.pre.chart
    (linGate_boolLinear11 h.inst.pre.wf hd) hp ho e v).mp hv
  rw [ha v dom,gv_cut11 _ _ eq]

theorem collOfCol (h : Min11 σ) (hd : LinGate11 σ.c d) (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c d (σ.dir p) = true) (hi : i ∈ σ.S) (hj : j ∈ σ.S) (ne : i ≠ j)
    (hc : colEq145 (σ.Fp.erase p) (pivotDirection (lsig11 σ.c d) σ.dir p) i j = true) :
    Coll σ d i j := by
  let f := lsig11 σ.c d
  let b := gv11 σ.c d (fun _ => false)
  let a := xor (pivotBase f σ.dir p false σ.x0 i) (pivotBase f σ.dir p false σ.x0 j)
  have diff := section_pair_distinct145 h.inst.distinct hi hj ne hc
  have flip : xor (pivotBase f σ.dir p true σ.x0 i) (pivotBase f σ.dir p true σ.x0 j)
      = !a := by
    rw [show true = !false by rfl, pivotBase_flip145]
    unfold xorDir
    rw [Bool.eq_not_of_ne (Ne.symm diff)]
    exact bxor_flip145 _ _ _
  refine ⟨hi,hj,ne,xor b a,fun v hv => ?_⟩
  have hv' : (sect145 σ f p (f v)).Dom v :=
    (sect145_dom h.inst.pre.chart (linGate_boolLinear11 h.inst.pre.wf hd)
      hp ho (f v) v).mpr ⟨hv,rfl⟩
  have eq := dom_colEq145 (sect145_pre h.inst.pre f hp (f v)).chart hv' hc
  change v i = xor (v j) (xor (pivotBase f σ.dir p (f v) σ.x0 i)
    (pivotBase f σ.dir p (f v) σ.x0 j)) at eq
  have ev : gv11 σ.c d v = xor (f v) b := gv_dom11 _ _ _
  rw [xor11,eq,ev,Bool.xor_assoc (f v),← Bool.xor_assoc b,Bool.xor_self,Bool.false_xor,
    Bool.xor_comm _ (v j),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  cases f v
  · exact (Bool.false_xor a).symm
  · rw [flip,Bool.true_xor]

private theorem signedNe (s t u : Bool)
    (hz : ((if s then 2 else 1 : Nat) +
      (if u then 2 * (if t then 2 else 1) else (if t then 2 else 1))) % 3 = 0) :
    s ≠ xor u t := by
  intro eq
  subst s
  have hn : (if t then 2 else 1 : Nat) % 3 ≠ 0 := by split <;> omega
  cases u
  · simp only [Bool.false_xor, Bool.false_eq_true, ite_false] at hz
    omega
  · have eq : (if xor true t then 2 else 1 : Nat) + (if t then 2 else 1 : Nat) = 3 := by
      rw [Bool.true_xor]; split <;> simp_all
    simp only [ite_true] at hz
    omega

theorem expose (h : Min11 σ) (hd : LinGate11 σ.c d) (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c d (σ.dir p) = true) (e : Bool)
    (hk : k ∈ pairZ145 (sect145 σ (lsig11 σ.c d) p e)) :
    ∃ j, Coll σ d k j ∧ k ∈ (cut11 σ (lsig11 σ.c d) p e).S ∧
      k ∉ (cut11 σ (lsig11 σ.c d) p e).Re ∧ k ∈ (cut11 σ (lsig11 σ.c d) p (!e)).Re ∧
      (∀ i ∈ σ.S, (cleanSub145 (sect145 σ (lsig11 σ.c d) p e) i).1 = some k ↔ i=k ∨ i=j) ∧
      (∀ v, (cut11 σ (lsig11 σ.c d) p e).Dom v → xor (v k) (σ.sign k) ≠ xor (v j) (σ.sign j)) := by
  let f := lsig11 σ.c d
  let P := sect145 σ f p e
  have hP : P.Pre := sect145_pre h.inst.pre f hp e
  obtain ⟨rep,hl⟩ := List.mem_filter.mp hk
  obtain ⟨hlen,hz⟩ : (mem145 P k).length = 2 ∧ mcoef145 P k % 3 = 0 := of_decide_eq_true hl
  have hnd : (mem145 P k).Nodup := hP.Renodup.filter _
  have ks : k ∈ P.S := ((mem_nz145 P k).mp ((mem_reps145 _ k).mp rep).1).1
  have sub : ∀ i ∈ cls145 P k, i ∈ mem145 P k :=
    mem_of_length145 _ _ hnd (fun a ha => (mem_cls_of_mem145 _ hP.realSub ha).1)
      (by rw [hlen]; exact section_cls_le_distinct145 h.inst.pre h.inst.distinct f p e k)
  have km := sub k (cls_self145 _ ks)
  obtain ⟨j, hj⟩ : ∃ j, (mem145 P k).erase k = [j] :=
    List.length_eq_one_iff.mp (by rw [List.length_erase_of_mem km, hlen])
  have jm : j ∈ (mem145 P k).erase k := by rw [hj]; simp
  have jk : j ≠ k := ((List.Nodup.mem_erase_iff hnd).mp jm).1
  obtain ⟨jc,_,_,jr⟩ := mem_cls_of_mem145 _ hP.realSub (List.mem_of_mem_erase jm)
  obtain ⟨js,col⟩ := (mem_cls145 _ k j).mp jc
  have kr : rep145 P k = k := ((mem_reps145 _ k).mp rep).2
  have coll := collOfCol h hd hp ho ks js jk.symm col
  have sw := phase_swap_distinct145 h.inst.pre h.inst.distinct hp e (ell := f) rep hlen
  have other : mcoef145 (sect145 σ f p (!e)) k % 3 ≠ 0 := fun h0 => (sw.mp h0) hz
  refine ⟨j,coll,rep,fun hin => (of_decide_eq_true (List.mem_filter.mp hin).2) hz,
    List.mem_filter.mpr ⟨rep,decide_eq_true other⟩,?_,?_⟩
  · intro i hi
    have si : i ∈ P.S := hi
    have re : (cleanSub145 P i).1 = some k ↔ i ∈ mem145 P k := by
      rw [cleanSub_fst145,ite_eq_left si]
      have ir : i ∈ P.Re := by
        have h0 := no_aux11 h
        unfold aux145 at h0
        exact mem_of_length145 σ.Re σ.S h.inst.pre.Renodup h.inst.pre.realSub (by omega) i hi
      cases z : zeroCol145 P.Fp P.dir i <;> simp [mem145,ir,z]
    rw [re]
    have pm := (List.perm_cons_erase km).mem_iff (a := i)
    simp [hj] at pm
    exact pm
  · intro v hv
    have hv' : P.Dom v := hv
    have hvj := dom_colEq145 hP.chart hv' (colEq_symm145 col)
    have hsum : mcoef145 P k = gam145 P k + gam145 P j := by
      unfold mcoef145
      rw [sum_map_erase145 _ _ k km,hj]
      simp
    rw [hsum] at hz
    unfold gam145 kappa145 at hz
    rw [kr,jr,Bool.xor_self,ite_eq_right Bool.false_ne_true] at hz
    have hn := signedNe (σ.sign k) (σ.sign j) (xor (P.x0 j) (P.x0 k)) hz
    rw [hvj,Bool.xor_assoc]
    exact fun eq => hn (bxor_cancel145 ((Bool.xor_comm _ (v k)).trans
      (eq.trans (Bool.xor_comm _ _))))

theorem real (h : Min11 σ) (hi : i ∈ σ.S) : i ∈ σ.Re := by
  have h0 := no_aux11 h
  unfold aux145 at h0
  exact mem_of_length145 σ.Re σ.S h.inst.pre.Renodup h.inst.pre.realSub (by omega) i hi

theorem priced (h : Min11 σ) {l : Signal11} (hp : p ∈ σ.Fp) (e : Bool)
    (hc : 5 < cost11 σ l p e) (hc' : 3 < cost11 σ l p (!e)) :
    hOne145 (sect145 σ l p e) = 0 ∧ cost11 σ l p e + cost11 σ l p (!e) = 12 ∧
    cost11 σ l p e = 6 + 2 * (((pairZ145 (sect145 σ l p e)).length : Int) -
      (pairZ145 (sect145 σ l p (!e))).length) ∧
    (cost11 σ l p e = 6 ∨ cost11 σ l p e = 8) := by
  have hp1 := cost_pair11 h.inst l hp e
  have hp2 := cost_exact11 h.inst l hp e
  dsimp only at hp1 hp2
  rw [← pairZ_swap_distinct145 h.inst.pre h.inst.distinct l hp e] at hp2
  have := cost_even11 σ l p e
  omega

theorem collRep (h : Min11 σ) (hd : LinGate11 σ.c d) (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c d (σ.dir p) = true) (e : Bool)
    (hn : hOne145 (sect145 σ (lsig11 σ.c d) p e) = 0)
    (hb : pairZ145 (sect145 σ (lsig11 σ.c d) p (!e)) = []) (hc : Coll σ d i j) :
    let P := sect145 σ (lsig11 σ.c d) p e
    rep145 P i ∈ pairZ145 P ∧ (cleanSub145 P i).1 = some (rep145 P i) ∧
      (cleanSub145 P j).1 = some (rep145 P i) := by
  let P := sect145 σ (lsig11 σ.c d) p e
  have col := colOfColl h hd hp ho e hc
  obtain ⟨hi,hj,ne,_⟩ := hc
  have hir : i ∈ P.Re := real (σ := σ) h hi
  have hjr : j ∈ P.Re := real (σ := σ) h hj
  have zi : zeroCol145 P.Fp P.dir i = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    have pos : 0 < hOne145 P := List.length_pos_of_mem (List.mem_filter.mpr ⟨hir,hz⟩)
    exact (Nat.ne_of_gt pos) hn
  have zj : zeroCol145 P.Fp P.dir j = false := (zeroCol_congr145 _ _ col).symm.trans zi
  have eq := rep_congr145 P hi col
  have mem := rep_mem_reps145 P ((mem_nz145 P i).mpr ⟨hi,zi⟩)
  have both : (mem145 P (rep145 P i)).length = 2 := by
    have le := section_class_distinct145 h.inst.pre h.inst.distinct hp e mem
    have ge := nodup_length_le145 [i,j] (mem145 P (rep145 P i)) (by simp [ne]) (by
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact mem_mem145 P hir zi
      · rw [eq]; exact mem_mem145 P hjr zj)
    have bound : (mem145 P (rep145 P i)).length ≤ 2 := Nat.le_trans le.2.2.1 le.2.1
    simp only [List.length_cons,List.length_nil] at ge
    omega
  have zero : mcoef145 P (rep145 P i) % 3 = 0 := by
    apply Classical.byContradiction
    intro nz
    have mh : rep145 P i ∈ pairB145 P := List.mem_filter.mpr ⟨mem,decide_eq_true ⟨both,nz⟩⟩
    rw [pairZ_swap_distinct145 h.inst.pre h.inst.distinct _ hp e] at hb
    exact List.not_mem_nil (hb ▸ mh)
  exact ⟨List.mem_filter.mpr ⟨mem,decide_eq_true ⟨both,zero⟩⟩,
    (show (cleanSub145 P i).1 = some (rep145 P i) by rw [cleanSub_fst145,ite_eq_left (show i ∈ P.S from hi),zi]; rfl),
    (show (cleanSub145 P j).1 = some (rep145 P i) by rw [cleanSub_fst145,ite_eq_left (show j ∈ P.S from hj),zj,eq]; rfl)⟩

theorem classify (h : Min11 σ) (hd : LinGate11 σ.c d) (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c d (σ.dir p) = true) (e : Bool)
    (hc : 5 < cost11 σ (lsig11 σ.c d) p e) (hc' : 3 < cost11 σ (lsig11 σ.c d) p (!e))
    (hz : ∀ u, cost11 σ (lsig11 σ.c d) p u = (if u=e then 6 else 4) →
      pairZ145 (sect145 σ (lsig11 σ.c d) p u) = []) :
    (cost11 σ (lsig11 σ.c d) p e = 6 ∧ cost11 σ (lsig11 σ.c d) p (!e) = 6 ∧
      ∀ i j, ¬ Coll σ d i j) ∨
    (cost11 σ (lsig11 σ.c d) p e = 8 ∧ cost11 σ (lsig11 σ.c d) p (!e) = 4 ∧
      ∃ k j, k ∈ pairZ145 (sect145 σ (lsig11 σ.c d) p e) ∧ Coll σ d k j ∧
        (∀ i l, Coll σ d i l → (i=k ∧ l=j) ∨ (i=j ∧ l=k)) ∧
        ∀ v, (cut11 σ (lsig11 σ.c d) p e).Dom v → xor (v k) (σ.sign k) ≠ xor (v j) (σ.sign j)) := by
  obtain ⟨zero,sum,eq,price⟩ := priced h hp e hc hc'
  rcases price with six | eight
  · have empty := hz e (by simpa using six)
    have other : pairZ145 (sect145 σ (lsig11 σ.c d) p (!e)) = [] := by
      rw [empty,List.length_nil] at eq
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine .inl ⟨six,by omega,fun i j coll => ?_⟩
    have mem := (collRep h hd hp ho e zero other coll).1
    rw [empty] at mem
    exact List.not_mem_nil mem
  · have other := hz (!e) (by rw [ite_eq_right (by simp)]; omega)
    rw [other,List.length_nil] at eq
    obtain ⟨k,single⟩ := List.length_eq_one_iff.mp
      (show (pairZ145 (sect145 σ (lsig11 σ.c d) p e)).length = 1 by omega)
    have mem : k ∈ pairZ145 (sect145 σ (lsig11 σ.c d) p e) := by rw [single]; simp
    obtain ⟨j,coll,_,_,_,only,sign⟩ := expose h hd hp ho e mem
    refine .inr ⟨eight,by omega,k,j,mem,coll,?_,sign⟩
    intro i l c
    obtain ⟨m,ci,cl⟩ := collRep h hd hp ho e zero other c
    rw [single] at m
    rw [List.mem_singleton.mp m] at ci cl
    have mi := (only i c.1).mp ci
    have ml := (only l c.2.1).mp cl
    have ne := c.2.2.1
    grind

open ValidateWeightedGENormalization (referencesInput)

theorem Coll.swap (h : Coll σ d i j) : Coll σ d j i := by
  obtain ⟨hi,hj,ne,a,eq⟩ := h
  exact ⟨hj,hi,ne.symm,a,fun v hv => (Bool.xor_comm _ _).trans (eq v hv)⟩

/-- A cancelling representative may be fixed for free. When the original circuit
reads neither member, remove the representative without losing any direction. -/
theorem tight (h : Min11 σ) (high : 19 ≤ phi11 σ) (hd : LinGate11 σ.c d) (hp : p ∈ σ.Fp)
    (ho : lsig11 σ.c d (σ.dir p) = true) (e : Bool)
    (hk : k ∈ pairZ145 (sect145 σ (lsig11 σ.c d) p e))
    (he : cost11 σ (lsig11 σ.c d) p e ≤ 8) (he' : cost11 σ (lsig11 σ.c d) p (!e) ≤ 8) :
    (∃ τ, X11.Sub σ τ ∧ τ.Fp.length < σ.Fp.length ∧
      (∀ v, τ.Dom v → lsig11 σ.c d v = e) ∧ phi11 σ - phi11 τ ≤ cost11 σ (lsig11 σ.c d) p e ∧
      ∃ i j, Coll σ d i j ∧ referencesInput σ.c i = true ∧
        X11.Fixed τ (input11 i) ∧ X11.Fixed τ (input11 j)) ∨
    (∃ τ, Inst11 τ ∧ τ.Fp.length < σ.Fp.length ∧
      (∀ v, τ.Dom v → σ.Dom v ∧ lsig11 σ.c d v = e ∧ circuitOutput τ.c v = circuitOutput σ.c v) ∧
      (∀ i, referencesInput σ.c i = true → X11.Atom τ (input11 i)) ∧ phi11 σ - phi11 τ ≤ 2) := by
  let l := lsig11 σ.c d
  let P := sect145 σ l p e
  let ρ := cut11 σ l p e
  let ρ' := cut11 σ l p (!e)
  have lin := linGate_boolLinear11 h.inst.pre.wf hd
  have sub : X11.Sub σ ρ := X11.netCutSub h.inst lin hp ho e
  have hP : P.Pre := sect145_pre h.inst.pre l hp e
  have dim : ρ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 l hp e)
  have phase (v) (hv : ρ.Dom v) := ((cut_dom11 h.inst lin hp ho e v).mp hv).2
  obtain ⟨j,coll,ks,kn,kr,only,sign⟩ := expose h hd hp ho e hk
  by_cases used : referencesInput σ.c k = true ∨ referencesInput σ.c j = true
  · left
    obtain ⟨q,hq,hqk,b,cheap⟩ := fix_aux11 sub.inst ks kn
    let τ := cut11 ρ (input11 k) q b
    have hl : BoolLinearForm (input11 k) := coordinateEvaluation_boolLinear k
    have st : X11.Sub ρ τ := X11.netCutSub sub.inst hl hq hqk b
    have dim' : τ.Fp.length < ρ.Fp.length := Nat.le_of_eq (cut_dim11 _ hq b)
    have fk (v) (hv : τ.Dom v) : v k = b := ((cut_dom11 sub.inst hl hq hqk b v).mp hv).2
    have fixedK : X11.Fixed τ (input11 k) := ⟨b,fk⟩
    have col := colOfColl h hd hp ho e coll
    have fixedJ : X11.Fixed τ (input11 j) := by
      refine ⟨xor b (xor (P.x0 j) (P.x0 k)),fun v hv => ?_⟩
      rw [input11,dom_colEq145 hP.chart (st.dom v hv) (colEq_symm145 col),fk v hv]
    refine ⟨τ,X11.compRP sub st,by omega,fun v hv => phase v (st.dom v hv),?_,?_⟩
    · change phi11 ρ - phi11 τ ≤ 0 at cheap
      change phi11 σ - phi11 τ ≤ phi11 σ - phi11 ρ
      omega
    · rcases used with u | u
      · exact ⟨k,j,coll,u,fixedK,fixedJ⟩
      · exact ⟨j,k,coll.swap,u,fixedJ,fixedK⟩
  right
  have unused : referencesInput ρ.c k = false := by
    apply Bool.eq_false_iff.mpr
    intro read
    obtain ⟨i,b,ri,eq⟩ := referencesInput_sub145 (cleanSub145 P) σ.c k read
    have si := h.inst.pre.covers i ri
    rcases (only i si).mp (congrArg Prod.fst eq) with rfl | rfl
    · exact used (.inl ri)
    · exact used (.inr ri)
  have unused' : referencesInput ρ'.c k = false :=
    Bool.eq_false_iff.mpr fun read => Bool.false_ne_true
      (unused.symm.trans (reads_half11 σ l p (!e) e k read))
  have inst' : Inst11 ρ' := cut_inst11 h.inst l hp (!e)
  change phi11 σ - phi11 ρ ≤ 8 at he
  change phi11 σ - phi11 ρ' ≤ 8 at he'
  have acc := inst'.accepts (by omega)
  obtain ⟨τ,inst,circ,len,keys,_,price,_,dom⟩ :=
    erase_aux11 sub.inst inst' rfl rfl rfl ks kn kr unused unused' acc
  refine ⟨τ,inst,by omega,?_,?_,by omega⟩
  · intro v hv
    have hv' := (dom v).mp hv
    exact ⟨sub.dom v hv',phase v hv',by rw [circ]; exact sub.target v hv'⟩
  intro i ri
  have si : i ∈ P.S := h.inst.pre.covers i ri
  by_cases zi : zeroCol145 P.Fp P.dir i = true
  · exact .inl ⟨P.x0 i,fun v hv => dom_zeroCol145 hP.chart ((dom v).mp hv) zi⟩
  have mem : rep145 P i ∈ ρ.S :=
    rep_mem_reps145 P ((mem_nz145 P i).mpr ⟨si,Bool.eq_false_iff.mpr zi⟩)
  have ne : rep145 P i ≠ k := by
    intro eq
    have same : cleanSub145 P i = (some k,kappa145 P i) := by
      simp only [cleanSub145,ite_eq_left si,ite_eq_right zi,eq]
    exact Bool.false_ne_true (unused.symm.trans (referencesInput_sub_of145 _ _ _ _ _ ri same))
  refine .inr ⟨rep145 P i,by rw [keys]; exact (List.mem_erase_of_ne ne).mpr mem,kappa145 P i,?_⟩
  intro v hv
  exact dom_colEq145 hP.chart ((dom v).mp hv) (rep_colEq145 P si).2

end C9
