import KnuthConjecture.Network.DualBypass

set_option autoImplicit false

/-! # A fresh sign supplies a variable bias -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {x y : Bits} {q : Nat} {b : Bool} {W : List Nat} {c : Int}

def projectAt (σ : State145) (q : Nat) (x : Bits) : Bits :=
  fun i => if i = q then σ.x0 q else x i

structure FreeSign (σ τ : State145) (q : Nat) (b : Bool) (c : Int) : Prop where
  inst : Inst11 τ
  names : τ.S = q :: σ.Re
  real : τ.Re = q :: σ.Re
  rank : τ.Fp.length = σ.Fp.length + 1
  signs : ∀ i ∈ σ.Re, τ.sign i = σ.sign i
  extra : xor (τ.sign q) (σ.x0 q) = b
  constant : bias τ % 3 = c % 3
  project : ∀ x, τ.Dom x → σ.Dom (projectAt σ q x)

theorem adjoin (hi : Inst37 σ) (off : q ∉ σ.Re) (fixed : Fixed σ.Dom (coord q))
    (b : Bool) (c : Int) : ∃ τ, FreeSign σ τ q b c := by
  let W := q :: σ.Re
  let F := q :: σ.Fp
  let dir := fun i => if i = q then unitDir q else σ.dir i
  let s := fun i => if i = q then xor b (σ.x0 q) else σ.sign i
  let r := ((-c - (W.map (wt37 s)).sum) % 3).toNat
  obtain ⟨C,hw,hc,he⟩ := witness s r W
  let τ : State145 :=
    { σ with S := W, Re := W, c := C, Fp := F, dir := dir, sign := s, r := r }
  have ne {i} (hi : i ∈ σ.Re) : i ≠ q := fun e => off (e ▸ hi)
  have old {i} (e : i ∈ σ.Fp) : i ∈ σ.Re := real_of_mem hi (hi.normal.pivotsSub _ e)
  have prior {i} (e : i ∈ σ.Fp) : dir i = σ.dir i := ite_eq_right (ne (old e))
  have z (i) (e : i ∈ σ.Fp) : σ.dir i q = false := by
    have eq : xor (σ.x0 q) (σ.dir i q) = σ.x0 q :=
      fixed.eq (dom_translate (base _) (generator σ e)) (base _)
    exact Bool.xor_right_inj.mp (eq.trans (Bool.xor_false _).symm)
  have chart : DirectionChart F dir := by
    refine ⟨List.nodup_cons.mpr ⟨fun e => off (old e),hi.normal.chart.nodup⟩,?_⟩
    intro i hi' j hj
    rcases List.mem_cons.mp hi' with rfl|e
    · simp [dir]
    rw [prior e]
    rcases List.mem_cons.mp hj with rfl|ej
    · exact (z _ e).trans (unitDir_ne _ _ (ne (old e))).symm
    exact hi.normal.chart.coordinate _ e _ ej
  have nd : W.Nodup := List.nodup_cons.mpr ⟨off,hi.normal.Renodup⟩
  have pre : τ.Pre := ⟨hw,nd,nd,fun _ e => e,hc,chart,
    fun _ e => List.mem_cons.mpr ((List.mem_cons.mp e).imp_right old),
    CorrectOnCoset_of_CorrectOn _ _ _ _ _ _ he⟩
  have inst : Inst11 τ := by
    refine ⟨pre,?_,?_⟩
    · intro i hm
      rcases List.mem_cons.mp hm with rfl|e
      · exact ⟨_,List.mem_cons_self,by simp [τ,dir,unitDir_self]⟩
      obtain ⟨p,hp,hz⟩ := hi.normal.nonzero i (hi.normal.realSub _ e)
      exact ⟨_,List.mem_cons_of_mem _ hp,(congrFun (prior hp) _).trans hz⟩
    intro i hi' j hj ij
    rcases List.mem_cons.mp hi' with eq|e
    · subst i
      exact ⟨_,List.mem_cons_self,by simp [τ,dir,unitDir_self,unitDir_ne q j ij]⟩
    rcases List.mem_cons.mp hj with eq|ej
    · subst j
      exact ⟨_,List.mem_cons_self,by simp [τ,dir,unitDir_self,unitDir_ne q i ij.symm]⟩
    obtain ⟨p,hp,hd⟩ := hi.normal.distinct i (hi.normal.realSub _ e) j (hi.normal.realSub _ ej) ij
    exact ⟨_,List.mem_cons_of_mem _ hp,by change dir p i ≠ dir p j;rw [prior hp];exact hd⟩
  refine ⟨τ,inst,rfl,rfl,rfl,fun _ e => ite_eq_right (ne e),by simp [τ,s],?_,?_⟩
  · rw [bias,c0 inst]
    change (-((W.map (wt37 s)).sum + (r : Int))) % 3 = _
    unfold r
    omega
  have ed : chartDirs τ.Fp τ.dir = unitDir q :: chartDirs σ.Fp σ.dir := by
    have prior' : σ.Fp.map dir = σ.Fp.map σ.dir := List.map_congr_left (fun _ e => prior e)
    change dir q :: σ.Fp.map dir = _
    rw [prior'];simp [dir,chartDirs]
  intro x hx
  obtain ⟨mask,hx⟩ := hx
  rw [ed] at hx
  let y := fun i => xor (σ.x0 i) (spanShift (chartDirs σ.Fp σ.dir) mask.tail i)
  have hy : σ.Dom y := ⟨mask.tail,rfl⟩
  have eq : projectAt σ q x = y := by
    funext i
    by_cases ei : i = q
    · subst i
      simpa only [projectAt,ite_true] using (show σ.x0 q = y q from fixed.eq (base _) hy)
    simp only [projectAt,ite_eq_right ei,hx,y]
    cases mask <;> simp [spanShift,spanShift_nil_right37,unitDir_ne q i (Ne.symm ei),τ]
  exact eq.symm ▸ hy

/-! ## A variable bias supplied by the extra sign -/

namespace FreeSign

variable (h : FreeSign σ τ q b c)
include h

theorem price (hi : Inst37 σ) : phi11 τ = phi11 σ + 4 := by
  rw [phi11,phi11,h.rank,h.real,hi.noAux]
  simp [aux145,h.real,h.names];omega

theorem clean (hp : 10 < phi11 τ) : Inst37 τ :=
  inst37_of_inst11 h.inst (h.inst.accepts hp) (by simp [aux145,h.names,h.real])

theorem test (x : Bits) : target τ x = true ↔
    (c + signZ (xor b (xor (x q) (σ.x0 q))) + (σ.Re.map (term σ x)).sum) % 3 = 0 := by
  have sm : σ.Re.map (term τ x) = σ.Re.map (term σ x) :=
    List.map_congr_left (fun i hi => by simp [term,signBit,xorDir,h.signs _ hi])
  have eq : term τ x q = signZ (xor b (xor (x q) (σ.x0 q))) := by
    rw [← h.extra]
    simp [term,signBit,xorDir,Bool.xor_left_comm,Bool.xor_comm]
  rw [target_iff h.inst,h.real,List.map_cons,List.sum_cons,eq,sm]
  have := h.constant
  omega

end FreeSign

theorem opposite_sum (h : ∀ i ∈ W, x i ≠ y i) :
    (W.map (term σ x)).sum = -(W.map (term σ y)).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    have ne := h i List.mem_cons_self
    have e : term σ x i = -term σ y i := by
      unfold term signBit xorDir
      rw [Bool.eq_not_of_ne ne]
      cases σ.sign i <;> cases y i <;> decide
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,e,
      ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm))]
    omega

theorem disjoint_complements (hi : Inst11 σ) (hb : bias σ % 3 ≠ 0)
    (h : ∀ i ∈ σ.Re, x i ≠ y i) (hx : target σ x = true) : target σ y = false := by
  apply Bool.eq_false_iff.mpr
  intro hy
  rw [target_iff hi,opposite_sum h] at hx
  rw [target_iff hi] at hy
  omega

theorem FreeSign.select (h : FreeSign σ τ q b 0) (hi : Inst11 σ)
    (hc : bias σ % 3 = signZ b % 3)
    (he : ∀ i ∈ σ.Re, y i = xor (x i) (xor (x q) (σ.x0 q))) : target τ x = target σ y := by
  rw [Bool.eq_iff_iff,h.test,target_iff hi]
  cases e : xor (x q) (σ.x0 q)
  · have eq : σ.Re.map (term σ y) = σ.Re.map (term σ x) :=
      List.map_congr_left (fun _ hm => by simp [term,signBit,xorDir,he _ hm,e])
    rw [eq,Bool.xor_false]
    omega
  have flip : ∀ i ∈ σ.Re, x i ≠ y i := fun i hm => by simp [he _ hm,e]
  rw [opposite_sum flip,show signZ (xor b true) = -signZ b from by cases b <;> decide]
  omega

end KnuthChart
