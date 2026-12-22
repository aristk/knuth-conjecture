import KnuthConjecture.Foundations.GateEliminationTk
import KnuthConjecture.LowerBound.Nine

open ValidateWeightedGENormalization (referencesInput)
set_option autoImplicit false
namespace Rotate9

def pins (g : GateDef) (w : Wire) :=
  (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)

theorem portsSet (w : Wire) (g : GateDef) : ∀ (C : Circuit) (j : Nat) (hj : j < C.length),
    ports145 (C.set j g) w + pins C[j] w = ports145 C w + pins g w
  | [], _, h => by simp at h
  | d :: t, 0, _ => by
    change pins g w + ports145 t w + pins d w = pins d w + ports145 t w + pins g w
    omega
  | d :: t, j+1, h => by
    have hlt : j < t.length := by simpa using h
    have := portsSet w g t j hlt
    change pins d w + ports145 (t.set j g) w + pins t[j] w =
      pins d w + ports145 t w + pins g w
    omega

theorem ref_iff (C : Circuit) (i : Nat) : referencesInput C i = true ↔ 1 ≤ ports145 C (.inp i) := by
  rw [referencesInput_iff145]
  exact ⟨fun ⟨_,hg,hr⟩ => one_le_ports145 hg hr, reader_of_ports11 _ _⟩

theorem wfSet {C : Circuit} (wf : WF C) (e : Nat) (g : GateDef)
    (hl : wireRefOk e g.lhs) (hr : wireRefOk e g.rhs) : WF (C.set e g) := by
  apply WFFrom_of_forall_get
  intro j hj
  rw [Nat.zero_add,List.get_eq_getElem,List.getElem_set]
  split
  · rename_i e0
    change e = j at e0
    subst j; exact ⟨hl,hr⟩
  · simpa using WFFrom_get 0 C wf j (by simpa using hj)

theorem xorRot (u v w a b t : Bool) :
    xor (xor v w) (xor (xor a b) (!t)) =
      xor (xor (xor (xor u w) b) (xor (xor u v) a)) (!t) := by
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
  rw [← Bool.xor_assoc u u,Bool.xor_self,Bool.false_xor]

theorem andRot (u v a b c : Bool) :
    evalGate (.andLike a b c) u (xor (xor v u) (!a)) = evalGate (.andLike a b c) u v := by
  by_cases eq : u = a
  · simp [eq,evalGate]
  · have ne : u = !a := by cases a <;> cases u <;> simp_all
    rw [ne,Bool.xor_assoc v,Bool.xor_self,Bool.xor_false]

theorem andSwap (u v a b c : Bool) :
    evalGate (.andLike a b c) u v = evalGate (.andLike b a c) v u := by
  simp only [evalGate, Bool.and_comm]

variable {σ : State145} {m d e : Nat} {A B L : Wire}

theorem output (h : Min11 σ) (hm : m < σ.c.length) (hd : d < m) (he : e < m)
    (a b c s t : Bool) (fn : σ.c[m].fn = .andLike a b c)
    (pm : Pair9 σ.c[m] (.gate d) (.gate e))
    (pd : Pair9 σ.c[d] A B) (pe : Pair9 σ.c[e] A L)
    (fd : σ.c[d].fn = .xorLike s) (fe : σ.c[e].fn = .xorLike t)
    (hp : ports145 σ.c (.gate e) = 1) (ok : wireRefOk e B) :
    ∃ f, ∀ x, circuitOutput (σ.c.set e ⟨.xorLike f, B, L⟩) x = circuitOutput σ.c x := by
  have dl : d < σ.c.length := by omega
  have el : e < σ.c.length := by omega
  obtain ⟨p,hp'⟩ : ∃ p, ∀ u v, evalGate σ.c[m].fn
      (if σ.c[m].lhs = .gate d then u else xor (xor v u) (!p))
      (if σ.c[m].rhs = .gate d then u else xor (xor v u) (!p)) =
      evalGate σ.c[m].fn (if σ.c[m].lhs = .gate d then u else v)
        (if σ.c[m].rhs = .gate d then u else v) := by
    have ne := pm.ne (h.operands hm).2
    rcases pm with ⟨l,r⟩ | ⟨r,l⟩
    · exact ⟨a,fun u v => by simp only [fn,l,r,ite_true,ite_eq_right (Ne.symm ne),andRot]⟩
    · exact ⟨b,fun u v => by
        simp only [fn,l,r,ite_true,ite_eq_right (Ne.symm ne)]
        rw [andSwap,andRot,andSwap]⟩
  let f := xor (xor s t) (!p)
  let C := σ.c.set e ⟨.xorLike f,B,L⟩
  have len : C.length = σ.c.length := List.length_set
  have wf := h.inst.pre.wf
  have okL := pe.swap.ok wf
  have wc : WF C := wfSet wf _ _ ok okL
  have de : d ≠ e := fun eq => pm.ne (h.operands hm).2 (congrArg Wire.gate eq)
  refine ⟨f,fun x => ?_⟩
  have value (j : Nat) (jl : j < σ.c.length) : gv11 C j x =
      if j = e then xor (xor (gv11 σ.c e x) (gv11 σ.c d x)) (!p)
      else gv11 σ.c j x := by
    induction j using Nat.strongRecOn with
    | _ j ih =>
      have arg (w) (hw : wireRefOk j w) (ne : w ≠ .gate e) :
          wv11 C x w = wv11 σ.c x w := by
        cases w with
        | gate k =>
          change k < j at hw
          have kn : k ≠ e := fun eq => ne (congrArg Wire.gate eq)
          rw [wv_gate11,wv_gate11,ih k hw (by omega),ite_eq_right kn]
        | _ => rfl
      have jC : j < C.length := by omega
      rw [gv_eval11 wc jC]
      by_cases eq : j = e
      · subst j
        have ec : C[e] = ⟨.xorLike f,B,L⟩ := List.getElem_set_self _
        rw [ite_eq_left rfl,ec,pe.value wf fe,pd.value wf fd]
        have noh (w) (hw : wireRefOk e w) : w ≠ .gate e := by
          intro ew; rw [ew] at hw; exact Nat.lt_irrefl _ hw
        change xor (xor (wv11 C x B) (wv11 C x L)) f = _
        rw [arg B ok (noh _ ok),arg L okL (noh _ okL)]
        exact xorRot _ _ _ _ _ _
      have ec : C[j] = σ.c[j] := List.getElem_set_ne (Ne.symm eq) _
      rw [ite_eq_right eq,ec,gv_eval11 wf jl]
      by_cases jm : j = m
      · subst j
        have dg : wv11 C x (.gate d) = gv11 σ.c d x :=
          (ih d hd dl).trans (ite_eq_right de)
        have eg : wv11 C x (.gate e) = xor (xor (gv11 σ.c e x) (gv11 σ.c d x)) (!p) :=
          (ih e he el).trans (ite_eq_left rfl)
        have law := hp' (gv11 σ.c d x) (gv11 σ.c e x)
        have ne := pm.ne (h.operands hm).2
        rcases pm with ⟨l,r⟩ | ⟨r,l⟩ <;>
          simp only [l,r,ite_true,ite_eq_right (Ne.symm ne),dg,eg] at law ⊢ <;> exact law
      have un : ¬ (σ.c[j].lhs = .gate e ∨ σ.c[j].rhs = .gate e) := by
        intro read
        have pos := one_le_ports145 (mem_removeAt_idx11 σ.c m j jl jm) read
        have count := ports_removeAt_eq145 (.gate e) σ.c m hm
        rcases pm.swap.read with l | r
        · rw [ite_eq_left l] at count; omega
        · rw [ite_eq_left r] at count; omega
      have safe := WFFrom_get 0 σ.c wf j jl
      rw [arg _ (by simpa using safe.1) (fun u => un (.inl u)),
          arg _ (by simpa using safe.2) (fun u => un (.inr u))]
  change circuitOutput C x = _
  rw [circuitOutput_eq_getD_last _ (by intro eq; simp [eq] at len; omega),
    circuitOutput_eq_getD_last _ (by intro eq; simp [eq] at hm) x,len]
  exact (value _ (by omega)).trans (ite_eq_right (by omega))

end Rotate9

/-- Keep d and rotate e from A + L to B + L, with a phase that only
changes it on the blocking half of d. The new use of B forces its old
degree to be one. -/
theorem Min11.rotate9 {σ : State145} (h : Min11 σ) {m d e : Nat} {A B L : Wire}
    (hm : m < σ.c.length)
    (first : ∀ j (hj : j < σ.c.length), j < m → ∃ a, σ.c[j].fn = .xorLike a)
    (hd : d < m) (he : e < m)
    (a b c : Bool) (fn : σ.c[m].fn = .andLike a b c)
    (pm : Pair9 σ.c[m] (.gate d) (.gate e))
    (pd : Pair9 σ.c[d] A B) (pe : Pair9 σ.c[e] A L)
    (hp : ports145 σ.c (.gate e) = 1) (ok : wireRefOk e B) :
    ports145 σ.c B = 1 ∧ ∃ f,
      let C := σ.c.set e ⟨.xorLike f, B, L⟩
      Min11 {σ with c := C} ∧
      (∀ j (hj : j < C.length), j < m → ∃ a, C[j].fn = .xorLike a) ∧
      (∀ w, ports145 C w + (if w = A then 1 else 0) =
        ports145 σ.c w + (if w = B then 1 else 0)) := by
  have dl : d < σ.c.length := by omega
  have el : e < σ.c.length := by omega
  obtain ⟨s,fd⟩ := first d dl hd
  obtain ⟨t,fe⟩ := first e el he
  obtain ⟨f,out⟩ := Rotate9.output h hm hd he a b c s t fn pm pd pe fd fe hp ok
  let C := σ.c.set e ⟨.xorLike f,B,L⟩
  have len : C.length = σ.c.length := List.length_set
  have wf := h.inst.pre.wf
  have wc : WF C := Rotate9.wfSet wf _ _ ok (pe.swap.ok wf)
  have pref : ∀ j (hj : j < C.length), j < m → ∃ a, C[j].fn = .xorLike a := by
    intro j hj lt
    by_cases eq : e = j
    · subst j
      exact ⟨f,by rw [show C[e] = ⟨.xorLike f,B,L⟩ from List.getElem_set_self _]⟩
    · have stay : C[j] = σ.c[j] := List.getElem_set_ne eq _
      rw [stay]
      exact first j _ lt
  have ports (w : Wire) : ports145 C w + (if w = A then 1 else 0) =
      ports145 σ.c w + (if w = B then 1 else 0) := by
    have port := Rotate9.portsSet w ⟨.xorLike f,B,L⟩ σ.c e el
    have old : Rotate9.pins σ.c[e] w = (if w = A then 1 else 0) +
        (if L = w then 1 else 0) := by
      rcases pe with ⟨l,r⟩ | ⟨r,l⟩ <;> simp [Rotate9.pins,l,r,eq_comm,Nat.add_comm]
    have new : Rotate9.pins ⟨.xorLike f,B,L⟩ w = (if w = B then 1 else 0) +
        (if L = w then 1 else 0) := by simp [Rotate9.pins,eq_comm]
    rw [old,new] at port
    unfold C
    omega
  have ab := pd.ne (h.operands dl).2
  have de : d ≠ e := fun eq => pm.ne (h.operands hm).2 (congrArg Wire.gate eq)
  have pa : 1 ≤ ports145 C A := by
    have dC : d < C.length := by omega
    have eq : C[d] = σ.c[d] := List.getElem_set_ne (Ne.symm de) _
    exact one_le_ports145 (List.getElem_mem dC) (by rw [eq]; exact pd.read)
  have pb := one_le_ports145 (List.getElem_mem dl) pd.swap.read
  have refs : referencesInput C = referencesInput σ.c := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [Rotate9.ref_iff,Rotate9.ref_iff]
    have eq := ports (.inp i)
    by_cases wa : Wire.inp i = A
    · rw [wa] at eq ⊢
      rw [ite_eq_left rfl,ite_eq_right ab] at eq
      omega
    by_cases wb : Wire.inp i = B
    · rw [wb] at eq ⊢
      rw [ite_eq_right (Ne.symm ab),ite_eq_left rfl] at eq
      omega
    rw [ite_eq_right wa,ite_eq_right wb] at eq
    omega
  have new : Min11 {σ with c := C} := h.rewire wc (fun x _ => out x)
    (by rw [refs]; exact h.inst.pre.covers) len (by
      change (σ.S.filter (referencesInput C)).length = _
      rw [refs]; rfl)
  refine ⟨?_,f,new,pref,ports⟩
  have eq := ports B
  rw [ite_eq_right (Ne.symm ab),ite_eq_left rfl] at eq
  have cap : ports145 C B ≤ 2 := by
    cases w : B with
    | const u =>
      have bad := (h.operands dl).1 u
      rw [w] at pd
      exact (pd.swap.read.elim bad.1 bad.2).elim
    | inp i => exact new.ports i
    | gate j =>
      have je : j < e := by rw [w] at ok; exact ok
      have lin := linGate_of_prefix11 wc m pref j (by omega) (by omega)
      exact Nat.le_of_not_gt (fun gt => new.case6 hLinear11 lin gt)
  omega

/-- In the pair subcase the common operand and both outer wires are
inputs. The common input has precisely the two comparison readers, and
the two outer ones have no further reader. -/
theorem Min11.overlap9 {σ : State145} (h : Min11 σ) {m d e : Nat} {A B L : Wire}
    (hm : m < σ.c.length)
    (first : ∀ j (hj : j < σ.c.length), j < m → ∃ a, σ.c[j].fn = .xorLike a)
    (hd : d < m) (he : e < m)
    (a b c : Bool) (fn : σ.c[m].fn = .andLike a b c)
    (pm : Pair9 σ.c[m] (.gate d) (.gate e))
    (pd : Pair9 σ.c[d] A B) (pe : Pair9 σ.c[e] A L)
    (hpD : ports145 σ.c (.gate d) = 1) (hpE : ports145 σ.c (.gate e) = 1)
    (bd : ((∃ i, A = .inp i) ∧ (∃ j, B = .inp j)) ∨
      ((∃ k, A = .gate k) ∧ 2 ≤ ports145 σ.c B))
    (be : ((∃ i, A = .inp i) ∧ (∃ j, L = .inp j)) ∨
      ((∃ k, A = .gate k) ∧ 2 ≤ ports145 σ.c L)) :
    ∃ i j k, A = .inp i ∧ B = .inp j ∧ L = .inp k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ports145 σ.c (.inp i) = 2 ∧ ports145 σ.c (.inp j) = 1 ∧ ports145 σ.c (.inp k) = 1 := by
  have dl : d < σ.c.length := by omega
  have el : e < σ.c.length := by omega
  have de : d ≠ e := fun eq => pm.ne (h.operands hm).2 (congrArg Wire.gate eq)
  have wf := h.inst.pre.wf
  have weaken (i j : Nat) (w : Wire) (lt : i < j) (ok : wireRefOk i w) : wireRefOk j w := by
    cases w with
    | gate k => exact Nat.lt_trans ok lt
    | _ => trivial
  have ai : ∃ i, A = .inp i := by
    rcases bd with ⟨ai,_⟩ | ⟨_,manyB⟩
    · exact ai
    rcases be with ⟨ai,_⟩ | ⟨_,manyL⟩
    · exact ai
    by_cases lt : d < e
    · have eq := (h.rotate9 hm first hd he a b c fn pm pd pe hpE
        (weaken d e _ lt (pd.swap.ok wf))).1
      omega
    · have eq := (h.rotate9 hm first he hd a b c fn pm.swap pe pd hpD
        (weaken e d _ (by omega) (pe.swap.ok wf))).1
      omega
  obtain ⟨i,rfl⟩ := ai
  obtain ⟨j,rfl⟩ := (bd.resolve_right (by simp)).2
  obtain ⟨k,rfl⟩ := (be.resolve_right (by simp)).2
  obtain ⟨pj,f,rot,_,_⟩ := h.rotate9 hm first hd he a b c fn pm pd pe hpE trivial
  have pk := (h.rotate9 hm first he hd a b c fn pm.swap pe pd hpD trivial).1
  have ij : i ≠ j := fun eq => pd.ne (h.operands dl).2 (congrArg Wire.inp eq)
  have ik : i ≠ k := fun eq => pe.ne (h.operands el).2 (congrArg Wire.inp eq)
  have jk : j ≠ k := by
    let C := σ.c.set e ⟨.xorLike f,.inp j,.inp k⟩
    have eC : e < C.length := by simpa [C] using el
    have dd : C[e].lhs ≠ C[e].rhs := (rot.operands eC).2
    rw [show C[e] = ⟨.xorLike f,.inp j,.inp k⟩ from List.getElem_set_self _] at dd
    exact fun eq => dd (congrArg Wire.inp eq)
  refine ⟨i,j,k,rfl,rfl,rfl,ij,ik,jk,?_,pj,pk⟩
  have pos := one_le_ports145 (mem_removeAt_idx11 σ.c e d dl de) pd.read
  have count := ports_removeAt_eq145 (.inp i) σ.c e el
  have cap := h.ports i
  rcases pe.read with l | r
  · rw [ite_eq_left l] at count; omega
  · rw [ite_eq_left r] at count; omega

theorem Min11.mixed9 {σ : State145} (h : Min11 σ) {d p i : Nat}
    (hd : d < σ.c.length) (lin : LinGate11 σ.c d)
    (pd : Pair9 σ.c[d] (.gate p) (.inp i)) (hp : 2 ≤ ports145 σ.c (.gate p)) :
    ∃ r, r < d ∧ paths11 σ.c r σ.c.length d = 1 ∧
      ∃ w ∈ preds11 σ.c r, ports145 σ.c w = 1 := by
  have wf := h.inst.pre.wf
  have pl : p < d := pd.ok wf
  have lp : LinGate11 σ.c p := by
    cases lin with
    | mk _ _ _ _ hl hr => exact pd.read.elim (hl p) (hr p)
  apply Classical.byContradiction
  intro no
  apply h.case7 hLinear11 lp hp
  intro r rl one w hw only
  have rd : r < d := by
    apply Nat.lt_of_not_ge
    intro le
    have z : paths11 σ.c r σ.c.length p = 0 :=
      X11.waysZero wf _ (w := .gate p) (show p < r by omega)
    omega
  apply no
  refine ⟨r,rd,?_,w,hw,only⟩
  rw [X11.waysPred wf hd (by omega : d ≠ r)]
  rcases pd with ⟨l,r'⟩ | ⟨r',l⟩ <;> simp [l,r',X11.ways,one]
