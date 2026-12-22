import KnuthConjecture.LowerBound.Chart9
import KnuthConjecture.LowerBound.Rotate9

namespace C9
set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput referencesInput_deleteGate_imp)
variable {σ : State145} {m d e u i j : Nat} {a b c : Bool} {w T : Wire}

theorem Fork.modify (f : Fork σ m d e a b c) (h : Min11 σ)
    (g : GateDef) (gl : wireRefOk e g.lhs) (gr : wireRefOk e g.rhs)
    (eq : ∀ v, σ.Dom v → gv11 σ.c d v ≠ a →
      evalGate g.fn (wv11 σ.c v g.lhs) (wv11 σ.c v g.rhs) = gv11 σ.c e v)
    (v : Nat → Bool) (hv : σ.Dom v) :
    circuitOutput (σ.c.set e g) v = circuitOutput σ.c v := by
  let C := σ.c.set e g
  have len : C.length = σ.c.length := List.length_set
  have wf := h.inst.pre.wf
  have wc : WF C := Rotate9.wfSet wf _ _ gl gr
  have hm := f.hm
  have em := f.em
  have value (j : Nat) (jl : j < σ.c.length) :
      j ≠ e ∨ gv11 σ.c d v ≠ a → gv11 C j v = gv11 σ.c j v := by
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro ok
      have arg (w) (hw : wireRefOk j w) (ne : w ≠ .gate e) :
          wv11 C v w = wv11 σ.c v w := by
        cases w with
        | gate k =>
          change k < j at hw
          exact ih k hw (by omega) (.inl (fun eq => ne (by rw [eq])))
        | _ => rfl
      have jC : j < C.length := by omega
      rw [gv_eval11 wc jC]
      by_cases je : j = e
      · subst j
        have noh (w) (hw : wireRefOk e w) : w ≠ .gate e := by
          intro ew; rw [ew] at hw; exact Nat.lt_irrefl _ hw
        rw [show C[e] = g from List.getElem_set_self _,arg _ gl (noh _ gl),arg _ gr (noh _ gr)]
        exact eq v hv (ok.resolve_left (by simp))
      rw [show C[j] = σ.c[j] from List.getElem_set_ne (Ne.symm je) _]
      by_cases jm : j = m
      · subst j
        have dg : wv11 C v (.gate d) = gv11 σ.c d v := ih d f.dm f.dl (.inl f.ne)
        have law : and (xor (gv11 σ.c d v) a) (xor (gv11 C e v) b) =
            and (xor (gv11 σ.c d v) a) (xor (gv11 σ.c e v) b) := by
          by_cases bl : gv11 σ.c d v = a
          · simp [bl]
          rw [ih e f.em f.swap.dl (.inr bl)]
        rw [f.eval h]
        rcases f.pos with ⟨l,r,fn⟩ | ⟨l,r,fn⟩
        · rw [l,r,fn,evalGate,dg,wv_gate11,law]
        · rw [l,r,fn,evalGate,dg,wv_gate11,Bool.and_comm,law]
      obtain ⟨hl,hr⟩ := wf_operands145 σ.c wf j jl
      rw [gv_eval11 wf jl,arg _ hl (fun u => jm (f.swap.sole jl (.inl u))),
          arg _ hr (fun u => jm (f.swap.sole jl (.inr u)))]
  change circuitOutput C v = _
  rw [circuitOutput_eq_getD_last _ (by intro eq; simp [eq] at len; omega),
    circuitOutput_eq_getD_last _ (by intro eq; simp [eq] at hm) v,len]
  exact value _ (by omega) (.inl (by omega))

theorem Fork.remove (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (priv : ports145 σ.c (.gate u) = 1)
    (g : GateDef) (gl : wireRefOk e g.lhs) (gr : wireRefOk e g.rhs)
    (nl : g.lhs ≠ .gate u) (nr : g.rhs ≠ .gate u)
    (eq : ∀ v, σ.Dom v → gv11 σ.c d v ≠ a →
      evalGate g.fn (wv11 σ.c v g.lhs) (wv11 σ.c v g.rhs) = gv11 σ.c e v)
    (j : Nat) (hj : j ∈ σ.S)
    (add : ∀ k, Reads g (.inp k) → k = j ∨ referencesInput σ.c k = true) : False := by
  let C := σ.c.set e g
  have len : C.length = σ.c.length := List.length_set
  have wf := h.inst.pre.wf
  have wc : WF C := Rotate9.wfSet wf _ _ gl gr
  have el := f.swap.dl
  have ue : u < e := pe.ok wf
  have last : u+1 < C.length := by omega
  have dead : ports145 C (.gate u) = 0 := by
    have bal := Rotate9.portsSet (.gate u) g σ.c e el
    have emp : Rotate9.pins g (.gate u) = 0 := by simp [Rotate9.pins,nl,nr]
    rw [emp,priv] at bal
    unfold Rotate9.pins at bal
    unfold C
    rcases pe.read with l | r
    · rw [ite_eq_left l] at bal; omega
    · rw [ite_eq_left r] at bal; omega
  have no := noRefTo_of_ports145 u C dead
  let D := deleteGate u C
  have dl := deleteGate_length145 u C (by omega)
  have size : D.length + 1 = σ.c.length := by unfold D; omega
  have refs (k) (hk : referencesInput D k = true) : k = j ∨ referencesInput σ.c k = true := by
    have ref := referencesInput_deleteGate_imp u C k hk
    by_cases q : Reads g (.inp k)
    · exact add k q
    right
    rw [Rotate9.ref_iff] at ref ⊢
    have bal := Rotate9.portsSet (.inp k) g σ.c e el
    have emp : Rotate9.pins g (.inp k) = 0 := by
      simp only [Reads,not_or] at q
      simp [Rotate9.pins,q]
    rw [emp] at bal
    unfold C at ref
    omega
  apply h.no_shorter D (WFFrom_deleteGate u C (by omega) wc no)
    (fun v hv => (output_deleteGate145 u C last no v).trans (f.modify h g gl gr eq v hv))
    (fun k hk => (refs k hk).elim (fun e => e.symm ▸ hj) (h.inst.pre.covers k)) (by omega)
  have bound := nodup_length_le145 (σ.S.filter (referencesInput D))
    (j :: σ.S.filter (referencesInput σ.c)) (h.inst.pre.Snodup.filter _) (by
      intro k hk
      obtain ⟨mem,ref⟩ := List.mem_filter.mp hk
      exact List.mem_cons.mpr ((refs k ref).imp_right (fun hr => List.mem_filter.mpr ⟨mem,hr⟩)))
  rw [List.length_cons] at bound
  unfold vWeight37 reads145
  omega

theorem Fork.noColl9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (priv : ports145 σ.c (.gate u) = 1)
    (coll : Coll σ e i j) (used : referencesInput σ.c i = true) : False := by
  obtain ⟨_,hj,_,s,hs⟩ := coll
  refine f.remove h pe priv ⟨.xorLike s,.inp i,.inp j⟩ trivial trivial
    (by simp) (by simp) ?_ j hj ?_
  · intro v hv _
    change xor (xor11 i j v) s = _
    rw [hs v hv,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · intro k hk
    simp only [Reads,Wire.inp.injEq] at hk
    rcases hk with rfl | rfl
    · exact .inr used
    · exact .inl rfl

theorem reusePhase (i j t a p q s : Bool) (on : xor (xor i j) p ≠ a) :
    xor t (xor (xor (!a) p) (xor q s)) = xor (xor (xor (xor i t) q) j) s := by
  have act : (!a) = xor (xor i j) p := by
    generalize xor (xor i j) p = r at *
    cases a <;> cases r <;> simp_all
  rw [act,Bool.xor_assoc (xor i j) p p,Bool.xor_self,Bool.xor_false]
  simp only [Bool.xor_left_comm,Bool.xor_comm]

theorem Fork.noReuse9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j))
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) (.inp j))
    (priv : ports145 σ.c (.gate u) = 1) (ul : u < σ.c.length)
    (pu : Pair9 σ.c[u] (.inp i) T) : False := by
  have wf := h.inst.pre.wf
  have ue : u < e := pe.ok wf
  have ok := pu.swap.ok wf
  have te : wireRefOk e T := by cases T <;> simp [wireRefOk] at * <;> omega
  have ne : T ≠ .gate u := by intro eq; rw [eq] at ok; exact Nat.lt_irrefl _ ok
  have used := referencesInput_of_wire σ.c _ (List.getElem_mem f.dl) j pd.swap.read
  obtain ⟨p,hp⟩ := f.first d f.dl f.dm
  obtain ⟨q,hq⟩ := f.first u ul (Nat.lt_trans ue f.em)
  obtain ⟨s,hs⟩ := f.first e f.swap.dl f.em
  let phase := xor (xor (!a) p) (xor q s)
  refine f.remove h pe priv ⟨.xorLike phase,T,.const false⟩ te trivial ne (by simp)
    ?_ j (h.inst.pre.covers j used) ?_
  · intro v hv on
    rw [pd.value wf hp] at on
    rw [pe.value wf hs,wv_gate11,pu.value wf hq]
    change xor (xor (wv11 σ.c v T) false) phase = _
    rw [Bool.xor_false]
    exact reusePhase _ _ _ a p q s on
  · intro k hk
    simp only [Reads,reduceCtorEq,or_false] at hk
    subst T
    exact .inr (referencesInput_of_wire σ.c _ (List.getElem_mem ul) k pu.swap.read)

end C9
