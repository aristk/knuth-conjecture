import KnuthConjecture.LowerBound.Overlap9
import KnuthConjecture.LowerBound.Rotate9

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open Rotate9 (pins)
variable {σ : State145} {m d e : Nat} {a b c : Bool}

theorem shiftInput9 (j i : Nat) : ∀ C : Circuit,
    ports145 (C.map (shiftGate j)) (.inp i) = ports145 C (.inp i)
  | [] => rfl
  | g :: t => by
    have eq (w : Wire) : shiftDownWire j w = .inp i ↔ w = .inp i := by
      cases w <;> simp [shiftDownWire]
      split <;> simp
    rw [List.map_cons,ports_cons145,ports_cons145,shiftInput9 j i t]
    simp [shiftGate,eq]

theorem drop9 {C : Circuit} (wf : WF C) {j : Nat} (hj : j+1 < C.length) (b : Bool) :
    ∃ G : Circuit, WF G ∧ G.length + 1 = C.length ∧
      (∀ i, ports145 G (.inp i) + pins C[j] (.inp i) = ports145 C (.inp i)) ∧
      (∀ r (hr : r < G.length), ∀ _ : r < j, G[r] = C[r]) ∧
      ∀ v, gv11 C j v = b → circuitOutput G v = circuitOutput C v ∧
        ∀ r, r < j → gv11 G r v = gv11 C r v := by
  have jl : j < C.length := by omega
  have hz : ∀ k, Wire.const b = .gate k → k ≤ j := by simp
  have ne : Wire.const b ≠ .gate j := by simp
  have hl : j < (rewireCircuit j (.const b) false C).length := by simpa using jl
  refine ⟨_,WFFrom_rewireAndDeleteGate j (.const b) false C jl wf hz ne,?_,?_,?_,?_⟩
  · unfold rewireAndDeleteGate deleteGate
    rw [List.length_map,removeAt_length _ _ hl,rewireCircuit_length]; omega
  · intro i
    obtain ⟨l,r⟩ := wf_operands145 C wf j jl
    have same : (rewireCircuit j (.const b) false C)[j] = C[j] := by
      simp only [rewireCircuit,List.getElem_map]
      exact rewireGate_eq_self_of_le j j (.const b) false C[j] (Nat.le_refl j) l r
    have eq := ports_removeAt_eq145 (.inp i) _ j hl
    rw [same,ports_rewire_ne145 j _ false _ (by simp) (by simp)] at eq
    unfold rewireAndDeleteGate deleteGate
    rw [shiftInput9]
    unfold pins
    omega
  · intro r hr lt
    exact get_lt_rewireAndDeleteGate j r _ _ C wf hz lt (by omega) hr
  · intro v ev
    have eq := rewireAndDeleteGate_correct j _ false v C wf jl hz ne
      (by rw [Bool.xor_false]; exact ev)
    constructor
    · unfold circuitOutput
      rw [eq,getLastD_removeAt145 _ _ _ (by rw [runCircuitAux_length]; omega)]
    · intro r lt
      unfold gv11
      rw [eq,removeAt_getD_lt _ _ _ _ lt]

theorem dropOrdered9 {C : Circuit} (wf : WF C) (last : m+1 < C.length)
    (dm : d < m) (em : e < m) (lt : d < e) (a b c : Bool) :
    ∃ G : Circuit, WF G ∧ G.length + 3 = C.length ∧
      (∀ i, ports145 G (.inp i) + pins C[d] (.inp i) + pins C[e] (.inp i) + pins C[m] (.inp i) =
        ports145 C (.inp i)) ∧
      ∀ v, gv11 C d v = a → gv11 C e v = b → gv11 C m v = c →
        circuitOutput G v = circuitOutput C v := by
  obtain ⟨F,wfF,lF,nF,sF,uF⟩ := drop9 wf last c
  obtain ⟨B,wfB,lB,nB,sB,uB⟩ := drop9 (j := e) wfF (by omega) b
  obtain ⟨G,wfG,lG,nG,_,uG⟩ := drop9 (j := d) wfB (by omega) a
  refine ⟨G,wfG,by omega,?_,?_⟩
  · intro i
    have nf := nF i
    have nb := nB i
    have ng := nG i
    rw [sF _ _ em] at nb
    rw [sB _ _ lt,sF _ _ dm] at ng
    omega
  · intro v hd he hm
    obtain ⟨of',eqF⟩ := uF v hm
    obtain ⟨ob,eqB⟩ := uB v ((eqF e em).trans he)
    exact (uG v ((eqB d lt).trans ((eqF d dm).trans hd))).1.trans (ob.trans of')

theorem dropThree9 {C : Circuit} (wf : WF C) (last : m+1 < C.length)
    (dm : d < m) (em : e < m) (ne : d ≠ e) (a b c : Bool) :
    ∃ G : Circuit, WF G ∧ G.length + 3 = C.length ∧
      (∀ i, ports145 G (.inp i) + pins C[d] (.inp i) + pins C[e] (.inp i) + pins C[m] (.inp i) =
        ports145 C (.inp i)) ∧
      ∀ v, gv11 C d v = a → gv11 C e v = b → gv11 C m v = c →
        circuitOutput G v = circuitOutput C v := by
  by_cases lt : d < e
  · exact dropOrdered9 wf last dm em lt a b c
  obtain ⟨G,hg,len,cnt,out⟩ := dropOrdered9 wf last em dm (by omega) b a c
  exact ⟨G,hg,len,fun i => by have := cnt i; omega,fun v hd he => out v he hd⟩

def Iso9 := ∀ {σ : State145} {m d e : Nat} {a b c : Bool}, Min11 σ →
  ∀ f : Fork σ m d e a b c, ∀ i j, Pair9 (σ.c[d]'(f.dl)) (.inp i) (.inp j) →
    Isolated11 σ i j ∧ ∀ v, σ.Dom v → (gv11 σ.c d v = a ↔ xor (v i) (σ.sign i) ≠ xor (v j) (σ.sign j))

theorem Fork.and9 (f : Fork σ m d e a b c) :
    ∃ x y, (σ.c[m]'(f.hm)).fn = .andLike x y c := by
  rcases f.pos with ⟨_,_,fn⟩ | ⟨_,_,fn⟩ <;> exact ⟨_,_,fn⟩

theorem Fork.third9 (f : Fork σ m d e a b c) (h : Min11 σ) (iso : Iso9)
    {i j k : Nat} (pd : Pair9 (σ.c[d]'(f.dl)) (.inp i) (.inp j))
    (pe : Pair9 (σ.c[e]'(f.swap.dl)) (.inp i) (.inp k)) : Isolated11 σ j k := by
  obtain ⟨x,y,fn⟩ := f.and9
  obtain ⟨_,z,rot,first,ports⟩ := h.rotate9 f.hm f.first f.dm f.em x y c fn f.pair pd pe f.pe trivial
  let C := σ.c.set e ⟨.xorLike z,.inp j,.inp k⟩
  let τ := {σ with c := C}
  have ml : m < τ.c.length := by simpa [τ,C] using f.hm
  have pd' : ports145 τ.c (.gate d) = 1 := by simpa [τ,C,f.pd] using ports (.gate d)
  have pe' : ports145 τ.c (.gate e) = 1 := by simpa [τ,C,f.pe] using ports (.gate e)
  have stay : τ.c[m] = σ.c[m]'(f.hm) := List.getElem_set_ne (Nat.ne_of_lt f.em) _
  have g : Fork τ m d e a b c := ⟨ml,first,f.dm,f.em,f.ne,pd',pe',by rw [stay]; exact f.pos⟩
  have pk : Pair9 (τ.c[e]'(g.swap.dl)) (.inp j) (.inp k) := by
    rw [show (τ.c[e]'(g.swap.dl)) = ⟨.xorLike z,.inp j,.inp k⟩ from List.getElem_set_self _]
    exact .inl ⟨rfl,rfl⟩
  exact (iso rot g.swap j k pk).1

theorem pinsPair9 {g : GateDef} {x y : Wire} (p : Pair9 g x y) (w : Wire) :
    pins g w = (if x = w then 1 else 0) + (if y = w then 1 else 0) := by
  rcases p with ⟨l,r⟩ | ⟨r,l⟩ <;> simp [pins,l,r,Nat.add_comm]

theorem phase9 {w a x y t : Bool} (eq : w = a ↔ x ≠ y) (hy : xor x t = y) :
    w = xor (!t) a := by
  subst y
  cases t <;> simp at eq ⊢
  · cases w <;> cases a <;> simp_all
  · exact eq

theorem Fork.meet9 (f : Fork σ m d e a b c) (h : Min11 σ) (iso : Iso9)
    {A B L : Wire} (pd : Pair9 (σ.c[d]'(f.dl)) A B) (pe : Pair9 (σ.c[e]'(f.swap.dl)) A L)
    (bd : ((∃ i, A = .inp i) ∧ (∃ j, B = .inp j)) ∨
      ((∃ k, A = .gate k) ∧ 2 ≤ ports145 σ.c B))
    (be : ((∃ i, A = .inp i) ∧ (∃ j, L = .inp j)) ∨
      ((∃ k, A = .gate k) ∧ 2 ≤ ports145 σ.c L)) : False := by
  obtain ⟨x,y,fn⟩ := f.and9
  obtain ⟨i,j,k,rfl,rfl,rfl,ij,ik,jk,pi,pj,pk⟩ :=
    h.overlap9 f.hm f.first f.dm f.em x y c fn f.pair pd pe f.pd f.pe bd be
  obtain ⟨aij,valD⟩ := iso h f i j pd
  obtain ⟨aik,valE⟩ := iso h f.swap i k pe
  have cut (t : Bool) := dropThree9 h.inst.pre.wf (f.next h) f.dm f.em f.ne
    (xor (!t) a) (xor (!t) b) (xor (!t) c)
  let G := fun t => Classical.choose (cut t)
  have spec (t : Bool) := Classical.choose_spec (cut t)
  refine h.overlap11 (f.high h) ij ik jk
    ((Rotate9.ref_iff _ _).mpr (by omega)) ((Rotate9.ref_iff _ _).mpr (by omega))
    ((Rotate9.ref_iff _ _).mpr (by omega)) aij aik (f.third9 h iso pd pe) G
    (fun t => (spec t).1) ?_ (Nat.le_of_eq (spec false).2.1) ?_
  · intro t u ref
    have pos := (Rotate9.ref_iff _ _).mp ref
    have cnt := (spec t).2.2.1 u
    rw [pinsPair9 pd,pinsPair9 pe,pinsPair9 f.pair] at cnt
    simp only [Wire.inp.injEq,reduceCtorEq,ite_false] at cnt
    refine ⟨(Rotate9.ref_iff _ _).mpr (by unfold G at pos; omega),?_,?_,?_⟩
    all_goals
      intro eq
      subst u
      unfold G at pos
      simp only [ite_true] at cnt
      omega
  · intro t v hv hj hk
    have ed := phase9 (valD v hv) hj
    have ee := phase9 (valE v hv) hk
    apply (spec t).2.2.2 v ed ee
    rw [f.eval h,ed,ee]
    simp

end C9
