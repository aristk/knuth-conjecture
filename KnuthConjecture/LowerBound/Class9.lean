import KnuthConjecture.LowerBound.Chart9
import KnuthConjecture.LowerBound.Overlap9
import KnuthConjecture.LowerBound.Save9

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ τ : State145} {m d e p : Nat} {a b c : Bool}

abbrev Base9 (σ : State145) (d : Nat) (a : Bool) : Prop :=
  ∀ {τ : State145} {bit : Bool}, Slice σ τ →
    (∀ i, referencesInput σ.c i = true → Atom τ (input11 i)) →
    (∀ v, τ.Dom v → gv11 σ.c d v = bit) →
    (phi11 σ - phi11 τ ≤ (if bit = a then 5 else 3) ∨
      (phi11 σ - phi11 τ ≤ (if bit = a then 6 else 4) ∧
        ∃ i, referencesInput σ.c i = true ∧ Fixed τ (input11 i))) → False

private theorem usedAtoms (h : Min11 σ) (sub : Sub σ τ) :
    ∀ i, referencesInput σ.c i = true → Atom τ (input11 i) :=
  fun i hi => sub.atoms _ (.inr ⟨i,h.inst.pre.covers i hi,false,by simp⟩)

private theorem Fork.tight9 (f : Fork σ m d e a b c) (h : Min11 σ) (base : Base9 σ d a)
    (hp : p ∈ σ.Fp) (ho : lsig11 σ.c d (σ.dir p) = true) (u : Bool) {k : Nat}
    (hk : k ∈ pairZ145 (sect145 σ (lsig11 σ.c d) p u))
    (cu : cost11 σ (lsig11 σ.c d) p u ≤ 8) (cv : cost11 σ (lsig11 σ.c d) p (!u) ≤ 8) :
    ∃ τ, Sub σ τ ∧ τ.Fp.length < σ.Fp.length ∧
      (∀ v, τ.Dom v → gv11 σ.c d v = xor u (gv11 σ.c d (fun _ => false))) ∧
      phi11 σ - phi11 τ ≤ cost11 σ (lsig11 σ.c d) p u ∧
      ∃ i j, Coll σ d i j ∧ referencesInput σ.c i = true ∧
        Fixed τ (input11 i) ∧ Fixed τ (input11 j) := by
  rcases tight h (f.high h) (f.lin h) hp ho u hk cu cv with
    ⟨τ,sub,dim,ph,rest⟩ | ⟨τ,inst,dim,dom,atoms,cost⟩
  · exact ⟨τ,sub,dim,fun v hv => gv_cut11 _ _ (ph v hv),rest⟩
  have := f.high h
  exact (base ⟨inst,dim,fun v hv => (dom v hv).2.2,by omega⟩ atoms
    (fun v hv => gv_cut11 _ _ (dom v hv).2.1) (.inl (by split <;> omega))).elim

theorem Fork.prices9 (f : Fork σ m d e a b c) (h : Min11 σ) (base : Base9 σ d a)
    (hp : p ∈ σ.Fp) (ho : lsig11 σ.c d (σ.dir p) = true) :
    let z := xor a (gv11 σ.c d (fun _ => false))
    (cost11 σ (lsig11 σ.c d) p z = 6 ∧ cost11 σ (lsig11 σ.c d) p (!z) = 6 ∧
      ∀ i j, ¬ Coll σ d i j) ∨
    (cost11 σ (lsig11 σ.c d) p z = 8 ∧ cost11 σ (lsig11 σ.c d) p (!z) = 4 ∧
      ∃ k j, k ∈ pairZ145 (sect145 σ (lsig11 σ.c d) p z) ∧ Coll σ d k j ∧
        (∀ i l, Coll σ d i l → (i=k ∧ l=j) ∨ (i=j ∧ l=k)) ∧
        ∀ v, (cut11 σ (lsig11 σ.c d) p z).Dom v → xor (v k) (σ.sign k) ≠ xor (v j) (σ.sign j)) := by
  let z := xor a (gv11 σ.c d (fun _ => false))
  let l := lsig11 σ.c d
  have lin := linGate_boolLinear11 h.inst.pre.wf (f.lin h)
  have high := f.high h
  have trans (u : Bool) : xor u (gv11 σ.c d (fun _ => false)) = a ↔ u = z := by
    unfold z
    cases gv11 σ.c d (fun _ => false) <;> simp
  have pos (u : Bool) : (if u = z then 5 else 3) < cost11 σ l p u := by
    apply Int.lt_of_not_ge
    intro low
    let τ := cut11 σ l p u
    have sub : Sub σ τ := netCutSub h.inst lin hp ho u
    change phi11 σ - phi11 τ ≤ _ at low
    have dim : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 l hp u)
    have big : 10 < phi11 τ := by split at low <;> omega
    exact base ⟨sub.inst,dim,sub.target,big⟩ (usedAtoms h sub)
      (fun v hv => gv_cut11 _ _ ((cut_dom11 h.inst lin hp ho u v).mp hv).2)
      (.inl (by simp only [trans u]; exact low))
  apply classify h (f.lin h) hp ho z (by simpa using pos z) (by simpa using pos (!z))
  intro u eq
  have avg := cost_avg11 h.inst l hp u
  change cost11 σ l p u = (if u = z then 6 else 4) at eq
  have su : cost11 σ l p u ≤ 8 := by split at eq <;> omega
  have sv : cost11 σ l p (!u) ≤ 8 := by split at eq <;> omega
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  obtain ⟨τ,sub,dim,ph,cost,i,j,_,ri,fi,_⟩ := f.tight9 h base hp ho u hk su sv
  change phi11 σ - phi11 τ ≤ cost11 σ l p u at cost
  exact base ⟨sub.inst,dim,sub.target,by omega⟩ (usedAtoms h sub) ph
    (.inr ⟨by simp only [trans u]; omega,i,ri,fi⟩)

private theorem signTransfer : ∀ x y s t u v : Bool,
    xor x s ≠ xor y t → (xor u v = xor x y ↔ xor u s ≠ xor v t) := by decide

private theorem Fork.pairData9 (f : Fork σ m d e a b c) (h : Min11 σ) (base : Base9 σ d a)
    (i j : Nat) (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j)) :
    (Isolated11 σ i j ∧ ∀ v, σ.Dom v →
      (gv11 σ.c d v = a ↔ xor (v i) (σ.sign i) ≠ xor (v j) (σ.sign j))) ∧
    ∃ τ, Sub σ τ ∧ τ.Fp.length < σ.Fp.length ∧ (∀ v, τ.Dom v → gv11 σ.c d v = a) ∧
      phi11 σ - phi11 τ ≤ 8 ∧ Fixed τ (input11 i) ∧ Fixed τ (input11 j) := by
  obtain ⟨p,hp,ho⟩ := h.lin_pivot11 f.dl (f.lin h)
  obtain ⟨s,hs⟩ := f.first d f.dl f.dm
  have sm (n : Nat) (read : Reads (σ.c[d]'f.dl) (.inp n)) : n ∈ σ.S :=
    h.inst.pre.covers n ((referencesInput_iff145 _ _).mpr ⟨_,List.getElem_mem f.dl,read⟩)
  have hc : Coll σ d i j := by
    refine ⟨sm i pd.read,sm j pd.swap.read,fun eq =>
      pd.ne (h.operands f.dl).2 (congrArg Wire.inp eq),s,fun v _ => ?_⟩
    rw [pd.value h.inst.pre.wf hs,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    rfl
  let z := xor a (gv11 σ.c d (fun _ => false))
  rcases f.prices9 h base hp ho with ⟨_,_,none⟩ | ⟨eight,four,k,r,hk,_,un,sign⟩
  · exact (none i j hc).elim
  have ij := un i j hc
  have unique (n l) (cl : Coll σ d n l) : (n=i ∧ l=j) ∨ (n=j ∧ l=i) := by
    have := un n l cl
    grind
  have block : xor z (gv11 σ.c d (fun _ => false)) = a := by
    simp [z]
  constructor
  · refine ⟨isolated h (f.lin h) hc unique,fun v _ => ?_⟩
    let τ := cut11 σ (lsig11 σ.c d) p z
    have hx : τ.Dom τ.x0 :=
      ⟨[], by funext u; rw [spanShift_eq_dotB, dotB_nil_right, Bool.xor_false]⟩
    have ph := ((cut_dom11 h.inst (linGate_boolLinear11 h.inst.pre.wf (f.lin h))
      hp ho z τ.x0).mp hx).2
    have diff : xor (τ.x0 i) (σ.sign i) ≠ xor (τ.x0 j) (σ.sign j) := by
      rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact sign _ hx
      · exact (sign _ hx).symm
    have eq := (gv_cut11 _ _ ph).trans block
    rw [← eq,pd.value h.inst.pre.wf hs,pd.value h.inst.pre.wf hs,Bool.xor_left_inj]
    exact signTransfer _ _ _ _ _ _ diff
  obtain ⟨τ,sub,dim,ph,cost,n,l,cl,_,fn,fl⟩ :=
    f.tight9 h base hp ho z hk (Int.le_of_eq eight) (by rw [four]; decide)
  refine ⟨τ,sub,dim,fun v hv => (ph v hv).trans block,Int.le_trans cost (Int.le_of_eq eight),?_⟩
  rcases unique n l cl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨fn,fl⟩
  · exact ⟨fl,fn⟩

theorem Fork.iso9 (f : Fork σ m d e a b c) (h : Min11 σ) (base : Base9 σ d a)
    (i j : Nat) (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j)) :
    Isolated11 σ i j ∧ ∀ v, σ.Dom v →
      (gv11 σ.c d v = a ↔ xor (v i) (σ.sign i) ≠ xor (v j) (σ.sign j)) :=
  (f.pairData9 h base i j pd).1

theorem Fork.fixed9 (f : Fork σ m d e a b c) (h : Min11 σ) (base : Base9 σ d a)
    (i j : Nat) (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j)) :
    ∃ τ, Sub σ τ ∧ τ.Fp.length < σ.Fp.length ∧ (∀ v, τ.Dom v → gv11 σ.c d v = a) ∧
      phi11 σ - phi11 τ ≤ 8 ∧ Fixed τ (input11 i) ∧ Fixed τ (input11 j) :=
  (f.pairData9 h base i j pd).2

end C9
