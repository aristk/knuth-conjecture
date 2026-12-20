import KnuthConjecture.LowerBound.Close9
import KnuthConjecture.LowerBound.Drop9
import KnuthConjecture.LowerBound.Leaf9
import KnuthConjecture.LowerBound.Shared9
import KnuthConjecture.LowerBound.Tri9
import KnuthConjecture.LowerBound.Vars9

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ τ : State145} {m d e u q t i j : Nat} {a b c : Bool} {w : Wire}

theorem Fork.inputTri (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j))
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1) : False := by
  obtain ⟨τ,sub,dim,fix,cost,fi,fj⟩ := f.fixed9 h (f.base9 h) i j pd
  have high := f.high h
  have s : Slice σ τ := ⟨sub.inst,dim,sub.target,by omega⟩
  have ij : i ≠ j := fun eq => pd.ne (h.operands f.dl).2 (by rw [eq])
  have go (k) (fk : Fixed τ (input11 k)) (out : OutsideReader9 σ k [d,e,u]) : False := by
    obtain ⟨r,hr,nr,rr⟩ := out
    simp at nr
    apply f.tri h pe pu s fix [r] (by simp) _ [i,j] (by simp [ij]) _ (subAtoms h sub) (by simpa)
    · intro l hl
      rw [List.mem_singleton.mp hl]
      exact ⟨nr.1,nr.2.1,f.outsideM r hr rr,nr.2.2,.inr ⟨hr,k,fk,rr⟩⟩
    · simp [fi,fj,f.ref pd.read,f.ref pd.swap.read]
  exact (f.pairLeaf9 h pe pu pd (f.shared9 h pe pu pd.read)
    (f.shared9 h pe pu pd.swap.read)).elim (go i fi) (go j fj)

theorem Fork.gateSix (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.gate q) (.gate t)) (lt : t < q)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (s : Slice σ τ) (fix : ∀ v, τ.Dom v → gv11 σ.c d v = a)
    (atoms : Atoms σ τ) (cost : phi11 σ - phi11 τ ≤ 6) : False := by
  obtain ⟨qd,qe,qm,qu,z⟩ := f.predTri h pd lt pe pu fix
  apply f.tri h pe pu s fix [q] (by simp) _ [] (by simp) (by simp) atoms (by simpa)
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact ⟨qd,qe,qm,qu,.inl z⟩

theorem Fork.triple9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1) : False := by
  rcases f.shape9 h with ⟨i,j,pd,_⟩|⟨q,t,pd,lt,_⟩|⟨r,z,pr,one⟩
  · exact f.inputTri h pd pe pu
  case inr.inr =>
    have := f.shared9 h pe pu pr.read
    omega
  have hd := f.lin h
  have high := f.high h
  obtain ⟨p,hp,ho⟩ := h.lin_pivot11 f.dl hd
  let z := xor a (gv11 σ.c d (fun _ => false))
  let l := lsig11 σ.c d
  have phase (v : Point) (hv : l v = z) : gv11 σ.c d v = a := by
    rw [gv_cut11 _ _ hv]
    simp [z]
  rcases f.prices9 h (f.base9 h) hp ho with ⟨six,_,_⟩|⟨eight,four,k,y,hk,_,uniq,_⟩
  · have lin := linGate_boolLinear11 h.inst.pre.wf hd
    let τ := cut11 σ l p z
    have sub : Sub σ τ := netCutSub h.inst lin hp ho z
    have dim : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 l hp z)
    change phi11 σ - phi11 τ = 6 at six
    exact f.gateSix h pd lt pe pu ⟨sub.inst,dim,sub.target,by omega⟩
      (fun v hv => phase v ((cut_dom11 h.inst lin hp ho z v).mp hv).2) (subAtoms h sub) (Int.le_of_eq six)
  have cheap := Int.le_of_eq eight
  rcases tight h high hd hp ho z hk cheap (by rw [four]; decide) with
    ⟨τ,sub,dim,val,cost,i,j,coll,ri,fi,fj⟩|⟨τ,inst,dim,dom,atoms,cost⟩
  · have loss := Int.le_trans cost cheap
    have s : Slice σ τ := ⟨sub.inst,dim,sub.target,by omega⟩
    obtain ⟨hj,reads⟩ := f.gateTri h pd lt pe pu s (fun v hv => phase v (val v hv))
      (subAtoms h sub) loss ri fi coll.2.2.1 fj
    obtain ⟨g,hg,ng,rg⟩ := f.leaf9 h pe pu ri
    have gq : g = q := by
      simp at ng
      rcases reads _ hg rg with eq|eq|eq <;> omega
    subst g
    have mem : k = i ∨ k = j := (uniq i j coll).elim
      (fun z => .inl z.1.symm) (fun z => .inr z.2.symm)
    obtain ⟨ρ,inst,smaller,dom,atoms,low⟩ := recover h f pd lt pe pu hg rg hj
      (fun r hr rq rr => by rcases reads r hr rr with eq|eq|eq <;> omega)
      coll hp ho z hk mem cheap
    exact f.drop9 h pd lt pe pu hj reads ⟨inst,smaller,fun v hv => (dom v hv).2.2,by omega⟩
      (fun v hv => phase v (dom v hv).2.1) atoms low
  · exact f.gateSix h pd lt pe pu ⟨inst,dim,fun v hv => (dom v hv).2.2,by omega⟩
      (fun v hv => phase v (dom v hv).2.1) atoms (by omega)

end C9
