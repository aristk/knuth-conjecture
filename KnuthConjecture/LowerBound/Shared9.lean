import KnuthConjecture.LowerBound.Class9
import KnuthConjecture.LowerBound.Price9
import KnuthConjecture.LowerBound.Replace9

set_option autoImplicit false
namespace C9
open X11
variable {σ : State145} {m d e u : Nat} {a b c : Bool} {w : Wire}

theorem Fork.six9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1) :
    ∃ τ, Slice σ τ ∧ Atoms σ τ ∧ (∀ v, τ.Dom v → gv11 σ.c e v = b) ∧
      phi11 σ - phi11 τ = 6 := by
  have hd := f.swap.lin h
  obtain ⟨p,hp,ho⟩ := h.lin_pivot11 f.swap.dl hd
  let z := xor b (gv11 σ.c e (fun _ => false))
  let l := lsig11 σ.c e
  have high := f.high h
  rcases f.swap.prices9 h (f.swap.base9 h) hp ho with ⟨six,_,_⟩ | ⟨eight,four,k,_,hk,_⟩
  · have lin := linGate_boolLinear11 h.inst.pre.wf hd
    let τ := cut11 σ l p z
    have sub : Sub σ τ := netCutSub h.inst lin hp ho z
    have dim : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 l hp z)
    change phi11 σ - phi11 τ = 6 at six
    refine ⟨τ,⟨sub.inst,dim,sub.target,by omega⟩,subAtoms h sub,fun v hv => ?_,six⟩
    rw [gv_cut11 _ _ ((cut_dom11 h.inst lin hp ho z v).mp hv).2]
    simp [z]
  · rcases tight h high hd hp ho z hk (Int.le_of_eq eight) (by rw [four]; decide) with
      ⟨_,_,_,_,_,_,_,coll,used,_⟩ | ⟨τ,inst,dim,dom,atoms,cost⟩
    · exact (f.noColl9 h pe pu coll used).elim
    exact (f.swap.base9 h ⟨inst,dim,fun v hv => (dom v hv).2.2,by omega⟩ atoms
      (fun v hv => gv_cut11 _ _ (dom v hv).2.1) (.inl (by split <;> omega))).elim

theorem Fork.shared9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    {x : Wire} (rx : Reads (σ.c[d]'f.dl) x) : 2 ≤ ports145 σ.c x := by
  apply Nat.le_of_not_gt
  intro small
  have px : ports145 σ.c x = 1 := by
    have := one_le_ports145 (List.getElem_mem f.dl) rx
    omega
  obtain ⟨τ,s,atoms,fix,cost⟩ := f.six9 h pe pu
  have ue : u < e := pe.ok h.inst.pre.wf
  have ud : u ≠ d := fun eq => f.swap.noE pe.read (congrArg Wire.gate eq)
  have dm := f.dm
  have em := f.em
  let H (z : Wire) := z = .gate d ∨ z = .gate u ∨ z = x
  have hide (n : Nat) (hn : H (.gate n)) : n < m := by
    rcases hn with eq|eq|eq
    · exact (Wire.gate.inj eq).symm ▸ dm
    · have := Wire.gate.inj eq
      omega
    · have lt : n < d := (before h f.dl (eq.symm ▸ rx : Reads (σ.c[d]'f.dl) (.gate n))).1
      omega
  have safe (r) (hr : r < σ.c.length) y (ry : Reads σ.c[r] y) (hy : H y) :
      r = e ∨ r = m ∨ r = d := by
    rcases hy with rfl | rfl | rfl
    · exact .inr (.inl (f.sole hr ry))
    · exact .inl (only f.swap.dl hr pe.read pu ry)
    · exact .inr (.inr (only f.dl hr rx px ry))
  obtain ⟨G,L,ng,bg,hidden,inputs,len⟩ : ∃ G L : List Nat, G.Nodup ∧
      (∀ r ∈ G, r ≠ e ∧ r ≠ d ∧ r ≠ m ∧ r < m) ∧
      (∀ r ∈ G, H (.gate r)) ∧ Inputs σ τ H L.length ∧ G.length + L.length = 2 := by
    cases x with
    | const t =>
      obtain ⟨nl,nr⟩ := (h.operands f.dl).1 t
      exact (rx.elim nl nr).elim
    | inp i =>
      refine ⟨[u],[i],by simp,by simp; omega,by simp [H],?_,rfl⟩
      exact omitInputs h _ (by simp) (by simpa using f.ref rx) (fun n rn _ => atoms n rn)
        (by simp [H])
    | gate t =>
      have td : t < d := (before h f.dl rx).1
      have te : t ≠ e := fun eq => f.noE rx (congrArg Wire.gate eq)
      have tu : t ≠ u := by
        intro eq
        subst t
        exact f.ne (only f.swap.dl f.dl pe.read pu rx)
      refine ⟨[u,t],[],by simp [Ne.symm tu],?_,by simp [H],?_,rfl⟩
      · intro r hr
        simp at hr
        omega
      exact omitInputs h _ (by simp) (by simp) (fun n rn _ => atoms n rn) (by simp)
  refine f.swap.spend h s fix G H inputs ng (fun r hr =>
    let bd := bg r hr
    ⟨bd.1,bd.2.1,bd.2.2.1,.inl bd.2.2.2⟩) hide (by simp [H]) ?_
    (fun r hr nh => (nh (hidden r hr)).elim) ?_
  · intro r hr y ry hy
    rcases safe r hr y ry hy with eq|eq|eq
    · exact .inl eq
    · exact .inr (.inl eq)
    · exact .inr (.inr (.inr ⟨eq,rfl⟩))
  · simp
    omega

end C9
