import KnuthConjecture.Network.BlockedExit

set_option autoImplicit false

/-! # The free sign remains sensitive for every comparison of two other inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem _root_.KnuthChart.Comparison.pair_sensitive (h : KnuthChart.Comparison σ τ i j p b)
    (hk : σ.Re.length + 5 ≤ 2 * σ.Fp.length) (hf : FlipPair σ i j)
    (hx : x ∈ σ.Re) (hy : y ∈ σ.Re) (xi : x ≠ i) (xj : x ≠ j) (yi : y ≠ i) (yj : y ≠ j)
    (ne : x ≠ y) (d : Bool) :
    ∃ v v', σ.Dom v ∧ σ.Dom v' ∧ xor11 i j v = xor11 i j v' ∧ xor11 x y v = d ∧
      (∀ l ∈ σ.Re, l ≠ i → l ≠ j → v l = v' l) ∧ target σ v ≠ target σ v' := by
  obtain ⟨z,hz⟩ := h.solo hf
  have ht := inst11_of_inst37 h.clean
  have tx := (h.real _).mpr ⟨hx,xj⟩
  have ty := (h.real _).mpr ⟨hy,yj⟩
  obtain ⟨s,hs,odd⟩ := ht.distinct _ (h.clean.normal.realSub _ tx) _ (h.clean.normal.realSub _ ty) ne
  have idx : τ.Re.length + 4 ≤ 2 * τ.Fp.length := by have := h.length; have := h.rank;omega
  obtain ⟨v,hv,he,nt⟩ := hz.sensitive h.clean idx (boolLinear_pair114 x y) hs
    (bne_iff_ne.mpr odd) (by simp [hz.rest _ tx xi,hz.rest _ ty yi]) d
  have hv' := dom_translate hv hz.shift
  obtain ⟨h₁,e₁⟩ := (h.dom _).mp hv
  obtain ⟨h₂,e₂⟩ := (h.dom _).mp hv'
  refine ⟨_,_,h₁,h₂,e₁.trans e₂.symm,he,fun l hl ni nj => ?_,?_⟩
  · simp [xorDir,hz.rest _ ((h.real _).mpr ⟨hl,nj⟩) ni]
  exact fun eq => nt ((restriction_of_sub (inst11_of_inst37 h.inst) h.sub _ hv).2.trans
    (eq.trans (restriction_of_sub (inst11_of_inst37 h.inst) h.sub _ hv').2.symm))

theorem OpenSum.control_sensitive (h : OpenSum σ n a q i j r p b)
    (hx : x ∈ n.X) (hy : y ∈ n.X) (xi : x ≠ i) (xj : x ≠ j) (yi : y ≠ i) (yj : y ≠ j)
    (ne : x ≠ y) (hc : Same σ.Dom (n.port c) (fun v => xor (n.v v x) (n.v v y))) (d : Bool) :
    ∃ v v', σ.Dom v ∧ σ.Dom v' ∧ n.v v q = n.v v' q ∧
      (∀ l ∈ n.X, l ≠ i → l ≠ j → n.v v l = n.v v' l) ∧
      n.v v c = d ∧ n.v v' c = d ∧ target σ v ≠ target σ v' := by
  obtain ⟨e,he⟩ := (hc.trans ((h.reads _ hx).2.xor (h.reads _ hy).2)).phase
  have rx := h.read_real (List.mem_map_of_mem hx)
  have ry := h.read_real (List.mem_map_of_mem hy)
  have neq {x y} (hx : x ∈ n.X) (hy : y ∈ n.X) (ne : x ≠ y) : a x ≠ a y :=
    fun e => ne (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hx hy e)
  have test : ∃ v v', σ.Dom v ∧ σ.Dom v' ∧ xor11 (a i) (a j) v = xor11 (a i) (a j) v' ∧
      xor11 (a x) (a y) v = xor e d ∧
      (∀ l ∈ σ.Re, l ≠ a i → l ≠ a j → v l = v' l) ∧ target σ v ≠ target σ v' := by
    obtain ⟨_,b,cmp | cmp⟩ := h.exact
    · exact cmp.pair_sensitive h.index h.flip rx ry (neq hx h.left xi) (neq hx h.right xj)
        (neq hy h.left yi) (neq hy h.right yj) (neq hx hy ne) _
    obtain ⟨v,v',hv,hv',eq,ed,rest,n⟩ := cmp.pair_sensitive h.index h.flip.symm rx ry
      (neq hx h.right xj) (neq hx h.left xi) (neq hy h.right yj) (neq hy h.left yi) (neq hx hy ne) (xor e d)
    exact ⟨_,_,hv,hv',by simpa only [xor11,Bool.xor_comm] using eq,ed,fun _ hl li lj => rest _ hl lj li,n⟩
  obtain ⟨v,v',hv,hv',eq,ed,rest,nt⟩ := test
  have old (l) (hl : l ∈ n.X) (li : l ≠ i) (lj : l ≠ j) : n.v v l = n.v v' l :=
    (h.reads l hl).2.agree hv hv' (rest _ (h.read_real (List.mem_map_of_mem hl))
      (neq hl h.left li) (neq hl h.right lj))
  have cv : n.port c v = d := by
    rw [he _ hv]
    change xor e (xor11 (a x) (a y) v) = d
    simp [ed]
  exact ⟨v,v',hv,hv',h.output.agree hv hv' eq,old,cv,
    (hc.agree hv' hv (by rw [old x hx xi xj,old y hy yi yj])).trans cv,nt⟩

theorem Switched.impossible (h : Switched σ ρ n a q i j r p b g T w H L f o d k x z' A B u y c J K) (hj : n.d j = 1) : False := by
  obtain ⟨β,hh⟩ := h.blocked hj
  obtain ⟨hx,xi,xj⟩ := h.old_input h.sel.input
  obtain ⟨hy,yi,yj⟩ := h.old_input h.sel.left
  obtain ⟨v,v',hv,hv',hq,old,cv,cv',nt⟩ :=
    h.control_sensitive hx hy xi xj yi yj h.sel.qi h.control_signal β
  exact nt (hh _ _ hv hv' hq old cv cv')

end KnuthNet
