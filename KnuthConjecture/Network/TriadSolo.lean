import KnuthConjecture.Network.TriadFlip

set_option autoImplicit false

/-! # Each of the three signs can change alone -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {z w : Nat} {c : Bool}
variable {W : List Nat}

theorem flip_choice (h : FlipPair σ i j) (b : Bool) :
    ∃ v, Shift σ v ∧ v i = b ∧ v j = b ∧ ∀ t ∈ σ.Re, t ≠ i → t ≠ j → v t = false := by
  obtain ⟨v,hv,vi,vj,rest⟩ := h
  cases b
  · exact ⟨_,hv.add hv,by simp [xorDir],by simp [xorDir],by simp [xorDir]⟩
  exact ⟨_,hv,vi,vj,rest⟩

theorem solo_of_pair {v : Bits} (h : Solo σ i v) (hp : FlipPair σ i j) (hr : j ∈ σ.Re)
    (ne : i ≠ j) : ∃ w, Solo σ j w := by
  obtain ⟨w,hw,wi,wj,rest⟩ := hp
  refine ⟨_,hr,h.shift.add hw,by simp [xorDir,h.rest j hr ne.symm,wj],?_⟩
  intro t ht tn
  by_cases e : t = i
  · simp [xorDir,e,h.flip,wi]
  simp [xorDir,h.rest _ ht e,rest _ ht e tn]

namespace Triad
variable (h : Triad σ n a q l g i j r s K x y z)
include h

theorem odd (hw : σ.Re.Perm (a x::a y::a z::W)) :
    ∃ v, Shift σ v ∧ (∀ t ∈ W, v t = false) ∧ xor (v (a y)) (v (a z)) ≠ v (a x) := by
  have hn := h.labels
  simp at hn
  have mob : Mobile σ (fun _ => false) (a x) (a y) (a z) := by
    refine ⟨h.real,⟨Ne.symm hn.1.1,Ne.symm hn.1.2,hn.2⟩,?_,?_⟩
    · obtain ⟨_,e,g,k,r⟩ := h.flip.symm
      exact ⟨_,e,rfl,g,k,r⟩
    obtain ⟨_,e,g,k,r⟩ := h.swap.flip.symm
    exact ⟨_,e,rfl,g,k,r⟩
  apply Classical.byContradiction
  intro no
  have big := h.big
  obtain ⟨τ,he⟩ := mob.equalize h.inst (by omega) hw
    (fun v hv hl => Classical.byContradiction (fun e => no ⟨v,hv,hl,e⟩))
  have sub (w) (hm : τ.Dom w) := ((he.dom _).mp hm).1
  have run : Runs τ.Dom (target τ) n := h.opt.run.sample id sub he.answer
  have fi : Fixed τ.Dom (n.port i) := by
    have eq := (h.signal h.first).trans ((h.reads _ h.cx).2.xor (h.reads _ h.ly).2)
    apply (eq.restrict sub).fixed
    refine ⟨xor (σ.sign (a x)) (σ.sign (a y)),fun w hm => ?_⟩
    have e := ((he.dom w).mp hm).2.1
    unfold signBit xorDir at e
    unfold coord
    exact (by have aux : ∀ a b c d : Bool, xor b d = xor a c → xor c d = xor a b := by decide
              exact aux _ _ _ _ e)
  have fg : Fixed τ.Dom (n.port g.dst) := by
    apply (h.logic.restrict sub).fixed
    refine ⟨true,fun w hm => ?_⟩
    obtain ⟨_,hy,hz⟩ := (he.dom w).mp hm
    simp [allThree,hy,hz]
  have hi := inst11_of_inst37 he.clean
  have := he.price
  obtain ⟨m,run',hx,hv,fee⟩ := h.remove run (varies_large hi (by omega)) fi fg
  have gr : Grant τ m l := by
    refine ⟨hi,run',h.linear,fun u hu => ?_⟩
    rw [Net.port,hv]
    by_cases eq : u = q
    · exact .inr (eq.symm ▸ h.value.restrict sub)
    obtain ⟨hm,ha⟩ := h.tail hw (hx ▸ hu) eq
    exact .inl (atom_iff.mpr (.inr ⟨_,hi.pre.realSub _ (he.real.symm ▸ hm),ha.restrict sub⟩))
  have := he.rank
  have := h.limit gr (by omega) (by omega)
  unfold bill at this
  omega

theorem solo : (∃ v, Solo σ (a x) v) ∧ (∃ v, Solo σ (a y) v) ∧ (∃ v, Solo σ (a z) v) := by
  obtain ⟨W,hw⟩ := h.remainder
  obtain ⟨v,hv,off,ne⟩ := h.odd hw
  obtain ⟨u,hu,ux,uy,ru⟩ := flip_choice h.flip (v (a y))
  obtain ⟨w,hv',wx,wz,rw'⟩ := flip_choice h.swap.flip (v (a z))
  have hn := h.labels
  simp at hn
  have s : Solo σ (a x) (xorDir v (xorDir u w)) := by
    refine ⟨h.real.1,hv.add (hu.add hv'),?_,?_⟩
    · exact bne_iff_ne.mpr (by rw [show xorDir u w (a x) = xor (v (a y)) (v (a z)) from
                                by rw [xorDir,ux,wx]];exact Ne.symm ne)
    intro t ht nx
    by_cases ty : t = a y
    · subst t
      simp [xorDir,uy,rw' _ ht nx hn.2]
    by_cases tz : t = a z
    · subst t
      simp [xorDir,ru _ ht nx (Ne.symm hn.2),wz]
    have hm : t ∈ W := by simpa [nx,ty,tz] using hw.mem_iff.mp ht
    simp [xorDir,off _ hm,ru _ ht nx ty,rw' _ ht nx tz]
  exact ⟨⟨_,s⟩,solo_of_pair s h.flip h.real.2.1 hn.1.1,solo_of_pair s h.swap.flip h.real.2.2 hn.1.2⟩

#print axioms solo
end Triad
end KnuthNet
