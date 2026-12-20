import KnuthConjecture.LowerBound.Class9
import KnuthConjecture.LowerBound.Extra9
import KnuthConjecture.LowerBound.Price9

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ τ : State145} {m d e u q t i j : Nat} {a b c : Bool} {w : Wire}

def Gone (e u : Nat) (z : Wire) := z = .gate e ∨ z = .gate u

theorem Fork.outsideM (f : Fork σ m d e a b c) (r : Nat) (hr : r < σ.c.length)
    (read : Reads σ.c[r] (.inp i)) : r ≠ m := by
  intro eq
  subst r
  rcases f.pair with ⟨l,s⟩|⟨l,s⟩ <;> simp [Reads,l,s] at read

theorem Fork.tri (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (s : Slice σ τ) (fix : ∀ v, τ.Dom v → gv11 σ.c d v = a)
    (L : List Nat) (nd : L.Nodup)
    (ok : ∀ r ∈ L, r ≠ d ∧ r ≠ e ∧ r ≠ m ∧ r ≠ u ∧
      ((r < m ∧ FreeAt σ τ (Gone e u) r) ∨ Cheap σ τ r))
    (I : List Nat) (ni : I.Nodup)
    (fi : ∀ i ∈ I, referencesInput σ.c i = true ∧ Fixed τ (input11 i))
    (atoms : Atoms σ τ)
    (cost : phi11 σ - phi11 τ ≤ 5 + (L.length : Int) + I.length) : False := by
  have ue : u < e := pe.ok h.inst.pre.wf
  have em := f.em
  have ud : u ≠ d := fun eq => f.swap.noE pe.read (by rw [eq])
  have inp := omitInputs (τ := τ) (H := Gone e u) h I ni (fun i hi => (fi i hi).1)
    (fun i r _ => atoms i r) (fun i hi _ => .inl (fi i hi).2)
  refine f.spend h s fix (u::L) (Gone e u) inp
    (List.nodup_cons.mpr ⟨fun z => (ok _ z).2.2.2.1 rfl,nd⟩) ?_ ?_ (by simp [Gone]) ?_ ?_ ?_
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|mem
    · exact ⟨ud,by omega,by omega,.inl (by omega)⟩
    obtain ⟨rd,re,rm,_,z⟩ := ok r mem
    exact ⟨rd,re,rm,z.imp And.left id⟩
  · intro k hk
    simp [Gone] at hk
    omega
  · intro r hr z rz hz
    rcases hz with rfl|rfl
    · exact .inr (.inl (f.swap.sole hr rz))
    · exact .inr (.inr (.inr ⟨only f.swap.dl hr pe.read pu rz,rfl⟩))
  · intro r hr nh
    rcases List.mem_cons.mp hr with rfl|mem
    · exact (nh (.inr rfl)).elim
    · exact (ok r mem).2.2.2.2.imp And.right id
  · simp; omega

theorem Fork.predTri (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.gate q) (.gate t)) (lt : t < q)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (fix : ∀ v, τ.Dom v → gv11 σ.c d v = a) :
    q ≠ d ∧ q ≠ e ∧ q ≠ m ∧ q ≠ u ∧ q < m ∧ FreeAt σ τ (Gone e u) q := by
  have qd : q < d := pd.ok h.inst.pre.wf
  have dm := f.dm
  have aux {x} (r : Reads (σ.c[d]'f.dl) x) : ¬ Gone e u x := by
    rintro (eq|eq)
    · exact f.noE r eq
    · subst x
      exact f.ne (only f.swap.dl f.dl pe.read pu r)
  exact ⟨by omega,fun eq => aux pd.read (.inl (by rw [eq])),by omega,
    fun eq => aux pd.read (.inr (by rw [eq])),by omega,f.freePred h fix pd lt (aux pd.swap.read)⟩

theorem Fork.gateTri (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.gate q) (.gate t)) (lt : t < q)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (s : Slice σ τ) (fix : ∀ v, τ.Dom v → gv11 σ.c d v = a)
    (atoms : Atoms σ τ) (cost : phi11 σ - phi11 τ ≤ 8)
    (ri : referencesInput σ.c i = true) (fi : Fixed τ (input11 i))
    (ij : i ≠ j) (fj : Fixed τ (input11 j)) :
    referencesInput σ.c j = false ∧
      ∀ g (hg : g < σ.c.length), Reads σ.c[g] (.inp i) → g = q ∨ g = e ∨ g = u := by
  obtain ⟨qd,qe,qm,qu,z⟩ := f.predTri h pd lt pe pu fix
  constructor
  · apply Bool.eq_false_iff.mpr
    intro rj
    apply f.tri h pe pu s fix [q] (by simp) _ [i,j] (by simp [ij]) _ atoms (by simpa)
    · simpa using (show q ≠ d ∧ q ≠ e ∧ q ≠ m ∧ q ≠ u ∧
          ((q < m ∧ FreeAt σ τ (Gone e u) q) ∨ Cheap σ τ q) from ⟨qd,qe,qm,qu,.inl z⟩)
    · simp [ri,rj,fi,fj]
  · intro r hr rr
    apply Classical.byContradiction
    intro no
    have rd : r ≠ d := by
      intro eq
      subst r
      rcases pd with ⟨l,s⟩|⟨l,s⟩ <;> simp [Reads,l,s] at rr
    have rq : r ≠ q := fun eq => no (.inl eq)
    apply f.tri h pe pu s fix [r,q] (by simp [rq]) _ [i] (by simp) _ atoms (by simpa)
    · intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact ⟨rd,fun eq => no (.inr (.inl eq)),f.outsideM _ hr rr,fun eq => no (.inr (.inr eq)),
          .inr ⟨hr,i,fi,rr⟩⟩
      · exact ⟨qd,qe,qm,qu,.inl z⟩
    · simp [ri,fi]

end C9
