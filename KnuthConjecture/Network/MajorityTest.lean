import KnuthConjecture.Network.SpliceOutput

set_option autoImplicit false

/-! # Testing two observable signals against the majority function -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

variable {D : Domain} {l' : Sig} {v' : Values}

theorem Box.xor_same (h : g.ok D v') (hc : g.conj = false) (hq : g.reads q) (hi : g.reads i)
    (ne : q ≠ i) : Same D (wire v' g.dst) (fun x => xor (v' x q) (v' x i)) := by
  rw [Box.ok,hc] at h
  rcases Box.inputs hq hi ne with ⟨eq,eq'⟩ | ⟨eq,eq'⟩ <;> rw [eq,eq'] at h
  · exact h
  exact h.swap

theorem Runs.row_xor (h : Runs D l' n) {R : Row} (hr : R ∈ n.R) (e : R.Perm [q,i,j]) :
    Same D (n.port q) (fun x => xor (n.v x i) (n.v x j)) := by
  have hx := h.holds _ hr
  rw [show par n.v R = par n.v [q,i,j] from funext (fun x => par_perm e (n.v x))] at hx
  change Fixed D (fun x => xor (n.v x q) (xor (n.v x i) (xor (n.v x j) false))) at hx
  simp only [Bool.xor_false] at hx
  exact hx

theorem Mixer.options (h : Mixer n q i x) (run : Runs D l' n) (ne : q ≠ i) :
    (∃ C ∈ n.G, C.dst = x ∧ C.conj = true ∧ C.reads q ∧ C.reads i) ∨
    Same D (n.port x) (fun v => xor (n.v v q) (n.v v i)) := by
  rcases h with ⟨C,hc,rfl,cq,ci⟩ | ⟨R,hr,er⟩
  · cases e : C.conj with
    | true => exact .inl ⟨_,hc,rfl,e,cq,ci⟩
    | false => exact .inr (Box.xor_same (run.sound _ hc) e cq ci ne)
  exact .inr (run.row_xor hr (er.trans (List.Perm.swap _ _ _)))

theorem Reads.phase_sign (h : Reads σ n a) (hi : i ∈ n.X) :
    ∃ c, ∀ v, σ.Dom v → n.v v i = xor c (signBit σ v (a i)) := by
  obtain ⟨d,hd⟩ := (h i hi).2.phase
  refine ⟨xor d (σ.sign (a i)),fun v hv => ?_⟩
  rw [show n.v v i = xor d (v (a i)) from hd v hv,signBit,xorDir,← Bool.xor_assoc,
    Bool.xor_assoc d,Bool.xor_self,Bool.xor_false]

abbrev Trial := Bool → Bool → Bool → Bits

structure MajorityTest (σ : State145) (n : Net) (i j q : Nat) (t g : Box)
    (w : Trial) (d e s : Bool) : Prop where
  dom : ∀ a b c, σ.Dom (w a b c)
  left : ∀ a b c, n.v (w a b c) i = xor d a
  right : ∀ a b c, n.v (w a b c) j = xor e b
  third : ∀ a b c, n.v (w a b c) q = xor s c
  rest : ∀ a b c d e f, ∀ l ∈ n.X, l ≠ i → l ≠ j → l ≠ q → n.v (w a b c) l = n.v (w d e f) l
  visible : ∀ a b c d e f, n.v (w a b c) t.dst = n.v (w d e f) t.dst →
    n.v (w a b c) g.dst = n.v (w d e f) g.dst → major a b c = major d e f

def DecidesMajority (n : Net) (t : Box) (w : Trial) : Prop :=
  ∀ a b c d e f, n.v (w a b c) t.dst = n.v (w d e f) t.dst → major a b c = major d e f

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem samples (hs : StartFeed n f q i c) : ∃ w d e s, MajorityTest σ n i j q t g w d e s ∧
    (absorbed n f g i j → DecidesMajority n t w) := by
  obtain ⟨w,hw⟩ := cube_of_four h.independent h.inst h.long
  obtain ⟨d,hd⟩ := h.reads.phase_sign h.old_left
  obtain ⟨e,he⟩ := h.reads.phase_sign h.swap.old_left
  obtain ⟨s,hq⟩ := h.reads.phase_sign h.prim.input
  have result a b c d e f := h.result hs (hw.dom a b c) (hw.dom d e f) (hw.same a b c d e f)
  refine ⟨w,d,e,s,⟨hw.dom,?_,?_,?_,?_,?_⟩,?_⟩
  · intro l m r; rw [hd _ (hw.dom _ _ _),hw.left]
  · intro l m r; rw [he _ (hw.dom _ _ _),hw.right]
  · intro l m r; rw [hq _ (hw.dom _ _ _),hw.third]
  · intro a b c d e f' l hl li lj lq
    apply h.exterior (hw.dom _ _ _) (hw.dom _ _ _) (hw.same _ _ _ _ _ _) _ hl
    have em := h.trace.identity _ (show l ∈ m.X by
      rw [h.trace.inputs];exact mem_omit.mpr ⟨hl,by simp [lq]⟩)
    simp [inside,em,li,lj,lq]
  · intro a b c d e f et eg
    exact hw.visible _ _ _ _ _ _ (result _ _ _ _ _ _ et (.inl eg))
  intro ha a b c d e f et
  exact hw.visible _ _ _ _ _ _ (result _ _ _ _ _ _ et (.inr ha))

theorem direct_out (hs : StartFeed n f q i c) (ey : y = j) : ¬absorbed n f g i j := by
  intro ha
  obtain ⟨w,d,e,s,hw,key⟩ := h.samples hs
  obtain ⟨r,l,v,ht⟩ := Box.and_phases (h.fit.run.sound _ h.before) h.original h.tx h.ty h.xy
  have eq := key ha false (xor e l) false true (xor e l) true (by
    simp [ht _ (hw.dom _ _ _),ey,hw.right])
  cases e <;> cases l <;> contradiction

end Splice
end KnuthNet
