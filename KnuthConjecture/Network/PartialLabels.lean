import KnuthConjecture.Network.MainInduction
import KnuthConjecture.Network.SharedInput
import KnuthConjecture.Network.Determines

set_option autoImplicit false

/-! # Translations that satisfy the gate rules off a specified set -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows}

variable {D : Domain} {G : Program} {U : List Nat} {o c : Nat} {v : Values} {x y w : Bits} {T : Box}

def Box.valid (w : Bits) (g : Box) : Prop :=
  w g.dst = xor (w g.a) (w g.b) ∧ (g.conj = true → w g.a = false ∧ w g.b = false)

structure PartialLabels (n : Net) (w : Bits) (P : Box → Prop) : Prop where
  input : ∀ i ∈ n.X, w i = true
  answer : w n.o = false
  rows : ∀ r ∈ n.R, parityOver r w = false
  valid : ∀ g ∈ n.G, ¬P g → g.valid w

theorem MainCase.defect {P : Box → Prop} (h : MainCase σ n a) (hb : Balanced σ)
    (hw : PartialLabels n w P) : ∃ g ∈ n.G, P g ∧ ¬g.valid w := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨z,hz,hf⟩ := balanced_flip h.fit.inst hb
  have ne : z ≠ fun _ => false := by
    obtain ⟨l,hl⟩ := List.exists_mem_of_length_pos (show 0 < σ.Fp.length by have := h.six;omega)
    intro e
    have := hf _ (real_of_mem h.inst (h.inst.normal.pivotsSub _ hl))
    rw [e] at this
    contradiction
  refine h.asymmetric ⟨_,hz,ne,w,⟨hw.rows,?_⟩,fun i hi =>
    (hw.input i hi).trans (hf _ (h.read_real (List.mem_map_of_mem hi))).symm⟩
  intro g hg
  by_cases e : P g
  · exact Classical.byContradiction fun he => hn ⟨_,hg,e,he⟩
  exact hw.valid _ hg e

theorem Chain.before_label (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hi : ∀ t ∈ U, xor (v x t) (v y t) = w t) (hg : g ∈ G)
    (hh : ∀ t ∈ G, t ≠ g → t.valid w) :
    ∀ t, g.reads t → xor (v x t) (v y t) = w t := by
  induction G generalizing U with
  | nil => contradiction
  | cons b G ih =>
    by_cases he : g = b
    · subst b
      exact fun _ e => hi _ (e.mem h.1 h.2.1)
    have hc : Chain U [b] b.dst := ⟨h.1,h.2.1,h.2.2.1,List.mem_cons_self⟩
    have hw : Sound D v [b] := fun _ e => hs _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp e)))
    have hd := hc.diff hw hx hy w hi (by
      intro t ht
      rw [List.mem_singleton.mp ht]
      exact hh _ List.mem_cons_self (Ne.symm he))
    refine ih h.2.2.2 hs.tail ?_ ((List.mem_cons.mp hg).resolve_left he)
      (fun _ hm => hh _ (List.mem_cons_of_mem _ hm))
    intro i hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hd
    exact hi _ hm

def adjust (v : Values) (w : Bits) (e : Bits → Bits) (c : Sig) : Values :=
  fun x i => xor (v (e x) i) (c x && w i)

theorem Box.valid.adjusted {e : Bits → Bits} {c : Sig} (h : g.valid w) (hg : g.ok D v)
    (he : ∀ x, D x → D (e x)) : g.ok D (adjust v w e c) := by
  cases hc : g.conj with
  | true =>
    obtain ⟨ha,hb⟩ := h.2 hc
    have ho := h.1.trans (by simp [ha,hb] : xor (w g.a) (w g.b) = false)
    rw [Box.ok,hc] at hg ⊢
    obtain ⟨a,b,eq⟩ := hg
    refine ⟨a,b,?_⟩
    rw [show wire (adjust v w e c) g.dst = (wire v g.dst ∘ e) from by
      funext x;simp [wire,adjust,ho]]
    simpa [adjust,wire,Function.comp_def,ha,hb] using eq.sample he
  | false =>
    rw [Box.ok,hc] at hg ⊢
    obtain ⟨b,eq⟩ := Same.phase hg
    refine Same.of_phase (b := b) ?_
    intro x hx
    have ev := eq _ (he _ hx)
    simp only [wire] at ev
    simp only [wire,adjust,h.1,ev]
    cases c x <;> simp [Bool.xor_comm,Bool.xor_left_comm]

theorem PartialLabels.adjusted {P : Box → Prop} (h : PartialLabels n w P)
    (hr : Runs D t n) {e : Bits → Bits} {c : Sig} (he : ∀ x, D x → D (e x))
    (hs : ∀ x, D x → t x = t (e x)) :
    Holds D (adjust n.v w e c) n.R ∧ Same D t (wire (adjust n.v w e c) n.o) := by
  have old := hr.sample e he hs
  refine ⟨?_,?_⟩
  · intro r hr'
    obtain ⟨d,hd⟩ := hr.holds _ hr'
    refine ⟨d,fun x hx => ?_⟩
    have eq := hd _ (he x hx)
    change parityOver r (n.v (e x)) = d at eq
    change parityOver r (adjust n.v w e c x) = d
    unfold adjust
    cases c x
    · simpa using eq
    simp only [Bool.true_and,parityOver_xor,h.rows r hr',eq,Bool.xor_false]
  · rw [show wire (adjust n.v w e c) n.o = wire (n.v ∘ e) n.o from by
      funext x;simp [wire,adjust,h.answer]]
    exact old.result

variable {r : Box}

theorem Chain.retarget (h : Chain U G o) (hg : g ∈ G) (hr : r.dst = g.dst)
    (ha : r.a ∈ U ∨ g.reads r.a) (hb : r.b ∈ U ∨ g.reads r.b) :
    ∃ H J, G.Perm (g :: J) ∧ H.Perm (r :: J) ∧ Chain U H o := by
  induction G generalizing U with
  | nil => contradiction
  | cons t G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨r::G,G,.refl _,.refl _,⟨?_,?_,by rw [hr]; exact h.2.2.1,by rw [hr]; exact h.2.2.2⟩⟩
      · exact ha.elim id fun e => e.mem h.1 h.2.1
      exact hb.elim id fun e => e.mem h.1 h.2.1
    obtain ⟨H,J,ep,eq,hc⟩ := ih h.2.2.2 hg (ha.imp_left (List.mem_cons_of_mem _))
      (hb.imp_left (List.mem_cons_of_mem _))
    exact ⟨t::H,t::J,(ep.cons _).trans (.swap _ _ _),(eq.cons _).trans (.swap _ _ _),
      h.1,h.2.1,h.2.2.1,hc⟩

theorem Net.two_uses (hg : g ∈ n.G) (gq : g.reads q) (ht : T ∈ n.G) (tq : T.reads q)
    (ne : g ≠ T) (hu : q ∈ n.U) (hd : n.d q ≤ 2) :
    q ∉ n.R.flatten ∧ q ≠ n.o ∧ ∀ l ∈ n.G, l.reads q → l = g ∨ l = T := by
  let G := (n.G.erase g).erase T
  have he : n.G.Perm (g :: T :: G) := (List.perm_cons_erase hg).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr ht)).cons _)
  rw [n.degree hu,(refs_perm he _).count_eq,refs,refs,List.count_cons,List.count_cons,
    List.count_cons,List.count_cons] at hd
  have zero : q ∉ n.R.flatten ∧ q ∉ refs G n.o := by
    apply And.intro <;> apply List.count_eq_zero.mp <;>
      rcases gq with h1 | h1 <;> rcases tq with h2 | h2 <;>
        simp only [← h1,← h2,beq_self_eq_true,ite_true] at hd <;> omega
  refine ⟨zero.1,fun e => zero.2 (e ▸ answer_ref _ _),?_⟩
  intro l hl hq
  rcases List.mem_cons.mp (he.mem_iff.mp hl) with eq | hl
  · exact .inl eq
  exact .inr ((List.mem_cons.mp hl).resolve_right (fun e => zero.2
    (hq.mem (box_refs e n.o).1 (box_refs e n.o).2)))

theorem Box.valid_of_diff {D : Domain} {l : Values} (h : g.ok D l) (hv : D x) (hw : D w)
    (hc : g.conj = true → l x g.a = l w g.a ∧ l x g.b = l w g.b) :
    g.valid (xorDir (l x) (l w)) := by
  unfold Box.ok Op at h
  split at h
  · rename_i he
    obtain ⟨ha,hb⟩ := hc he
    obtain ⟨_,_,eq⟩ := h
    have same : l x g.dst = l w g.dst := eq.agree hv hw (by simp [wire,ha,hb])
    simp [Box.valid,xorDir,same,ha,hb]
  rename_i he
  exact ⟨(h.diff hv hw).trans (xor_exchange _ _ _ _),fun e => (he e).elim⟩

end KnuthNet
