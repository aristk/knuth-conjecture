import KnuthConjecture.Network.SignalPaths

set_option autoImplicit false

/-! # Inputs, ordering and redirection in an ordinary circuit -/

namespace KnuthNet

open KnuthMatrix

variable {U V : List Nat} {G : Program} {o q i : Nat} {v : Values} {D : Domain}
  {g T : Box} {x y : Bits} {p : Nat}

theorem Box.reads.mem (h : g.reads q) (ha : g.a ∈ U) (hb : g.b ∈ U) : q ∈ U :=
  h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

theorem Box.inputs {i j : Nat} (hi : g.reads i) (hj : g.reads j) (ne : i ≠ j) :
    (g.a = i ∧ g.b = j) ∨ (g.a = j ∧ g.b = i) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all

theorem Box.and_phases (h : g.ok D v) (hc : g.conj = true) (hq : g.reads q) (hi : g.reads i)
    (ne : q ≠ i) : ∃ a b d : Bool, ∀ x, D x →
      v x g.dst = xor d (xor a (v x q) && xor b (v x i)) := by
  have op : Op D true (wire v q) (wire v i) (wire v g.dst) := by
    rw [Box.ok,hc] at h
    rcases Box.inputs hq hi ne with ⟨eq,eq'⟩ | ⟨eq,eq'⟩ <;> rw [eq,eq'] at h
    · exact h
    exact h.swap
  obtain ⟨a,b,he⟩ := op
  exact ⟨a,b,he.phase⟩

def Before (G : Program) (g T : Box) : Prop :=
  ∃ L R, G = L ++ g :: R ∧ T ∈ R

theorem before_or (hg : g ∈ G) (ht : T ∈ G) (ne : g ≠ T) :
    Before G g T ∨ Before G T g := by
  induction G with
  | nil => contradiction
  | cons a G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact .inl ⟨[],G,rfl,(List.mem_cons.mp ht).resolve_left ne.symm⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inr ⟨[],G,rfl,by assumption⟩
    rcases ih hg ht with ⟨L,R,e,mem⟩ | ⟨L,R,e,mem⟩
    · exact .inl ⟨a :: L,R,by rw [e];rfl,mem⟩
    exact .inr ⟨a :: L,R,by rw [e];rfl,mem⟩

def replaceName (q i t : Nat) := if t = i then q else t

theorem Chain.redirect_input (h : Chain U G o) (hs : Sound D v G) (hq : q ∈ U)
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ≠ q) (hi : i ∈ V) (he : Same D (wire v q) (wire v i)) :
    ∃ H r, Chain V H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length ≤ G.length := by
  let f (u) := some (replaceName i q u)
  have ok (u) : Same D (wire v u) (wire v (replaceName i q u)) := by
    unfold replaceName
    split
    · subst u;exact he
    exact Same.refl _ _
  have act : Action f G := by
    intro g hg
    have nd : g.dst ≠ q := fun e => h.sep hq (mem_ids.mpr ⟨_,hg,e⟩)
    simp [Box.step,f,replaceName,nd]
  have arr : Arrives f U V := by
    intro t ht r hr
    rw [← Option.some.inj hr]
    unfold replaceName
    split
    · exact hi
    exact (hv _).mpr ⟨ht,by assumption⟩
  exact ⟨_,_,h.rewrite_ok act arr (fun _ hm => h.sep ((hv _).mp hm).1) rfl,
    h.rewrite_sound hs (fun t _ => ok t),ok _,List.length_filterMap_le _ _⟩

/-- Before the unique reader, every other signal is unchanged. -/
theorem Sole.before (h : Sole G o q g) (hc : Chain U G o) (hs : Sound D v G)
    (hx : D x) (hy : D y) (hi : ∀ t ∈ U, t ≠ q → v x t = v y t)
    (hg : g ∈ G) (hp : g.reads p) (hne : p ≠ q) : v x p = v y p := by
  induction G generalizing U with
  | nil => contradiction
  | cons b G ih =>
    by_cases he : g = b
    · subst b
      exact hi p (hp.elim (fun e => e.symm ▸ hc.1) (fun e => e.symm ▸ hc.2.1)) hne
    have hn : ¬b.reads q := fun hm => he (h.only b List.mem_cons_self hm).symm
    obtain ⟨ha,hb⟩ := not_or.mp hn
    refine ih ⟨h.out,fun k hk => h.only _ (List.mem_cons_of_mem _ hk)⟩ hc.2.2.2 hs.tail ?_
      ((List.mem_cons.mp hg).resolve_left he)
    intro i hm ne
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨_,hh⟩ := Box.table hs.head
      exact hh.agree hx hy (by rw [hi _ hc.1 (Ne.symm ha),hi _ hc.2.1 (Ne.symm hb)])
    exact hi _ hm ne

end KnuthNet
