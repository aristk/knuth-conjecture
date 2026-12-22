import KnuthConjecture.Network.CoreBudget

set_option autoImplicit false

/-! # Inserting an extra binary gate and removing a used constant -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {G H : Program} {U V : List Nat} {o c : Nat} {v u : Values} {x y : Bits} {T : Box}

variable {A B : Box}

theorem rewrite_short (hg : g ∈ G) {f : Wiring} (hn : f g.a = none ∨ f g.b = none) :
    (rewrite f G).length < G.length := by
  induction G with
  | nil => contradiction
  | cons a G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · have he : g.image f = none := by rcases hn with e | e <;> simp [Box.image,e]
      simp only [rewrite,List.filterMap_cons,he,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    have := ih hg
    unfold rewrite at this ⊢
    rw [List.filterMap_cons,List.length_cons]
    cases a.image f <;> simp only [List.length_cons] <;> omega

theorem Chain.kill_input (h : Chain (q :: U) G o) (hs : Sound D v G) (ho : ¬Fixed D (wire v o))
    (hf : Fixed D (wire v q)) (hu : q ∈ refs G o) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length < G.length := by
  let k i := if i = q then none else some i
  have faith : Faithful D v k (q :: U) := by
    intro i _
    unfold k
    split
    · subst i;exact hf.same (Fixed.const D false)
    exact Same.refl _ _
  obtain ⟨f,eq,hh,ha⟩ := h.propagate hs faith
  have hr := hh o h.answer
  obtain ⟨r,er⟩ : ∃ r, f o = some r := by
    cases e : f o with
    | none => rw [e] at hr;exact (ho (hr.fixed (Fixed.const D false))).elim
    | some r => exact ⟨_,rfl⟩
  have fq : f q = none := (eq _ List.mem_cons_self).trans (ite_eq_left rfl)
  rw [er] at hr
  have arr : Arrives f (q :: U) U := by
    intro i hi j he
    rw [eq _ hi] at he
    unfold k at he
    split at he
    · contradiction
    rw [← Option.some.inj he]
    exact (List.mem_cons.mp hi).resolve_left (by assumption)
  obtain ⟨g,hg,hq⟩ := (of_ref hu).resolve_left fun e => by rw [← e,fq] at er;contradiction
  exact ⟨_,_,h.rewrite_ok ha arr (fun _ e => h.sep (List.mem_cons_of_mem _ e)) er,
    h.rewrite_sound hs hh,hr,rewrite_short hg (Box.reads.marked hq fq)⟩

theorem Chain.expand (h : Chain U G o) (ht : T ∈ G) (hn : A.dst ∉ U ++ ids G)
    (ha : A.a ∈ U ∨ T.reads A.a) (hb : A.b ∈ U ∨ T.reads A.b)
    (hd : B.dst = T.dst) (hx : B.a ∈ U) (hy : B.b = A.dst) :
    ∃ H J, G.Perm (T :: J) ∧ H.Perm (A :: B :: J) ∧ Chain U H o := by
  induction G generalizing U with
  | nil => contradiction
  | cons t G ih =>
    have ns := not_or.mp (mt List.mem_append.mpr hn)
    have fresh := not_or.mp (mt List.mem_cons.mpr (show A.dst ∉ t.dst :: ids G from ns.2))
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨A::B::G,G,.refl _,.refl _,ha.elim id (fun e => e.mem h.1 h.2.1),
        hb.elim id (fun e => e.mem h.1 h.2.1),ns.1,List.mem_cons_of_mem _ hx,by simp [hy],
        by simp [hd,Ne.symm fresh.1,h.2.2.1],?_⟩
      rw [hd]
      apply h.2.2.2.change
      · intro i _ hi
        simp at hi ⊢
        grind
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.2.2.2.sep List.mem_cons_self
      rcases List.mem_cons.mp hi with e | hi
      · exact e.symm ▸ fresh.2
      exact h.2.2.2.sep (List.mem_cons_of_mem _ hi)
    obtain ⟨H,J,ep,eq,hc⟩ := ih h.2.2.2 ht (by simp [ns.1,fresh.1,fresh.2])
      (ha.imp_left (List.mem_cons_of_mem _)) (hb.imp_left (List.mem_cons_of_mem _))
      (List.mem_cons_of_mem _ hx)
    exact ⟨t::H,t::J,(ep.cons _).trans (.swap _ _ _),(eq.cons _).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)),h.1,h.2.1,h.2.2.1,hc⟩

theorem Chain.expand_before (h : Chain U G o) (he : Before G g T) (hn : A.dst ∉ U ++ ids G)
    (ha : g.reads A.a ∨ T.reads A.a) (hb : T.reads A.b)
    (hd : B.dst = T.dst) (hx : B.a ∈ U) (hy : B.b = A.dst) :
    ∃ H J, G.Perm (T :: J) ∧ H.Perm (A :: B :: J) ∧ Chain U H o := by
  obtain ⟨L,R,rfl,ht⟩ := he
  induction L generalizing U with
  | nil =>
    obtain ⟨H,J,ep,eq,hc⟩ := h.2.2.2.expand ht
      (by simpa [ids,or_left_comm,or_assoc,or_comm] using hn)
      (ha.imp_left fun a => List.mem_cons_of_mem _ (a.mem h.1 h.2.1)) (.inr hb) hd (List.mem_cons_of_mem _ hx) hy
    exact ⟨g::H,g::J,(ep.cons _).trans (.swap _ _ _),(eq.cons _).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)),h.1,h.2.1,h.2.2.1,hc⟩
  | cons t L ih =>
    obtain ⟨H,J,ep,eq,hc⟩ := ih (List.mem_cons_of_mem _ hx) h.2.2.2
      (by simpa [ids,or_left_comm,or_assoc,or_comm] using hn)
    exact ⟨t::H,t::J,(ep.cons _).trans (.swap _ _ _),(eq.cons _).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)),h.1,h.2.1,h.2.2.1,hc⟩

end KnuthNet
