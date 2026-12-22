import KnuthConjecture.Network.GroupDeletion
import KnuthConjecture.Network.LoneOperand

set_option autoImplicit false

/-! # Eliminating a fictitious input in the ordinary program

When the only use is an XOR, its output is in turn freely selectable.
One can therefore remove the XOR and apply the two-gate bound to its
output. No reordering of the XOR tree is necessary.
-/

namespace KnuthNet

open KnuthMatrix

def FreeAt (D : Domain) (s : Sig) (v : Values) (V : List Nat) (q : Nat) : Prop :=
  ∀ x, D x → ∃ y, D y ∧ s x = s y ∧ (∀ i ∈ V, v x i = v y i) ∧ v x q ≠ v y q

def Represents (D E : Domain) (s : Sig) (v : Values) (V : List Nat) : Prop :=
  ∀ x, D x → ∃ y, E y ∧ s x = s y ∧ ∀ i ∈ V, v x i = v y i

variable {U V : List Nat} {G : Program} {o q k : Nat} {D E : Domain} {v : Values}
  {g : Box} {s : Sig}

theorem FreeAt.select (h : FreeAt D s v V q) (b : Bool) :
    Represents D (fun x => D x ∧ v x q = b) s v V := by
  intro x hx
  by_cases he : v x q = b
  · exact ⟨x,⟨hx,he⟩,rfl,fun _ _ => rfl⟩
  obtain ⟨y,hy,hs,hv,hn⟩ := h x hx
  have hh : v y q = b := by cases b <;> cases a : v x q <;> simp_all
  exact ⟨y,⟨hy,hh⟩,hs,hv⟩

theorem Represents.varies (h : Represents D E s v V) (hs : ¬Fixed D s) : ¬Fixed E s := by
  rintro ⟨b,hb⟩
  apply hs
  refine ⟨b,?_⟩
  intro x hx
  obtain ⟨y,hy,he,_⟩ := h x hx
  exact he.trans (hb _ hy)

theorem Box.blocked_value (h : g.ok D v) (hc : g.conj = true) (hr : g.reads q) :
    ∃ b, Fixed (fun x => D x ∧ v x q = b) (wire v g.dst) := by
  unfold Box.ok at h
  rw [hc] at h
  obtain ⟨a,b,he⟩ := (show ∃ a b, Same D (wire v g.dst)
    (fun x => xor a (v x g.a) && xor b (v x g.b)) from h)
  rcases hr with rfl | rfl
  · exact ⟨a,(he.restrict (fun _ hx => hx.1)).fixed ⟨false,fun _ hx => by simp [hx.2]⟩⟩
  exact ⟨b,(he.restrict (fun _ hx => hx.1)).fixed ⟨false,fun _ hx => by simp [hx.2]⟩⟩

theorem Chain.free_port (h : Chain U G o) (hs : Sound D v G) (hl : Live G o)
    (ht : ¬Fixed D (wire v o)) (hq : q ∈ U) (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ≠ q)
    (hf : FreeAt D (wire v o) v V q) (hu : q ∈ refs G o)
    (hk : k ≤ 2 ∨ k ≤ 3 ∧ (refs G o).count q = 1 ∧
      ∀ g ∈ G, g.reads q → g.conj = false) :
    ∃ E H r, (∀ x, E x → D x) ∧ Represents D E (wire v o) v V ∧
      Chain V H r ∧ Sound E v H ∧ Same E (wire v o) (wire v r) ∧ H.length + k ≤ G.length := by
  induction G generalizing U V q k with
  | nil =>
    have eq := List.mem_singleton.mp hu
    subst q
    exfalso
    apply ht
    refine ⟨false,fun x hx => ?_⟩
    obtain ⟨y,_,he,_,hne⟩ := hf x hx
    exact (hne he).elim
  | cons g G ih =>
    have sub (i) (hi : i ∈ V) := ((hv i).mp hi).1
    by_cases many : 2 ≤ (refs (g :: G) o).count q
    · let E x := D x ∧ v x q = false
      have hh : Represents D E (wire v o) v V := hf.select false
      obtain ⟨H,r,hc,hs',he,hlen,_⟩ := h.mark_many hl (hs.restrict (E := E) fun _ hx => hx.1)
        (hh.varies ht) (M := [q]) (L := []) (by simp [hq]) (by simp)
        (by simpa using hv) (by simp) (by simp) (by
          simp only [List.mem_singleton]
          rintro _ rfl _
          exact ⟨false,fun _ hx => hx.2⟩) (by simp)
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hlen
      exact ⟨E,H,r,fun _ hx => hx.1,hh,hc,hs',he,by omega⟩
    have once := List.count_pos_iff.mpr hu
    have one : (refs (g :: G) o).count q = 1 := by omega
    by_cases hr : g.reads q
    · have hnot : q ∉ refs G o := by
        apply List.count_eq_zero.mp
        rw [refs,List.count_cons,List.count_cons] at one
        rcases hr with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at one <;> omega
      cases hg : g.conj with
      | true =>
        obtain ⟨b,hb⟩ := Box.blocked_value hs.head hg hr
        let E x := D x ∧ v x q = b
        have hh : Represents D E (wire v o) v V := hf.select b
        obtain ⟨H,r,hc,hs',he,hlen,hu'⟩ := h.drop_lone (hs.restrict (E := E) fun _ hx => hx.1)
          hl (hh.varies ht) List.mem_cons_self hb
        have hno := (hu' q hr (by omega)).1
        have hc' : Chain V H r := hc.change
          (fun i hi hm => (hv i).mpr ⟨hm,fun e => hno (e ▸ hi)⟩) (fun _ hi => hc.sep (sub _ hi))
        have := hk.resolve_right (fun eq => Bool.false_ne_true
          ((eq.2.2 _ List.mem_cons_self hr).symm.trans hg))
        exact ⟨E,H,r,fun _ hx => hx.1,hh,hc',hs',he,by omega⟩
      | false =>
        have hc : Chain (g.dst :: V) G o := by
          apply h.2.2.2.change
          · intro i hi hm
            exact (List.mem_cons.mp hm).elim (fun e => List.mem_cons.mpr (.inl e))
              (fun hm => List.mem_cons_of_mem _ ((hv i).mpr ⟨hm,fun e => hnot (e ▸ hi)⟩))
          intro i hi
          apply h.2.2.2.sep
          exact (List.mem_cons.mp hi).elim (fun e => List.mem_cons.mpr (.inl e))
            (fun hm => List.mem_cons_of_mem _ (sub i hm))
        have free : FreeAt D (wire v o) v V g.dst := by
          intro x hx
          obtain ⟨y,hy,he,hv',hn⟩ := hf x hx
          refine ⟨y,hy,he,hv',?_⟩
          have op := hs.head
          unfold Box.ok at op
          rw [hg] at op
          intro eq
          have ch : xor (v x g.a) (v x g.b) = xor (v y g.a) (v y g.b) :=
            (Same.symm op).agree hx hy eq
          have diff : g.a ≠ g.b := by
            intro eq
            rw [refs,List.count_cons,List.count_cons] at one
            rcases hr with rfl | rfl <;> simp [eq] at one
          rcases hr with rfl | rfl
          · rw [hv' _ ((hv _).mpr ⟨h.2.1,diff.symm⟩)] at ch
            exact hn (Bool.xor_left_inj.mp ch)
          rw [hv' _ ((hv _).mpr ⟨h.1,diff⟩)] at ch
          exact hn (Bool.xor_right_inj.mp ch)
        have ne : g.dst ∉ V := fun e => h.2.2.1 (sub _ e)
        have hh (i) : i ∈ V ↔ i ∈ g.dst :: V ∧ i ≠ g.dst := by
          by_cases h : i = g.dst <;> simp [h,ne]
        obtain ⟨E,H,r,es,er,hc',hs',he,hlen⟩ := ih hc hs.tail (hl.tail h) List.mem_cons_self
          hh free (hl.first h) (k := 2) (.inl (by omega))
        exact ⟨E,H,r,es,er,hc',hs',he,by rw [List.length_cons]; omega⟩
    obtain ⟨nq,nq'⟩ := not_or.mp hr
    have ha := (hv _).mpr ⟨h.1,Ne.symm nq⟩
    have hb := (hv _).mpr ⟨h.2.1,Ne.symm nq'⟩
    have free : FreeAt D (wire v o) v (g.dst :: V) q := by
      intro x hx
      obtain ⟨y,hy,he,hv',hn⟩ := hf x hx
      refine ⟨y,hy,he,?_,hn⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨f,hf'⟩ := Box.table hs.head
        exact hf'.agree hx hy (by rw [hv' _ ha,hv' _ hb])
      exact hv' _ hi
    have nq'' : g.dst ≠ q := fun e => h.2.2.1 (e.symm ▸ hq)
    have hh (i) : i ∈ g.dst :: V ↔ i ∈ g.dst :: U ∧ i ≠ q := by
      simp only [List.mem_cons,hv]; grind
    obtain ⟨E,H,r,es,er,hc,hs',he,hlen⟩ := ih h.2.2.2 hs.tail (hl.tail h)
      (List.mem_cons_of_mem _ hq) hh free (by simpa [refs,nq,nq'] using hu) (k := k)
      (hk.imp_right fun h => ⟨h.1,by simpa [refs,Ne.symm nq,Ne.symm nq'] using h.2.1,
        fun _ hm => h.2.2 _ (List.mem_cons_of_mem _ hm)⟩)
    refine ⟨E,g :: H,r,es,?_,⟨ha,hb,fun e => h.2.2.1 (sub _ e),hc⟩,?_,he,by
      simp only [List.length_cons]; omega⟩
    · intro x hx
      obtain ⟨y,hy,he',hh⟩ := er x hx
      exact ⟨y,hy,he',fun _ hi => hh _ (List.mem_cons_of_mem _ hi)⟩
    intro b hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (hs.restrict es).head
    exact hs' _ hm

#print axioms Chain.free_port

end KnuthNet
