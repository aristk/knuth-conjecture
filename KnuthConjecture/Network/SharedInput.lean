import KnuthConjecture.Network.InputContact
import KnuthConjecture.Network.EarlyXor

set_option autoImplicit false

/-! # A private result and its reader cannot share an operand -/

namespace KnuthNet

open KnuthMatrix

variable {U : List Nat} {G : Program} {o q : Nat} {v : Values} {D : Domain}
  {g t : Box} {n : Net} {A : Sig → Prop} {s : Sig}

theorem Box.reads.mem (h : g.reads q) (ha : g.a ∈ U) (hb : g.b ∈ U) : q ∈ U :=
  h.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

theorem Box.inputs {i j : Nat} (hi : g.reads i) (hj : g.reads j) (ne : i ≠ j) :
    (g.a = i ∧ g.b = j) ∨ (g.a = j ∧ g.b = i) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all

private theorem possibilities (a b c d : Bool) :
    let F (x y : Bool) := if x then (if y then d else c) else (if y then b else a)
    (∃ e, ∀ x y, F x y = xor e false) ∨
    (∃ e, ∀ x y, F x y = xor e x) ∨ (∃ e, ∀ x y, F x y = xor e y) ∨
    (∃ e, ∀ x y, F x y = xor e (xor x y)) ∨
    (∃ e u w, ∀ x y, F x y = xor e (xor u x && xor w y)) := by decide +revert

theorem Box.of_table (ha : g.a ∈ U) (hb : g.b ∈ U) {i : Nat} {F : Bool → Bool → Bool}
    (h : Same D (wire v i) (fun x => F (v x g.a) (v x g.b))) :
    ∃ r : Box, r.dst = i ∧ r.a ∈ U ∧ r.b ∈ U ∧ r.ok D v := by
  let a := F false false
  let b := F false true
  let c := F true false
  let d := F true true
  have he : F = fun x y => if x then (if y then d else c) else (if y then b else a) := by
    funext x y
    cases x <;> cases y <;> rfl
  have hh := possibilities a b c d
  rw [← he] at hh
  rcases hh with ⟨e,he⟩ | ⟨e,he⟩ | ⟨e,he⟩ | ⟨e,he⟩ | ⟨e,u,w,he⟩
  · refine ⟨⟨_,g.a,g.a,false⟩,rfl,ha,ha,h.trans (Same.of_phase (b := e) ?_)⟩
    intro x _
    simp [he,wire]
  · refine ⟨⟨_,g.a,g.a,true⟩,rfl,ha,ha,false,false,h.trans (Same.of_phase (b := e) ?_)⟩
    intro x _
    simp [he,wire]
  · refine ⟨⟨_,g.b,g.b,true⟩,rfl,hb,hb,false,false,h.trans (Same.of_phase (b := e) ?_)⟩
    intro x _
    simp [he,wire]
  · exact ⟨⟨_,g.a,g.b,false⟩,rfl,ha,hb,h.trans (Same.of_phase (b := e) fun _ _ => he _ _)⟩
  exact ⟨⟨_,g.a,g.b,true⟩,rfl,ha,hb,u,w,h.trans (Same.of_phase (b := e) fun _ _ => he _ _)⟩

private theorem combine (h : Chain U (g :: G) o) (hs : Sound D v (g :: G))
    (ht : t ∈ G) (hg : g.reads q) (hr : t.reads g.dst) (hq : t.reads q)
    (hc : (refs G o).count g.dst ≤ 1) :
    ∃ H, Chain U H o ∧ Sound D v H ∧ H.length = G.length := by
  have qu := hg.mem h.1 h.2.1
  have ne : g.dst ≠ q := fun e => h.2.2.1 (e.symm ▸ qu)
  have both := Box.inputs hr hq ne
  have each (i) (hi : t.reads i) : i ∈ g.dst :: U := by
    rcases both with ⟨e,r⟩ | ⟨e,r⟩ <;> rcases hi with rfl | rfl <;> simp [e,r,qu]
  obtain ⟨H,hp,ht',_⟩ := h.2.2.2.early ht (each _ (.inl rfl)) (each _ (.inr rfl))
  have no : g.dst ∉ refs H o := by
    rw [(refs_perm hp o).count_eq,refs,List.count_cons,List.count_cons] at hc
    apply List.count_eq_zero.mp
    rcases both with ⟨e,_⟩ | ⟨_,e⟩ <;> simp only [e,beq_self_eq_true,ite_true] at hc <;> omega
  have rest : Chain (t.dst :: U) H o := by
    have sub : t.dst :: U ⊆ t.dst :: g.dst :: U := by simp
    apply ht'.2.2.2.change _ (fun _ hi => ht'.2.2.2.sep (sub hi))
    intro i hi hu
    rcases List.mem_cons.mp hu with e | e
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons_of_mem _ ((List.mem_cons.mp e).resolve_left (fun e => no (e ▸ hi)))
  obtain ⟨f,hf⟩ := Box.table hs.head
  obtain ⟨k,hk⟩ := Box.table (hs.tail _ ht)
  obtain ⟨b,hb⟩ := hf.phase
  let w (i : Nat) (x y : Bool) := if i = g.dst then xor b (f x y) else if i = g.a then x else y
  have old (i) (hi : t.reads i) (x) (hx : D x) :
      v x i = w i (v x g.a) (v x g.b) := by
    have e : i = g.dst ∨ i = q := by
      rcases both with ⟨e,r⟩ | ⟨e,r⟩ <;> rcases hi with rfl | rfl <;> simp [e,r]
    rcases e with rfl | rfl
    · exact (hb x hx).trans (by simp [w])
    simp only [w,ite_eq_right ne.symm]
    split
    · congr
    exact congrArg (v x) (hg.resolve_left (by assumption))
  obtain ⟨r,er,ra,rb,rs⟩ := Box.of_table h.1 h.2.1 (F := fun x y => k (w t.a x y) (w t.b x y))
    (hk.trans (Same.of_eq (fun x hx => by rw [← old _ (.inl rfl) _ hx,← old _ (.inr rfl) _ hx])))
  refine ⟨r::H,⟨ra,rb,fun e => ht'.2.2.1 (List.mem_cons_of_mem _ (er ▸ e)),by rwa [er]⟩,
    ?_,hp.length_eq.symm⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | h'
  · exact rs
  exact hs.tail _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ h'))

theorem Chain.no_self (h : Chain U G o) (hg : g ∈ G) : ¬g.reads g.dst := by
  induction G generalizing U with
  | nil => contradiction
  | cons r G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact fun he => h.2.2.1 (he.mem h.1 h.2.1)
    exact ih h.2.2.2 hg

theorem Chain.shared_shorter (h : Chain U G o) (hs : Sound D v G)
    (hg : g ∈ G) (ht : t ∈ G) (he : g.reads q) (hr : t.reads g.dst) (hq : t.reads q)
    (hc : (refs G o).count g.dst ≤ 1) :
    ∃ H, Chain U H o ∧ Sound D v H ∧ H.length < G.length := by
  induction G generalizing U with
  | nil => contradiction
  | cons b G ih =>
    have cnt : (refs G o).count g.dst ≤ 1 := by
      rw [refs,List.count_cons,List.count_cons] at hc
      omega
    rcases List.mem_cons.mp hg with rfl | hg
    · have ht' := (List.mem_cons.mp ht).resolve_left fun e =>
        h.no_self List.mem_cons_self (show g.reads g.dst from e ▸ hr)
      obtain ⟨H,hh,hw,hl⟩ := combine h hs ht' he hr hq cnt
      exact ⟨H,hh,hw,Nat.lt_succ_of_le (Nat.le_of_eq hl)⟩
    have ht' := (List.mem_cons.mp ht).resolve_left fun e =>
      h.sep ((show b.reads g.dst from e ▸ hr).mem h.1 h.2.1)
        (mem_ids.mpr ⟨g,List.mem_cons_of_mem _ hg,rfl⟩)
    obtain ⟨H,hh,hw,hl⟩ := ih h.2.2.2 hs.tail hg ht' cnt
    refine ⟨b::H,⟨h.1,h.2.1,h.2.2.1,hh⟩,?_,Nat.succ_lt_succ hl⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hs.head
    exact hw k hk

theorem Opt.no_shared (h : Opt D s A n) (hg : g ∈ n.G) (ht : t ∈ n.G) (he : g.reads q)
    (hc : (refs n.G n.o).count g.dst ≤ 1) (hr : t.reads g.dst) : ¬t.reads q := by
  intro hq
  obtain ⟨H,hh,hw,hl⟩ := h.run.chain.shared_shorter h.run.sound hg ht he hr hq hc
  exact h.no_drop ⟨{n with G := H},⟨h.run.lin.program_ports _ _,h.run.holds,h.run.wide,hh,hw,
    h.run.result⟩,rfl,rfl,Nat.add_lt_add_left hl _⟩

#print axioms Opt.no_shared

end KnuthNet
