import KnuthConjecture.Network.PairChoice

set_option autoImplicit false

/-! # With one transmission, at least one of two primary ports is original -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n m : Net} {q i j : Nat} {s t : Sig} {D E : Domain} {g : Box} {f : Wiring} {x y : Bits}

theorem Contact.single (h : Contact n q i) (hr : Runs D s n) (hq : q ∈ n.X)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (nd : [q,i,j].Nodup) (hd : n.d q = 1) :
    ¬Contact n q j := by
  intro h'
  obtain ⟨a,ha,haq,_,haj⟩ := h.group hr hq hi hj nd
  obtain ⟨b,hb,hbq,hbj,_⟩ := h'.group hr hq hj hi (((List.Perm.swap _ _ []).cons q).nodup_iff.mp nd)
  have he : n.groups.Perm (a :: b :: (n.groups.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase
      ((List.mem_erase_of_ne (show b ≠ a from fun e => haj (e ▸ hbj))).mpr hb)).cons _)
  have cnt := (he.flatten.count_eq q).symm.trans (n.group_count hq)
  simp only [List.flatten_cons,List.count_append,hd] at cnt
  have := List.count_pos_iff.mpr haq
  have := List.count_pos_iff.mpr hbq
  omega

theorem Net.private_reader (hi : i ∈ n.X) (hd : n.d i = 1)
    (hg : g ∈ n.G) (hr : g.reads i) :
    i ∉ n.R.flatten ∧ Sole n.G n.o i g := by
  have pos := List.count_pos_iff.mpr (hr.elim
    (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2) :
        i ∈ refs n.G n.o)
  rw [n.degree (List.mem_append_left _ hi)] at hd
  exact ⟨List.count_eq_zero.mp (by omega),sole_of_count hg hr (by omega)⟩

namespace InputTrace

variable (h : InputTrace D s n m [q] f)
include h

theorem original (hc : Chain n.U n.G n.o) (hb : Basic n) (hd : ∀ g ∈ n.G, g.a ≠ g.b)
    (he : bonus f n.G n.o = 0) (hi : i ∈ m.X) (di : m.d i = 1)
    (hg : g ∈ m.G) (ha : g.conj = true) (hr : g.reads i) (hn : ¬Contact n q i) :
    ∃ b ∈ n.G, b.conj = true ∧ b.reads i ∧ b.dst = g.dst := by
  obtain ⟨b,hb',hc',hi'⟩ := (h.and_origin hc hb hd he hi hg ha hr).resolve_left hn
  obtain ⟨k,hk,_,hr',eq⟩ := h.keep_box hc hd he hi hb' hi' (fun e => hn (.inr ⟨_,hb',e,hi'⟩))
  exact ⟨b,hb',hc',hi',eq.symm.trans (congrArg Box.dst ((Net.private_reader hi di hg hr).2.only _ hk hr'))⟩

theorem routes (hc : Chain n.U n.G n.o) (hd : ∀ g ∈ n.G, g.a ≠ g.b)
    (he : bonus f n.G n.o = 0) : ∃ P, Routing f n.G m.G P [] := by
  have ap : Apart [q] n.G := by
    intro b he h1 h2
    exact hd b he ((List.mem_singleton.mp h1).trans (List.mem_singleton.mp h2).symm)
  have no := hc.no_internal h.action ap (fun _ hu => (h.marks _ hu).mp) he
  obtain ⟨P,L,hr,_⟩ := h.action.routing
  rw [h.prog]
  refine ⟨n.G.filterMap (fun g => f g.dst),hr.origin,
    fun _ hg _ eq _ => List.mem_filterMap.mpr ⟨_,hg,eq⟩,?_⟩
  intro g hg i hi _
  have hh := h.action _ hg
  have hn := no _ (mem_ids.mpr ⟨_,hg,rfl⟩)
  by_cases hm : ∃ b, g.image f = some b
  · obtain ⟨b,hb⟩ := hm
    exact .inl ⟨_,List.mem_filterMap.mpr ⟨_,hg,hb⟩,hb⟩
  have ee : f g.dst = some i := by
    cases ea : f g.a <;> cases eb : f g.b <;>
      simp only [Box.step,Box.receives,Box.image,ea,eb] at hh hi hm <;> grind
  exact .inr ⟨ee,List.mem_filterMap.mpr ⟨_,hg,ee⟩⟩

theorem routed_change (hr : Runs E t n) (hd : ∀ g ∈ n.G, g.a ≠ g.b)
    (zero : bonus f n.G n.o = 0) (hj : j ∈ m.X) (dj : m.d j = 1)
    (hg : g ∈ m.G) (hs : g.reads j)
    (hx : E x) (hy : E y) (hq : n.v x q = n.v y q)
    (hi : ∀ i ∈ m.X, i ≠ j → n.v x i = n.v y i) (ho : t x ≠ t y) :
    n.v x g.dst ≠ n.v y g.dst := by
  obtain ⟨hn,hsole⟩ := Net.private_reader hj dj hg hs
  obtain ⟨_,route⟩ := h.routes hr.chain hd zero
  apply route.change hsole (by simp) h.output hr.chain hr.sound hx hy _
    (fun e => ho (hr.result.agree hx hy e))
  let C (z : Bits) := E z ∧ n.v z q = n.v x q
  have cx : C x := ⟨hx,rfl⟩
  have cy : C y := ⟨hy,hq.symm⟩
  obtain ⟨hh,hf⟩ := h.transport (E := C)
    (fun _ hm => (hr.holds _ hm).restrict (fun _ h => h.1)) (by
      intro i hm
      obtain rfl := List.mem_singleton.mp hm
      exact ⟨_,fun _ h => h.2⟩)
  have keep := h.run.lin.other_wires (n := m) hj hn (fun _ hm => (hh _ hm).eq cx cy) hi
  intro l hl hm
  have neq : signal n.v (f l) x ≠ signal n.v (f l) y := fun e => hm ((hf _ hl).agree cx cy e)
  cases eq : f l with
  | none => rw [eq] at neq; exact (neq rfl).elim
  | some k =>
    rw [eq] at neq
    exact congrArg some (Classical.byContradiction fun e => neq (keep k (h.arrives _ hl _ eq) e))

end InputTrace

#print axioms InputTrace.routed_change

end KnuthNet
