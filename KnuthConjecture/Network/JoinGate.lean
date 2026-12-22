import KnuthConjecture.Network.HighQuartet

set_option autoImplicit false

/-! # Treating the result of a gate on two private inputs as a new primary -/

namespace KnuthNet

open KnuthMatrix

variable {n m : Net} {D : Domain} {s : Sig} {i j q : Nat} {g : Box}

theorem Box.ports {g : Box} (hi : g.reads i) (hj : g.reads j) (ne : i ≠ j) :
    (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a) := by
  unfold reads at *
  grind

structure Joined (n m : Net) (g : Box) (i j : Nat) : Prop where
  gate : g ∈ n.G
  pair : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a)
  prog : n.G.Perm (g :: m.G)
  val : m.v = n.v
  out : m.o = n.o
  inputs : m.X = g.dst :: omitNames [i,j] n.X
  rows : m.R = n.R
  price : m.price + 2 = n.price
  fresh : g.dst ∉ n.U
  external : g.dst ∉ m.R.flatten
  same : ∀ t ∈ n.U, t ≠ i → t ≠ j → m.d t = n.d t

theorem Runs.join (h : Runs D s n) (hb : Basic n) (hi : i ∈ n.X) (hj : j ∈ n.X)
    (ne : i ≠ j) (di : n.d i = 1) (dj : n.d j = 1)
    (hg : g ∈ n.G) (gi : g.reads i) (gj : g.reads j) :
    ∃ m, Runs D s m ∧ Basic m ∧ Joined n m g i j := by
  have pair := Box.ports gi gj ne
  have ih : i ∈ n.U := List.mem_append_left _ hi
  have jh : j ∈ n.U := List.mem_append_left _ hj
  have ha : g.a ∈ n.U ∧ g.b ∈ n.U := by rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ih,jh]
  obtain ⟨H,perm,hc,_⟩ := h.chain.early hg ha.1 ha.2
  have nd := hc.2.2.1
  let X := omitNames [i,j] n.X
  let m := {n with X := g.dst :: X, G := H}
  have sub (t) : t ∈ X ++ n.Y ↔ t ∈ n.U ∧ t ≠ i ∧ t ≠ j := by
    have ni : i ∉ n.Y := fun e => h.lin.out e hi
    have nj : j ∉ n.Y := fun e => h.lin.out e hj
    rw [List.mem_append,show t ∈ X ↔ t ∈ n.X ∧ t ∉ [i,j] from mem_omit]
    simp only [Net.U,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,not_or]
    grind
  have hno : g.dst ∉ X ++ n.Y := fun e => nd ((sub _).mp e).1
  have names : m.U.Nodup := List.nodup_cons.mpr ⟨hno,
    (List.Sublist.append (List.filter_sublist (l := n.X)) (.refl n.Y)).nodup h.lin.names⟩
  have ai := (Net.private_reader hi di hg gi).1
  have aj := (Net.private_reader hj dj hg gj).1
  have lin : Lin m.X m.Y m.R m.P := ⟨names,
    fun _ e => List.mem_cons_of_mem _ ((sub _).mpr ⟨h.lin.rows _ e,fun f => ai (f ▸ e),
      fun f => aj (f ▸ e)⟩),fun _ e => (mem_ports.mp e).2,h.lin.square⟩
  have dis (t) (ht : t ∈ n.U) (hd : n.d t = 1) (hr : g.reads t) : t ∉ refs H n.o := by
    rw [n.degree ht,(refs_perm perm _).count_eq,refs,List.count_cons,List.count_cons] at hd
    apply List.count_eq_zero.mp
    rcases hr with rfl | rfl <;> simp only [beq_self_eq_true,ite_true] at hd <;> omega
  have chain : Chain m.U m.G m.o := by
    apply hc.2.2.2.change
    · intro t ht hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ ((sub _).mpr ⟨hm,fun e => dis _ ih di gi (e ▸ ht),
        fun e => dis _ jh dj gj (e ▸ ht)⟩)
    intro t ht
    apply hc.2.2.2.sep
    exact List.mem_cons.mpr ((List.mem_cons.mp ht).imp_right fun hh => ((sub _).mp hh).1)
  have old : m.G ⊆ n.G := fun _ e => perm.mem_iff.mpr (List.mem_cons_of_mem _ e)
  have run : Runs D s m := ⟨lin,h.holds,h.wide,chain,fun _ e => h.sound _ (old e),h.result⟩
  have same (t) (ht : t ∈ n.U) (hi : t ≠ i) (hj : t ≠ j) : m.d t = n.d t := by
    rw [m.degree (List.mem_cons_of_mem _ ((sub _).mpr ⟨ht,hi,hj⟩)),n.degree ht,
      (refs_perm perm _).count_eq]
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [m,refs,Ne.symm hi,Ne.symm hj]
  have pay (t) (ht : t ∈ n.Y) : m.d t = n.d t :=
    same _ (List.mem_append_right _ ht) (h.lin.sep hi ht).symm (h.lin.sep hj ht).symm
  have live (t) (ht : t ∈ n.G) : t.dst ∈ refs H n.o := by
    have hm := (refs_perm perm n.o).mem_iff.mp (hb.live _ ht)
    have ne (v) (hv : v ∈ n.U) : t.dst ≠ v :=
      fun e => h.chain.sep hv (mem_ids.mpr ⟨_,ht,e⟩)
    exact (List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left (ne _ ha.1))).resolve_left (ne _ ha.2)
  have used (t) (ht : t ∈ m.X) : t ∈ m.L := by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_append_right _ (mem_ports.mpr ⟨live _ hg,List.mem_cons_self⟩)
    obtain ⟨ht,ht'⟩ := mem_omit.mp ht
    simp at ht'
    exact List.count_pos_iff.mp ((same _ (List.mem_append_left _ ht) ht'.1 ht'.2).symm ▸
      (show 0 < n.d t from List.count_pos_iff.mpr (hb.used _ ht)) : 0 < m.d t)
  have bm : Basic m := ⟨⟨hb.normal.distinct,hb.normal.wide,
    fun t ht => show 2 ≤ m.d t from (pay t ht).symm ▸ hb.normal.paid t ht,
    fun t ht he => show 3 ≤ m.d t from (pay t ht).symm ▸ hb.normal.branch t ht he⟩,
    used,fun _ ht => live _ (old ht)⟩
  refine ⟨_,run,bm,hg,pair,perm,rfl,rfl,rfl,rfl,?_,nd,fun e => nd (h.lin.rows _ e),same⟩
  have len : X.length + 2 = n.X.length :=
    length_omit_sub (M := [i,j]) (by simp [hi,hj]) (by simp [ne]) h.lin.inputs
  have := perm.length_eq
  simp only [m,Net.price,Net.gates,List.length_cons] at *
  omega

theorem Joined.old (h : Joined n m g i j) (ht : q ∈ m.X) (hn : q ≠ g.dst) :
    q ∈ n.X ∧ q ≠ i ∧ q ≠ j := by
  rw [h.inputs] at ht
  simpa using mem_omit.mp ((List.mem_cons.mp ht).resolve_left hn)

theorem Joined.kept (h : Joined n m g i j) (ht : q ∈ n.X) (hi : q ≠ i) (hj : q ≠ j) : q ∈ m.X := by
  rw [h.inputs]
  exact List.mem_cons_of_mem _ (mem_omit.mpr ⟨ht,by simp [hi,hj]⟩)

#print axioms Runs.join

end KnuthNet
