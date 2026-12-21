import KnuthConjecture.Network.ComparisonLabels

set_option autoImplicit false

/-! # Two odd transmissions are necessary to break symmetry -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {v w δ : Bits} {T : Box}

structure TwoReaders (n : Net) (q : Nat) (g T : Box) : Prop where
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  other : T ∈ n.G
  and₂ : T.conj = true
  next : T.reads q
  ne : g ≠ T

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
        simp only [← h1,← h2,beq_self_eq_true,if_true] at hd <;> omega
  refine ⟨zero.1,fun e => zero.2 (e ▸ answer_ref _ _),?_⟩
  intro l hl hq
  rcases List.mem_cons.mp (he.mem_iff.mp hl) with eq | hl
  · exact .inl eq
  exact .inr ((List.mem_cons.mp hl).resolve_right (fun e => zero.2
    (hq.mem (box_refs e n.o).1 (box_refs e n.o).2)))

namespace TwoReaders

variable (d : TwoReaders n q g T)
include d

theorem swap : TwoReaders n q T g :=
  ⟨d.other,d.and₂,d.next,d.gate,d.conj,d.arg,d.ne.symm⟩

theorem count (hu : q ∈ n.U) (hd : n.d q ≤ 2) :
    q ∉ n.R.flatten ∧ q ≠ n.o ∧ ∀ l ∈ n.G, l.reads q → l = g ∨ l = T :=
  Net.two_uses d.gate d.arg d.other d.next d.ne hu hd

theorem disjoint (h : BranchRow σ n a q i j r p) :
    ∀ x ∈ n.X, ¬Contact (n.turn q r) q x := by
  have c := (show TwoReaders (n.turn q r) q g T from
    ⟨d.gate,d.conj,d.arg,d.other,d.and₂,d.next,d.ne⟩).count
    (List.mem_append_left _ List.mem_cons_self) (by simp [h.twice])
  rintro x hx (⟨s,hs,_,hq,_⟩ | ⟨l,hl,lq,lx⟩)
  · exact c.1 (List.mem_flatten.mpr ⟨_,hs,hq⟩)
  have hc : l.conj = true := (c.2.2 _ hl lq).elim (fun e => e.symm ▸ d.conj) (fun e => e.symm ▸ d.and₂)
  exact h.internal hl hc lq lx hx

end TwoReaders

structure OddPair (n : Net) (q : Nat) (g T : Box) (w : Bits) : Prop extends TwoReaders n q g T where
  partial' : PartialLabels n w (fun l => l = g ∨ l = T)
  even : w q = false
  first : w g.dst = true
  second : w T.dst = true
  propagate : ∀ l ∈ n.G, w l.dst = xor (w l.a) (w l.b)

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem two_errors (hs : LA k) :
    ∃ g T w, OddPair n q g T w := by
  obtain ⟨w,hw,even,prop⟩ := h.assign hs
  obtain ⟨g,hg,⟨hc,hr⟩,bad⟩ := h.defect h.balanced hw
  have odd (l) (hl : l ∈ n.G) (hr : l.reads q) (ne : ¬l.valid w) :
      w l.dst = true ∧ ∃ x, l.reads x ∧ w x = true := by
    obtain ⟨x,hx,nx⟩ := Box.reads.other hr (h.diff _ hl)
    have one : w x = true := by
      apply (show ∀ x : Bool, x ≠ false → x = true by decide)
      intro e
      refine ne ⟨prop _ hl,fun _ => ?_⟩
      rcases Box.inputs hx hr nx with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,e,even]
    refine ⟨?_,x,hx,one⟩
    rw [prop _ hl]
    rcases Box.inputs hx hr nx with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,one,even]
  obtain ⟨dg,x,hx,wx⟩ := odd _ hg hr bad
  have ex : ∃ t ∈ n.G, t ≠ g ∧ ¬t.valid w := by
    apply Classical.byContradiction
    intro hn
    have hh : PartialLabels n w (· = g) :=
      ⟨hw.input,hw.answer,hw.rows,fun t ht ne => Classical.byContradiction fun e => hn ⟨_,ht,ne,e⟩⟩
    exact h.one_defect h.balanced hh hg hc hr hx even wx dg
  obtain ⟨t,ht,ne,bad'⟩ := ex
  obtain ⟨ct,rt⟩ := Classical.byContradiction fun e => bad' (hw.valid _ ht e)
  have d : TwoReaders n q g t := ⟨hg,hc,hr,ht,ct,rt,ne.symm⟩
  have d' : TwoReaders (n.turn q r) q g t := ⟨hg,hc,hr,ht,ct,rt,ne.symm⟩
  have only := (d'.count (List.mem_append_left _ List.mem_cons_self) (by simp [h.twice])).2.2
  exact ⟨_,_,_,d,⟨hw.input,hw.answer,hw.rows,
    fun _ hu hn => hw.valid _ hu fun e => hn (only _ hu e.2)⟩,even,dg,(odd _ ht rt bad').1,prop⟩

theorem must_double (ha : AndInput n q) (hk : AndPorts k) :
    ∃ g T w, OddPair n q g T w := h.two_errors (h.la ha hk)

end PairTrace

theorem BranchRow.odd_pair (h : BranchRow σ n a q i j r p) (ht : TwoReaders n q g T) :
    ∃ w, OddPair n q g T w := by
  have any {τ : State145} {b : Bool} (i j) (h : BranchRow σ n a q i j r p)
      (cmp : KnuthChart.Comparison σ τ (a i) (a j) p b) : ∃ w, OddPair n q g T w := by
    obtain ⟨_,_,_,_,pr⟩ := h.restrict cmp
    have ha : AndInput n q := ⟨_,ht.gate,ht.conj,ht.arg⟩
    obtain ⟨u,v,w,hp⟩ := pr.must_double ha (pr.ports_after
      (fun x hx _ => ht.disjoint h _ (pr.before hx).1) (pr.no_merged_and ha))
    have ht' : TwoReaders (n.turn q r) q u v := ⟨hp.gate,hp.conj,hp.arg,hp.other,hp.and₂,hp.next,hp.ne⟩
    have only := (ht'.count (List.mem_append_left _ List.mem_cons_self) (by simp [pr.twice])).2.2
    have hg := only _ ht.gate ht.arg
    have hh := only _ ht.other ht.next
    refine ⟨w,ht,⟨hp.partial'.input,hp.partial'.answer,hp.partial'.rows,?_⟩,hp.even,?_,?_,hp.propagate⟩
    · intro l hl hn
      apply hp.partial'.valid _ hl
      have := ht.ne
      grind
    · exact hg.elim (fun e => e.symm ▸ hp.first) (fun e => e.symm ▸ hp.second)
    exact hh.elim (fun e => e.symm ▸ hp.first) (fun e => e.symm ▸ hp.second)
  obtain ⟨τ,b,hc | hc⟩ := h.exact
  · exact any _ _ h hc
  exact any _ _ h.swap hc

#print axioms BranchRow.odd_pair

end KnuthNet
