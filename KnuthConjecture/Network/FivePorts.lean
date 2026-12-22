import KnuthConjecture.Network.FiveLabels

set_option autoImplicit false

/-! # A branching bottom XOR feeds two odd ANDs

Complement an assignment on the diagonal. Differences of wire values
give correct labels away from the readers. The only possible error
is an AND transmitting an odd label. One error would allow deleting
that AND, so both readers must be of this kind.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m : Net} {a : Nat → Nat} {b : Nat → Sig}
  {p q g : Box} {i j : Nat} {H : Program} {f : Wiring}

theorem readers_only {G : Program} {o : Nat} (hg : g ∈ G) (hr : g.reads i)
    (hp : p ∈ G) (hr' : p.reads i) (ne : g ≠ p) (two : (refs G o).count i ≤ 2) :
    i ≠ o ∧ ∀ t ∈ G, t.reads i → t = g ∨ t = p := by
  let k : Net := ⟨[i],[],[],G,o,fun _ _ => false⟩
  have hi : i ∈ k.U := List.mem_append_left _ List.mem_cons_self
  exact (Net.two_uses (n := k) hg hr hp hr' ne hi
    (by simpa [k.degree hi,k] using two)).2

namespace FiveGates

variable (h : FiveGates σ n a b)
include h

theorem assign (ha : p.a ∈ n.X) (hb : p.b ∈ n.X) (hp : p ∈ n.G) (hx : p.conj = false)
    (branch : 2 ≤ (refs n.G n.o).count p.dst) :
    (refs n.G n.o).count p.dst = 2 ∧
    ∃ w, PartialLabels n w (fun g => g.conj = true ∧ g.reads p.dst) ∧ w p.dst = false ∧
      ∀ g ∈ n.G, w g.dst = xor (w g.a) (w g.b) := by
  obtain ⟨τ,face⟩ := h.chart ha hb hp
  obtain ⟨H,m,f,perm,chain,tr,inputs⟩ := h.trace face ha hb hp hx
  obtain ⟨two,zero,u,hu,prim,_⟩ := h.face_labels face ha hb hp branch perm tr inputs
  obtain ⟨old,agree⟩ := (face.domain _).mp (base τ)
  obtain ⟨y,hy,answer,flip⟩ := complement h.fit.inst h.balanced old
  have change (i) (hi : i ∈ n.X) : signBit σ y (a i) = !signBit σ τ.x0 (a i) := by
    simp [signBit,xorDir,flip _ (real_of_mem h.inst (h.reads _ hi).1)]
  have new : τ.Dom y := (face.domain _).mpr ⟨hy,by rw [change _ ha,change _ hb,agree]⟩
  let w := xorDir (n.v τ.x0) (n.v y)
  have read (i) (hi : i ∈ n.X) : w i = true := by
    apply ((h.reads _ hi).2.diff old hy).trans
    simp [coord,flip _ (real_of_mem h.inst (h.reads _ hi).1)]
  have inp (i) (hi : i ∈ m.X) : xor (m.v τ.x0 i) (m.v y i) = u i := by
    rw [tr.val,prim i hi]
    exact read _ (inputs ▸ hi)
  have diff (g) (hg : g ∈ H) : g.a ≠ g.b :=
    h.diff (perm.mem_iff.mpr (List.mem_cons_of_mem _ hg))
  have ok (g) (hg : g ∈ n.G) (hn : ¬(g.conj = true ∧ g.reads p.dst)) : g.valid w := by
    apply Box.valid_of_diff (h.fit.run.sound _ hg) old hy
    intro hc
    have mem : g ∈ H := (List.mem_cons.mp (perm.mem_iff.mp hg)).resolve_left
      (fun e => by rw [e,hx] at hc;contradiction)
    exact tr.unchanged chain diff zero (base τ) new hu inp mem hc (fun e => hn ⟨hc,e⟩)
  have fixed := h.fixed face ha hb hp hx
  have even : w p.dst = false := by
    unfold w xorDir
    rw [show n.v τ.x0 p.dst = n.v y p.dst from fixed.eq (base τ) new,Bool.xor_self]
  have out : w n.o = false := (h.fit.run.result.diff old hy).symm.trans (by simp [answer])
  refine ⟨two,w,⟨read,out,fun _ e => h.fit.run.holds.diff old hy e,ok⟩,even,?_⟩
  intro g hg
  by_cases hn : g.conj = true ∧ g.reads p.dst
  · have mem := (List.mem_cons.mp (perm.mem_iff.mp hg)).resolve_left
      (fun e => by have := hn.1;rw [e,hx] at this;contradiction)
    have apart : Apart [p.dst] H := fun _ h' s t => diff _ h'
      ((List.mem_singleton.mp s).trans (List.mem_singleton.mp t).symm)
    have no := tr.no_fix chain apart zero (List.mem_append_left _ List.mem_cons_self)
      mem hn.2 List.mem_cons_self
    have op := Op.restrict (h.fit.run.sound _ hg) (fun x e => ((face.domain x).mp e).1)
    rcases hn.2 with ea | eb
    · rw [← ea] at op ⊢
      rw [even,Bool.false_xor]
      exact ((op.fixed_left fixed).resolve_left no).diff (base τ) new
    rw [← eb] at op ⊢
    rw [even,Bool.xor_false]
    exact ((op.swap.fixed_left fixed).resolve_left no).diff (base τ) new
  exact (ok _ hg hn).1

theorem branching (ha : p.a ∈ n.X) (hb : p.b ∈ n.X) (hp : p ∈ n.G) (hx : p.conj = false)
    (branch : 2 ≤ (refs n.G n.o).count p.dst) (hg : g ∈ n.G) (hr : g.reads p.dst) :
    g.conj = true ∧ ∃ w : Bits, (∀ i ∈ n.X, w i = true) ∧
      (∀ r ∈ n.G, w r.dst = xor (w r.a) (w r.b)) ∧ w p.dst = false ∧ w g.dst = true := by
  obtain ⟨two,w,part,even,prop⟩ := h.assign ha hb hp hx branch
  have bad : ¬g.valid w := by
    intro good
    have ex : ∃ t ∈ n.G, ¬t.valid w := by
      apply Classical.byContradiction
      intro none
      apply h.rigid
      apply LA.symmetry _ h.inst h.reads h.balanced (by rw [h.signs,h.dim];decide)
      exact ⟨w,⟨part.rows,fun t ht => Classical.byContradiction
        (fun e => none ⟨_,ht,e⟩)⟩,part.input,part.answer⟩
    obtain ⟨r,mem,err⟩ := ex
    obtain ⟨hc,rd⟩ := Classical.byContradiction fun e => err (part.valid _ mem e)
    have ne : g ≠ r := fun e => err (e ▸ good)
    have only := (readers_only hg hr mem rd ne (Nat.le_of_eq two)).2
    have hw : PartialLabels n w (· = r) := by
      refine ⟨part.input,part.answer,part.rows,fun t ht nt => ?_⟩
      by_cases qt : t.reads p.dst
      · rwa [(only _ ht qt).resolve_right nt]
      exact part.valid _ ht (fun e => qt e.2)
    obtain ⟨i,hi,ni⟩ := rd.other (h.diff mem)
    have one : w i = true := by
      cases e : w i with
      | true => rfl
      | false =>
        apply False.elim
        refine err ⟨prop _ mem,fun _ => ?_⟩
        rcases Box.inputs hi rd ni with ⟨l,r'⟩ | ⟨l,r'⟩ <;> simp [l,r',e,even]
    apply h.toEquality.one_defect h.balanced hw mem hc rd hi even one
    rw [prop _ mem]
    rcases Box.inputs hi rd ni with ⟨l,r'⟩ | ⟨l,r'⟩ <;> simp [l,r',one,even]
  have hc : g.conj = true := Classical.byContradiction fun e =>
    bad (part.valid _ hg fun t => e t.1)
  refine ⟨hc,w,part.input,prop,even,?_⟩
  cases e : w g.dst with
  | true => rfl
  | false =>
    apply False.elim
    refine bad ⟨prop _ hg,fun _ => ?_⟩
    have eq := bxor_false145 ((prop _ hg).symm.trans e)
    rcases hr with l | r
    · exact ⟨l ▸ even,eq ▸ (l ▸ even : w g.a = false)⟩
    exact ⟨eq.symm ▸ (r ▸ even : w g.b = false),r ▸ even⟩

theorem and_reader (ha : p.a ∈ n.X) (hb : p.b ∈ n.X) (hp : p ∈ n.G) (hx : p.conj = false)
    (hg : g ∈ n.G) (hr : g.reads p.dst) : g.conj = true := by
  by_cases branch : 2 ≤ (refs n.G n.o).count p.dst
  · exact (h.branching ha hb hp hx branch hg hr).1
  obtain ⟨t,ht,hc,rd⟩ := h.reader hp hx
  have := List.count_pos_iff.mpr (hr.ref hg n.o)
  rwa [(sole_of_count ht rd (o := n.o) (by omega)).only _ hg hr]

theorem private_pair (ha : p.a ∈ n.X) (hb : p.b ∈ n.X) (hp : p ∈ n.G) (hx : p.conj = false)
    (hu : q.a ∈ n.X) (hv : q.b ∈ n.X) (hq : q ∈ n.G)
    (hg : g ∈ n.G) (hr : g.reads p.dst) (ht : g.reads q.dst) (ne : p.dst ≠ q.dst) :
    Sole n.G n.o p.dst g := by
  apply sole_of_count hg hr
  have := List.count_pos_iff.mpr (hr.ref hg n.o)
  by_cases small : (refs n.G n.o).count p.dst = 1
  · exact small
  obtain ⟨_,w,input,prop,even,odd⟩ := h.branching ha hb hp hx (by omega) hg hr
  rw [prop _ hg] at odd
  have eq : w q.dst = false := by rw [prop _ hq,input _ hu,input _ hv];rfl
  rcases Box.inputs hr ht ne with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [l,r,even,eq] at odd

#print axioms private_pair

end FiveGates

end KnuthNet
