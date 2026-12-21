import KnuthConjecture.Network.TriangleHit
import KnuthConjecture.Network.Tidy

set_option autoImplicit false

/-! # A triangular list with one more sign than its rank -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {i j u p : Nat}

theorem exists_triple (hi : Inst37 σ) (ht : ¬TriangleFree σ) :
    ∃ u i j, Relates σ [u,i,j] := by
  apply Classical.byContradiction
  intro hn
  apply ht
  intro i hi' j hj u hu
  apply Classical.byContradiction
  intro he
  have hp : PairAt σ (input11 u) i j :=
    ⟨hi',hj,fun t hm => Classical.byContradiction fun e => he ⟨_,hm,e⟩⟩
  exact hn ⟨_,_,_,hp.relates hi hu⟩

theorem Relates.direct_one (h : Relates σ [u,i,j]) (hi : Inst37 σ)
    (hd : σ.Re.length = σ.Fp.length + 1) : Direct σ u i j := by
  have hu := h.real _ (by simp : u ∈ [u,i,j])
  have free := h.basis hi (List.perm_cons_erase hu) (by rw [List.length_erase_of_mem hu]; omega)
  apply free.direct ((List.mem_erase_of_ne (h.pair.primary_ne hi)).mpr h.pair.left)
    ((List.mem_erase_of_ne (h.pair.swap.primary_ne hi)).mpr h.pair.right) h
  exact fun _ hv hn he => (hn ((List.mem_erase_of_ne he).mpr hv)).elim

theorem Direct.side (h : Direct σ u i j) (hi : Inst37 σ)
    (hp : p ∈ σ.Fp) (ho : σ.dir p i = true) :
    ∃ b, cost11 σ (input11 i) p b ≤ 2 := by
  have hu := h.rel.real _ (by simp : u ∈ [u,i,j])
  have hm := (h.rel.pair.turn hu).swap
  have ex : ∃ x, σ.Dom x ∧ signBit σ x j = signBit σ x u := by
    by_cases he : signBit σ σ.x0 j = signBit σ σ.x0 u
    · exact ⟨_,base σ,he⟩
    obtain ⟨z,hz,_,hz',hr⟩ := h.left
    refine ⟨_,dom_translate (base σ) hz,?_⟩
    have hj := hr _ hm.left (hm.primary_ne hi) (h.rel.pair.swap.primary_ne hi)
    simpa [signBit,xorDir,hj,hz'] using Bool.eq_not_of_ne he
  obtain ⟨x,hx,he⟩ := ex
  exact ⟨x i,hm.light hi h.left h.rel.pair.left hp ho
    ((cut_dom11 (inst11_of_inst37 hi) (coordinateEvaluation_boolLinear _) hp ho _ x).mpr
      ⟨hx,rfl⟩) he⟩

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {i j u : Nat}

theorem Equality.direct_once (h : Equality σ n a) (hp : 18 ≤ phi11 σ) (hi : i ∈ n.X)
    (hj : j ∈ n.X) (hd : Direct σ u (a i) (a j)) :
    n.d i = 1 ∧ u ∉ n.X.map a := by
  obtain ⟨p,g⟩ := h.reads.primary h.inst h.opt h.basic hi
  obtain ⟨b,hb⟩ := hd.side h.inst g.pivot g.odd
  have e := h.light g hp hb
  refine ⟨e.once,?_⟩
  rintro hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  have pair := (hd.rel.pair.turn (hd.rel.real _ (by simp : a t ∈ [a t,a i,a j]))).swap
  have hj' := (List.mem_erase_of_ne (show j ≠ i from fun e =>
    pair.primary_ne h.inst (congrArg a e))).mpr hj
  have ht' := (List.mem_erase_of_ne (show t ≠ i from fun e =>
    pair.swap.primary_ne h.inst (congrArg a e))).mpr ht
  have sub := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _) g.pivot g.odd b
  obtain ⟨m,_,_,ho,hr,hx,_,_⟩ := e.program
  have hh := ho.inputs (nonconstant e.clean (by
    have hc := e.cost; unfold cost11 at hc; omega))
  rw [hr.val,hx] at hh
  have hs := same_of_col sub.inst (pair.equal g.pivot g.odd)
  have he := hh.unique _ hj' _ ht' (((h.reads _ hj).2.restrict sub.dom).trans
    (hs.trans ((h.reads _ ht).2.restrict sub.dom).symm))
  exact pair.ne g.pivot g.odd (congrArg a he)

theorem Equality.unique_triangle (h : Equality σ n a) (hp : 18 ≤ phi11 σ)
    (hd : σ.Re.length = σ.Fp.length + 1) (ht : ¬TriangleFree σ) :
    ∃ i ∈ n.X, ∃ j ∈ n.X, ∃ u, Direct σ u (a i) (a j) ∧ σ.Re.Perm (u :: n.X.map a) ∧
      n.d i = 1 ∧ n.d j = 1 := by
  obtain ⟨u,i,j,hr⟩ := exists_triple h.inst ht
  have ne : ¬(u ∈ n.X.map a ∧ i ∈ n.X.map a ∧ j ∈ n.X.map a) := by
    rintro ⟨hu,hi,hj⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact (h.direct_once hp hx hy (hr.direct_one h.inst hd)).2 hu
  obtain ⟨U,he⟩ := h.unread
  have hl := he.length_eq
  rw [List.length_append,List.length_map] at hl
  have := h.span.length
  have hn : U ≠ [] := by
    intro hnil
    rw [hnil,List.nil_append] at he
    exact ne ⟨he.mem_iff.mp (hr.real _ (by simp)),he.mem_iff.mp hr.pair.left,
      he.mem_iff.mp hr.pair.right⟩
  have := List.length_pos_iff.mpr hn
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (show U.length = 1 by omega)
  rw [hv,List.singleton_append] at he
  obtain ⟨k,l,rel⟩ : ∃ k l, Relates σ [v,k,l] := by
    by_cases e : u = v
    · subst v; exact ⟨_,_,hr⟩
    by_cases e' : i = v
    · subst v; exact ⟨_,_,hr.perm (List.Perm.swap _ _ _)⟩
    have ev : j = v := by
      apply Classical.byContradiction
      intro ee
      exact ne ⟨(List.mem_cons.mp (he.mem_iff.mp (hr.real _ (by simp)))).resolve_left e,
        (List.mem_cons.mp (he.mem_iff.mp hr.pair.left)).resolve_left e',
        (List.mem_cons.mp (he.mem_iff.mp hr.pair.right)).resolve_left ee⟩
    subst v
    exact ⟨_,_,hr.perm (List.perm_middle (l₁ := [u,i]) (l₂ := []))⟩
  have hk := (List.mem_cons.mp (he.mem_iff.mp rel.pair.left)).resolve_left
    (rel.pair.primary_ne h.inst)
  have hl' := (List.mem_cons.mp (he.mem_iff.mp rel.pair.right)).resolve_left
    (rel.pair.swap.primary_ne h.inst)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hl'
  have hg := rel.direct_one h.inst hd
  exact ⟨x,hx,y,hy,v,hg,he,(h.direct_once hp hx hy hg).1,(h.direct_once hp hy hx hg.swap).1⟩

#print axioms Equality.unique_triangle

open TableSearch

structure Unfolded (σ : State145) (n : Net) (a : Nat → Nat) (G : Program) (v : Values)
    (o : Nat) : Prop where
  active : Active σ.Dom (target σ) n.X G v o
  length : G.length = n.gates
  value : ∀ i ∈ n.X, Same σ.Dom (wire v i) (coord (a i))
  degree : ∀ i ∈ n.X, (refs G o).count i = n.d i
  original : ∀ g ∈ G, g.conj = true → g ∈ n.G

theorem Reads.unfolded (h : Reads σ n a) (opt : Opt σ.Dom (target σ) (Input σ) n)
    (basic : Basic n) (ht : ¬Fixed σ.Dom (target σ)) (he : n.surplus ≤ 3) :
    ∃ G v o, Unfolded σ n a G v o := by
  obtain ⟨m,hm,hx,hy,hr,hp,hv,hd,hg⟩ := opt.run.expose_and basic.normal
    (opt.no_pair ht basic.normal) (by
      have := opt.run.beta basic; unfold Net.surplus at he; omega)
  have ho : Opt σ.Dom (target σ) (Input σ) m := by
    refine ⟨hm,⟨?_⟩,fun t ht hs => Nat.le_trans (Nat.le_of_eq hp) (opt.low t ht hs)⟩
    intro i hi
    rw [hx] at hi
    change ∃ t, Input σ t ∧ Same σ.Dom (m.port i) t
    rw [hv i hi]
    exact opt.src.input i hi
  have hc : Chain n.X m.G m.o := by simpa [Net.U,hx,hy] using hm.chain
  refine ⟨m.G,m.v,m.o,⟨hc,hm.sound,hm.result,ho.live,?_,opt.run.lin.inputs,ho.different ht⟩,
    ?_,?_,?_,fun _ e hc => (hg.mem hc).mp e⟩
  · intro i hi
    have hu := ho.used i (hx.symm ▸ hi)
    simpa [Net.L,hr,Net.P,mem_ports,Net.U,hx,hy,hi] using hu
  · simpa [Net.price, Net.gates, hr, hx] using hp
  · intro i hi
    change Same σ.Dom (m.port i) _
    rw [hv _ hi]
    exact (h _ hi).2
  intro i hi
  rw [← hd i hi,m.degree (List.mem_append_left _ (hx.symm ▸ hi)),hr]
  simp

theorem Equality.unfolded (h : Equality σ n a) (he : n.surplus ≤ 3) :
    ∃ G v o, Unfolded σ n a G v o :=
  h.reads.unfolded h.opt h.basic (nonconstant h.inst (by have := h.large; omega)) he

structure Mounted (σ : State145) (n : Net) (a : Nat → Nat) (u i j : Nat) : Prop where
  left : i ∈ n.X
  right : j ∈ n.X
  direct : Direct σ u (a i) (a j)
  unread : u ∉ n.X.map a
  first : n.d i = 1
  second : n.d j = 1
  shared : ∃ g ∈ n.G, g.conj = true ∧ g.reads i ∧ g.reads j

theorem Mounted.hit (h : Mounted σ n a u i j) : HitTriangle σ n a := by
  obtain ⟨g,hg,hc,hi,hj⟩ := h.shared
  exact ⟨i,h.left,j,h.right,u,h.direct,h.unread,⟨g,hg,hc,hi⟩,⟨g,hg,hc,hj⟩⟩

theorem Unfolded.and_pair_of_span {G : Program} {v : Values} {o : Nat}
    (r : Unfolded σ n a G v o) (inst : Inst37 σ) (reads : Reads σ n a)
    (span : Spans σ n a) (hd : n.X.length = σ.Fp.length)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hl : 3 ≤ n.X.length)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hp : Siblings G o i j) :
    ∃ g ∈ n.G, g.conj = true ∧ g.reads i ∧ g.reads j := by
  obtain ⟨g,hg,he,hs,hs'⟩ := hp.sole
  suffices hc : g.conj = true from
    ⟨g,r.original _ hg hc,hc,he.imp And.left And.left,he.symm.imp And.right And.right⟩
  suffices g.conj ≠ false by simpa using this
  intro hc
  obtain ⟨k,hm,ki,kj⟩ := third_name r.active.nd hl i j
  let w (t) := decide (t = i ∨ t = j)
  apply span.rigid inst reads hd hk (w := w) _ hm hi (by simp [w,ki,kj]) (by simp [w])
  intro x hx y hy hdif
  have ch (t) (ht : t ∈ n.X) : xor (v x t) (v y t) = w t :=
    ((r.value _ ht).diff hx hy).trans (hdif _ ht)
  apply r.active.result.agree hx hy
  apply Classical.byContradiction
  intro hn
  apply hs.change hs' r.active.chain r.active.sound hx hy (fun t ht hne => ?_) hn
  · have op : Op σ.Dom false (wire v i) (wire v j) (wire v g.dst) := by
      have hh := r.active.sound g hg
      unfold Box.ok at hh
      rw [hc] at hh
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hh
      exact hh.swap
    apply (show Same σ.Dom _ (fun x => xor (v x i) (v x j)) from op).agree hx hy
    apply bxor_false145
    rw [xor_exchange, ch _ hi,ch _ hj]
    simp [w]
  exact of_decide_eq_true ((ch t ht).symm.trans (bne_iff_ne.mpr hne))

theorem Unfolded.and_pair {G : Program} {v : Values} {o : Nat}
    (r : Unfolded σ n a G v o) (h : Equality σ n a) (hd : n.X.length = σ.Fp.length)
    (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) (hl : 3 ≤ n.X.length)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (hp : Siblings G o i j) :
    ∃ g ∈ n.G, g.conj = true ∧ g.reads i ∧ g.reads j :=
  r.and_pair_of_span h.inst h.reads h.span hd hk hl hi hj hp

#print axioms Unfolded.and_pair

theorem hitStep_of_basic (hi : Inst37 σ) (ih : Below Lower σ)
    (step : 18 ≤ phi11 σ → σ.Re.length + 4 ≤ 2 * σ.Fp.length → ¬TriangleFree σ →
      ∀ n a, Equality σ n a → HitTriangle σ n a) : HitStep σ := by
  intro hp hk ht n a ho ha he
  obtain ⟨t,hop,hb,hv,hx,hw,hg,_⟩ := ho.tidy (nonconstant hi (by omega))
  have read : Reads σ t a := by
    intro i hi
    rw [hx] at hi
    unfold Net.port
    rw [hw]
    exact ha _ hi
  have hh := step hp hk ht t a
    ⟨hi,by omega,by omega,hop,hb,read,ih,ih.fullRank⟩
  simpa only [HitTriangle,AndInput,hg,hx] using hh

#print axioms hitStep_of_basic

end KnuthNet
