import KnuthConjecture.Network.CloseCut

set_option autoImplicit false

/-! # Excluding external AND positions of a private comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {r : Row} {q i j p : Nat} {b : Bool}
    {f : Wiring} {g B : Box} {u w c e : Nat} {s : Sig} {l : Net} {s₁ : Row} {α : Int}
    {η : State145}

structure Corner (σ η : State145) (n k : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (g : Box) (e : Nat) (s : Row) (B : Box) (b : Bool) : Prop
    extends ClosePair σ n a q i j r p g e s where
  andI : AndInput n i
  cut : IsolatedCut σ η (a i) b
  signs : ∀ l ∈ η.Re, η.sign l = σ.sign l
  sign : BlockingSign σ (a i) b
  smallEq : Obstructed η k a
  inputs : k.X = omitNames [i] n.X
  vals : k.v = n.v
  gate : B ∈ k.G
  conj : B.conj = true
  bj : B.reads j
  be : B.reads e
  dest : B.dst = g.dst
  partner : (e ∈ k.X ∧ k.d e = 1) ∨ (∃ s', PrivateEnd k e s' ∧ (s'.length = 3 → s' = s))

theorem ClosePair.corner (h : ClosePair σ n a q i j r p g e s₁) (andI : AndInput n i) :
    ∃ η k B b, Corner σ η n k a q i j r p g e s₁ B b := by
  obtain ⟨η,A,u,b,rep⟩ := h.repeated_leaf andI
  obtain ⟨m,l,f,pr⟩ := rep.project
  obtain ⟨B,hb,hc,bj,be,bd,once,eu⟩ := h.retained rep pr.trace
  have pm := (h.erased_row rep pr.trace).1
  obtain ⟨k,opt,basic,pk,vk,_,gl⟩ := pr.opt.tidy_track
    (nonconstant rep.cut.clean (by have := h.big;have := rep.cut.price;omega)) pr.trace.run.holds
  have hx := gl.inputs.trans pr.trace.inputs
  have hv := vk.trans pr.trace.val
  have hk : B ∈ k.G := gl.gates.symm ▸ hb
  have hj : j ∈ k.X := by rw [hx];exact mem_omit.mpr ⟨h.right,by simp [Ne.symm h.ne]⟩
  have heq : Equality η k a := by
    have price : k.price = l.price := Nat.le_antisymm (opt.low _ pr.eq.opt.run pr.eq.opt.src)
      (pr.eq.opt.low _ opt.run opt.src)
    refine ⟨rep.cut.clean,pr.eq.large,by rw [price];exact pr.eq.price,opt,basic,?_,
      pr.eq.lowerIH,pr.eq.rankIH⟩
    intro w hw
    rw [Net.port,hv,← pr.value]
    exact pr.eq.reads _ (pr.inputs.symm ▸ gl.inputs ▸ hw)
  have no : ¬LA k := by
    rintro ⟨z,labels,flip,_⟩
    have zero := (labels.gates _ hk).2 hc
    have same := flip _ hj
    rcases bj with e|e <;> rw [e] at same
    · exact Bool.false_ne_true (zero.1.symm.trans same)
    exact Bool.false_ne_true (zero.2.symm.trans same)
  have small := heq.obstructed (h.below.earlier (Nat.le_of_eq rep.cut.rank))
    (rep.balanced_after h.pack) no
  refine ⟨_,_,_,_,h,andI,rep.cut,?_,rep.sign,small,hx,hv,hk,hc,bj,be,bd,?_⟩
  · intro l hl
    rw [rep.chart] at hl ⊢
    exact primary_sign h.inst h.free rep.prim.real rep.prim.odd b hl
  have eku : e ∈ k.U := by
    have hm := opt.run.chain.cover _ (be.refs hk k.o)
    apply (List.mem_append.mp hm).resolve_right
    intro hi
    rw [gl.gates] at hi
    exact pr.trace.run.chain.sep eu hi
  have cnt : k.R.flatten.count e = (n.R.erase r).flatten.count e :=
    (gl.count _ eku).trans (pm.flatten.count_eq e)
  have ek : (refs k.G k.o).count e = 1 := by rw [gl.gates,gl.out,once]
  rcases h.mate with ⟨_,ex,de⟩|⟨pe,_⟩
  · left
    refine ⟨by rw [hx];exact mem_omit.mpr ⟨ex,by simp [Ne.symm h.ie]⟩,?_⟩
    have off := (Net.private_reader ex de h.first.gate h.other).1
    have off' : e ∉ (n.R.erase r).flatten := by
      intro he
      obtain ⟨s,hs,hh⟩ := List.mem_flatten.mp he
      exact off (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,hh⟩)
    rw [k.degree eku,cnt,List.count_eq_zero.mpr off',ek]
  right
  have ey := (List.mem_append.mp eku).resolve_left (fun ex =>
    h.fit.run.lin.out pe.aux (mem_omit.mp (hx ▸ ex)).1)
  have eq := pe.single
  rw [(List.perm_cons_erase h.exit.row).flatten.count_eq,List.flatten_cons,List.count_append,
    List.count_eq_zero.mpr h.off,Nat.zero_add,← cnt] at eq
  obtain ⟨s,hs,he⟩ := List.mem_flatten.mp (List.count_pos_iff.mp (by omega : 0 < k.R.flatten.count e))
  refine ⟨s,⟨ey,hs,he,eq,by rw [Net.P,count_ports eku,ek]⟩,?_⟩
  intro len
  exact pe.only (List.mem_of_mem_erase (pm.mem_iff.mp (gl.short _ hs len))) he

/-! ## Opposite activations cannot distinguish the two signs of a quartet -/

theorem GateSlice.separate (h : GateSlice σ τ n m l k a q g p b f)
    (hm : Mounted τ k a u i j)
    (four : IndependentFour σ u (a i) (a j) (a q))
    (shut : Fixed (fun x => σ.Dom x ∧ signBit σ x u = signBit σ x (a q)) (n.port g.dst)) :
    False := by
  obtain ⟨z,hz,sens⟩ := four.sensitive h.inst h.long
  obtain ⟨x,hx,xi,xj,xq,rx⟩ := four.choose h.inst hz false true false
  obtain ⟨y,hy,yi,yj,yq,ry⟩ := four.choose h.inst hz false true true
  have eq : target σ x = target σ y := by
    apply h.run.agree hx hy
    intro w hw
    rw [h.val]
    by_cases ne : w = g.dst
    · subst w
      exact shut.eq ⟨hx,by rw [four.fourth_eq hx,xi,xj,xq];rfl⟩
        ⟨hy,by rw [four.fourth_eq hy,yi,yj,yq];rfl⟩
    have mem := h.member hw ne
    have old := (h.old mem).1
    have real := h.read_real (List.mem_map_of_mem old)
    have wu : a w ≠ u := fun e => hm.unread (List.mem_map.mpr ⟨_,mem,e⟩)
    have wq : a w ≠ a q := fun e => h.face.outside
      (real_of_mem h.eq.inst (h.eq.reads _ mem).1) e
    apply (h.reads _ old).2.agree hx hy
    by_cases wi : a w = a i
    · exact (signBit_eq σ _).mp (by rw [wi,xi,yi])
    by_cases wj : a w = a j
    · exact (signBit_eq σ _).mp (by rw [wj,xj,yj])
    have hn : a w ∉ [u,a i,a j,a q] := by simp [wu,wi,wj,wq]
    exact (rx _ real hn).trans (ry _ real hn).symm
  have := sens _ _ hx hy rx ry eq
  simp [sides,major,xi,xj,xq,yi,yj,yq] at this

namespace Corner
variable (h : Corner σ η n k a q i j r p g e s₁ B b)
include h

theorem kept {w} (hw : w ∈ n.X) (ne : w ≠ i) : w ∈ k.X := by
  rw [h.inputs]
  exact mem_omit.mpr ⟨hw,by simp [ne]⟩

theorem jx : j ∈ k.X := h.kept h.right h.ne.symm

theorem real' {w} (hw : w ∈ k.X) : a w ∈ η.Re :=
  h.smallEq.read_real (List.mem_map_of_mem hw)

theorem agree {w} (hw : w ∈ k.X) (x : Bits) : signBit η x (a w) = signBit σ x (a w) := by
  simp only [signBit,xorDir,h.signs _ (h.real' hw)]

theorem blocked_j :
    Fixed (fun x => η.Dom x ∧ signBit η x (a j) = !b) (k.port B.dst) := by
  rw [Net.port,h.vals,h.dest]
  apply h.shut.restrict
  rintro x ⟨hx,eq⟩
  obtain ⟨hx,hi⟩ := (h.cut.cut x).mp hx
  rw [h.agree h.jx] at eq
  exact ⟨hx,by rw [hi,eq];simp⟩

theorem block : ∃ ρ u d, AtAnd η ρ k a j B u d := h.smallEq.block h.jx h.gate h.conj h.bj

theorem primary (he : e ∈ k.X) (de : k.d e = 1) : False := by
  have old := (mem_omit.mp (h.inputs ▸ he)).1
  obtain ⟨c,sc,bl⟩ := h.primary_block old h.first.gate h.first.conj h.other
    (.inr ⟨_,h.arg,h.apart,.inr (.inl ⟨_,h.exit⟩)⟩)
  have shut : Fixed (fun x => η.Dom x ∧ signBit η x (a e) = b) (k.port B.dst) := by
    rw [Net.port,h.vals,h.dest]
    apply bl.restrict
    rintro x ⟨hx,eq⟩
    exact ⟨((h.cut.cut _).mp hx).1,(h.agree he x).symm.trans (eq.trans (h.sign.unique sc))⟩
  obtain ⟨ρ,s,d,hb⟩ := h.block
  have one : k.d j = 1 := by
    apply hb.degree.resolve_right
    intro hd
    obtain ⟨_,_,_,hr⟩ := hb.repeat hd
    have := hr.partner he h.je.symm h.be
    omega
  obtain ⟨_,_,_,_,join⟩ := hb.join_face one he h.je.symm h.be de
  obtain ⟨_,_,v,l₁,l₂,hm⟩ := hb.mounted join.eq
  obtain rfl := (join.pair hm).1.symm
  have four := join.participants hm
  obtain ⟨z,hz,zi,zj,zq,_⟩ := four.choose h.smallEq.inst (base η) false false (!b)
  have ze : signBit η z (a e) = b := by rw [four.fourth_eq hz,zi,zj,zq];cases b <;> rfl
  apply join.gateSlice.separate hm four
  apply Fixed.of_eq
  have same (x) (hx : η.Dom x) (eq : signBit η x (a e) = signBit η x (a j)) :
      k.port B.dst x = k.port B.dst z := by
    by_cases eb : signBit η x (a j) = b
    · exact shut.eq ⟨hx,eq.trans eb⟩ ⟨hz,ze⟩
    exact h.blocked_j.eq ⟨hx,Bool.eq_not_of_ne eb⟩ ⟨hz,zq⟩
  exact fun x hx y hy => (same _ hx.1 hx.2).trans (same _ hy.1 hy.2).symm

end Corner

/-! ## Exact removal of the private operand in a balanced equality -/

theorem AtAnd.end_price (h : AtAnd σ τ n a q g p b) (pe : PrivateEnd n e r)
    (ge : g.reads e) :
    r.length = 3 ∧ n.d q = 1 := by
  let k := n.openAt g
  let m := {k with Y := k.Y.erase e,R := k.R.erase r}
  have qx := h.prim.input
  have qu : q ∈ n.U := List.mem_append_left _ qx
  have eu : e ∈ n.U := List.mem_append_right _ pe.aux
  have ne := h.fit.run.lin.sep qx pe.aux
  have fg : FirstAnd n g := by
    rcases Box.inputs h.arg ge ne with ⟨a,b⟩|⟨a,b⟩ <;> exact
      ⟨h.gate,h.conj,by rw [a];assumption,by rw [b];assumption⟩
  have hk := h.fit.run.openAt h.gate
  have off : e ∉ refs k.G k.o := gone_ref h.gate ge
    (show PrivateWire n e from .inl ⟨_,pe⟩).once
  have hm : Runs σ.Dom (target σ) m := hk.drop_row pe.aux pe.row pe.outside
    (fun he => off (mem_ports.mp he).1)
  have fee : m.price + r.length = n.price + 2 := by
    have hp : k.price = n.price := Net.open_price h.gate
    have pr := List.perm_cons_erase pe.row
    have e := pr.flatten.length_eq
    have l := pr.length_eq
    have eq := hm.price
    have eq' : k.price + 2 * n.R.length = k.X.length + n.R.flatten.length + k.G.length := hk.price
    change m.price + 2 * (n.R.erase r).length =
      k.X.length + (n.R.erase r).flatten.length + k.G.length at eq
    rw [List.flatten_cons,List.length_append] at e
    rw [List.length_cons] at l
    omega
  have fresh : g.dst ∉ n.U := fun he => h.fit.run.chain.sep he (mem_ids.mpr ⟨_,h.gate,rfl⟩)
  have nq : g.dst ≠ q := fun e => fresh (e.symm ▸ qu)
  have run := (hm.restrict h.face.sub.dom).target (sub_target h.fit.inst h.face.sub)
  have high := h.big
  have hp := h.slice.price
  have width (s) (hs : s ∈ m.R) : 2 ≤ (omitNames [g.dst,q] s).length := by
    have old := List.mem_of_mem_erase (show s ∈ n.R.erase r from hs)
    have eq : omitNames [g.dst,q] s = omitNames [q] s := by
      apply List.filter_congr
      intro i hi
      have ne : i ≠ g.dst := fun e => fresh
        (h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,old,e ▸ hi⟩))
      simp [ne]
    rw [eq]
    exact (single_width h.basic q _ old).1
  obtain ⟨l,f,tr⟩ := run.trace_inputs (fg.live h.fit.run h.basic.live)
    (nonconstant h.slice.clean (by omega)) (M := [g.dst,q])
    (by change [g.dst,q] ⊆ g.dst::n.X;simp [List.cons_subset,qx]) (by simp [nq])
    (by
      have fix : Fixed τ.Dom (n.port q) := by rw [h.chart];exact h.prim.fixed b
      intro i hi; simp at hi
      rcases hi with rfl|rfl
      · exact h.fixed
      exact fix) width
  have read : Reads τ l a := by
    intro i hi
    obtain ⟨hx,hn⟩ := mem_omit.mp (tr.inputs ▸ hi)
    have old : i ∈ n.X := (List.mem_cons.mp hx).resolve_left (fun e => hn (by simp [e]))
    refine ⟨h.slice.clean.normal.realSub _ ((h.slice.real _).mpr ⟨h.read_real (List.mem_map_of_mem old),
      fun e => hn (by simp [h.reads.injective h.opt h.varies old qx e])⟩),?_⟩
    rw [Net.port,tr.val]
    exact (h.reads _ old).2.restrict h.face.sub.dom
  have := h.due h.slice (read.fit h.face.sub.inst tr.run)
  have hh := tr.price
  simp at hh
  have := h.price
  have dg : 0 < m.d g.dst := by
    rw [m.degree (i := g.dst) (List.mem_append_left _ List.mem_cons_self)]
    apply Nat.add_pos_right
    apply List.count_pos_iff.mpr
    have hr := List.count_pos_iff.mpr (h.basic.live _ h.gate)
    rw [(refs_perm (List.perm_cons_erase h.gate) _).count_eq,refs,List.count_cons,List.count_cons,
      ite_eq_right (by simp [show g.b ≠ g.dst from fun e => fresh (e ▸ fg.right)]),
      ite_eq_right (by simp [show g.a ≠ g.dst from fun e => fresh (e ▸ fg.left)])] at hr
    exact List.count_pos_iff.mp (by change 0 < (refs (n.G.erase g) n.o).count g.dst;omega)
  have := h.basic.normal.wide _ pe.row
  have len : r.length = 3 := by omega
  have qr : q ∉ r := fun he => by
    have := h.opt.private_width pe.aux pe.single pe.port h.gate h.arg ge ne pe.row pe.mem he
    omega
  have eq : n.d q = m.d q + 1 := by
    have hq : q ∈ m.U := List.mem_append_left _ (List.mem_cons_of_mem _ qx)
    rw [n.degree qu,m.degree hq,(List.perm_cons_erase pe.row).flatten.count_eq,
      List.flatten_cons,List.count_append,List.count_eq_zero.mpr qr,
      (refs_perm (List.perm_cons_erase h.gate) _).count_eq,refs]
    change 0 + _ + (g.a::g.b::refs (n.G.erase g) n.o).count q =
      (n.R.erase r).flatten.count q + (refs (n.G.erase g) n.o).count q + 1
    rcases Box.inputs h.arg ge ne with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,Ne.symm ne,Nat.add_assoc]
  exact ⟨len,by omega⟩

/-! ## A surviving auxiliary must compare two other primaries -/

theorem ClosePair.mate_pair (h : ClosePair σ n a q i j r p g e s₁)
    (pe : PrivateEnd n e s₁) (sm : SmallSaving n e) (len : s₁.length = 3) :
    (∃ x y p', ClosePair σ n a e x y s₁ p' g q r) ∨
    (∃ I J, CycleEdges σ n a e I J ∧ i ∈ places n.X I ∧ j ∈ places n.X I) := by
  obtain ⟨x,y,perm,⟨hx,hy⟩|⟨hx,hy⟩⟩ := pe.two h.toMainCase h.pack sm len
  · exact .inl ⟨x,y,h.close_pair h.pack h.max h.first h.other h.arg h.apart.symm pe
      (.inr ⟨h.exit,h.small⟩) hx hy perm⟩
  obtain ⟨I,J,rows⟩ := h.fit.run.support pe.aux
  have edges := pe.cycle_edges h.toMainCase h.pack sm hx hy perm rows
  have size : r.length = 3 := h.row.length_eq
  obtain ⟨w,hw,u,hu,shape⟩ := edges.pair_exit h.max h.first h.other h.arg
    h.apart.symm h.exit (by omega) (fun _ => size) (.inr (.inl h.small))
  have leaf {t} (ht : t ∈ r) (tx : t ∈ n.X) : t ∈ places n.X I := by
    have := shape.mem_iff.mp ht
    simp [h.fit.run.lin.sep tx h.exit.aux] at this
    rcases this with rfl|rfl <;> assumption
  exact .inr ⟨I,J,edges,leaf h.ir h.left,leaf h.jr h.right⟩

namespace Corner
variable (h : Corner σ η n k a q i j r p g e s₁ B b)
include h

theorem control (s₂ : Row) (len : s₂.length = 3)
    (eq : s₂ = s₁) : ∃ w c, w ∈ k.X ∧ c ∈ k.X ∧ w ≠ j ∧ c ≠ j ∧
      Same η.Dom (k.port e) (xor11 (a w) (a c)) ∧
      Fixed (fun x => η.Dom x ∧ signBit η x (a w) ≠ signBit η x (a c)) (k.port B.dst) := by
  subst s₂
  rcases h.mate with ⟨he,_⟩|⟨old,sm⟩
  · simp [he] at len
  rcases h.mate_pair old sm len with ⟨w,c,_,pair⟩ | ⟨I,J,edges,hi,_⟩
  · have wx := h.kept pair.left (fun e => h.disjoint (e ▸ pair.ir))
    have cx := h.kept pair.right (fun e => h.disjoint (e ▸ pair.jr))
    refine ⟨w,c,wx,cx,fun e => h.reverse.disjoint (e ▸ pair.ir),
      fun e => h.reverse.disjoint (e ▸ pair.jr),?_,?_⟩
    · rw [Net.port,h.vals]
      exact pair.value.restrict fun _ hx => ((h.cut.cut _).mp hx).1
    rw [Net.port,h.vals,h.dest]
    apply pair.shut.restrict
    rintro x ⟨hx,ne⟩
    rw [h.agree wx,h.agree cx] at ne
    exact ⟨((h.cut.cut _).mp hx).1,ne⟩
  obtain ⟨_,_,_,_,rep⟩ := h.repeated_leaf h.andI
  apply (h.outside_leaf rep).elim
  have perm := edges.rows.without_end h.exit h.apart
  have sub := List.Perm.cons_inv ((List.perm_cons_erase h.exit.row).symm.trans perm)
  exact sub.flatten.mem_iff.mpr (by rw [List.flatten_append]; exact List.mem_append_left _ (places.mem.mp hi).1)

end Corner

/-! ## Excluding external AND positions of a private binary comparison -/

theorem GateSlice.touched (h : GateSlice σ τ n m l k a q g p b f)
    (tail : SoloTail σ n m a q g) (hq : g ∈ n.G) (gq : g.reads q) (ge : g.reads e) (ne : q ≠ e)
    (wx : w ∈ n.X) (cx : c ∈ n.X) (nw : w ≠ q) (nc : c ≠ q)
    (ctrl : Same σ.Dom (n.port e) (xor11 (a w) (a c)))
    (hm : Mounted τ k a u i j) : a j = a w ∨ a j = a c := by
  obtain ⟨_,_,_,_,_,x,y,hx,hy,diff,rest⟩ := h.pair hm
  apply Classical.byContradiction
  intro no
  apply diff
  have real {l} (hl : l ∈ n.X) := h.read_real (List.mem_map_of_mem hl)
  have old {t} (ht : t ∈ n.X) (nt : t ≠ q) (ne : a j ≠ a t) : x (a t) = y (a t) := by
    have mem : t ∈ k.X := by
      apply h.member
      · rw [tail.inputs];exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne nt).mpr ht)
      exact fun he => h.fit.run.chain.sep (List.mem_append_left _ ht) (mem_ids.mpr ⟨_,hq,he.symm⟩)
    exact rest _ (real ht) (fun e => hm.unread (List.mem_map.mpr ⟨_,mem,e⟩)) ne.symm
  have eq : n.v x e = n.v y e := ctrl.agree hx hy (by
    simp [xor11,old wx nw (not_or.mp no).1,old cx nc (not_or.mp no).2])
  have same : n.v x q = n.v y q := (h.reads _ h.prim.input).2.agree hx hy
    (rest _ h.prim.real (h.face.outside (hm.direct.rel.real _ List.mem_cons_self)).symm
      (h.face.outside hm.direct.rel.pair.right).symm)
  obtain ⟨_,hf⟩ := Box.table (h.fit.run.sound _ hq)
  apply hf.agree hx hy
  rcases Box.inputs gq ge ne with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,eq,same]

theorem AtAnd.no_equal_control (h : AtAnd σ τ n a q g p b)
    (tail : SoloTail σ n m a q g) (ge : g.reads e) (ne : q ≠ e)
    (wx : w ∈ n.X) (cx : c ∈ n.X) (nw : w ≠ q) (nc : c ≠ q)
    (ctrl : Same σ.Dom (n.port e) (xor11 (a w) (a c)))
    (shut : Fixed (fun x => σ.Dom x ∧ signBit σ x (a w) ≠ signBit σ x (a c)) (n.port g.dst)) :
    False := by
  obtain ⟨_,k,f,sl⟩ := tail.slice (.inr h.toObstructed) h.prim
    (show Fixed (cut11 σ (input11 (a q)) p b).Dom (n.port g.dst) from h.chart ▸ h.fixed)
  obtain rfl := h.chart
  obtain ⟨ha,ports,u,i,j,hm⟩ := h.mounted sl.eq
  have both {u i j} (ht : Mounted (cut11 σ (input11 (a q)) p b) k a u i j) :
      (a i = a w ∧ a j = a c) ∨ (a j = a w ∧ a i = a c) := by
    have hit := sl.touched tail h.gate h.arg ge ne wx cx nw nc ctrl ht
    have hit' := sl.touched tail h.gate h.arg ge ne wx cx nw nc ctrl ht.swap
    have := ht.direct.mobile.distinct.2.2
    grind
  have lone (t) (ht : t ∈ (cut11 σ (input11 (a q)) p b).Re) (hn : t ∉ [u,a i,a j]) :
      Isolated (cut11 σ (input11 (a q)) p b) t := by
    apply Classical.byContradiction
    intro no
    obtain ⟨v,x,y,hm',mt⟩ := ports _ ht no
    have meet : a x ∈ [u,a i,a j] := by
      have := both hm
      have := both hm'
      simp only [List.mem_cons,List.mem_nil_iff,or_false];grind
    obtain ⟨mv,my,_⟩ := hm.direct.group sl.eq.inst meet hm'.direct.turn.rel
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at *
    grind
  have four := h.four ha hm.direct lone
  apply sl.separate hm four
  apply shut.restrict
  rintro x ⟨hx,ex⟩
  have he := four.negative x hx
  rw [ex] at he
  refine ⟨hx,?_⟩
  intro eq
  have same : signBit σ x (a i) = signBit σ x (a j) := by
    rcases both hm with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r,eq]
  simp [same] at he

theorem ClosePair.no_and (h : ClosePair σ n a q i j r p g e s₁) : ¬AndInput n i := by
  intro ha
  obtain ⟨η,k,B,b,hc⟩ := h.corner ha
  rcases hc.partner with ⟨he,hd⟩|⟨s₂,pe,eq⟩
  · exact hc.primary he hd
  obtain ⟨ρ,u,d,hb⟩ := hc.block
  obtain ⟨len,one⟩ := hb.end_price pe hc.be
  obtain ⟨w,c,wx,cx,nw,nc,ctrl,shut⟩ := hc.control s₂ len (eq len)
  obtain ⟨_,tail⟩ := hb.solo_tail hc.jx one hc.gate hc.bj hc.be (.inl ⟨_,pe⟩)
  exact hb.no_equal_control tail hc.be h.je wx cx nw nc ctrl shut

#print axioms ClosePair.no_and

end KnuthNet
