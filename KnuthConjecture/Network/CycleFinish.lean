import KnuthConjecture.Network.CycleLabels

set_option autoImplicit false

/-! # Recovering the lost leaf after contraction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m : Net} {v : Values} {X Y P Q T Z : List Nat}
    {R S I J : Rows} {r : Row} {q i j p : Nat} {t : Sig} {b : Bool} {d : Nat → Nat} {f : Wiring}
    {g : Box} {e : Nat} {W : List Nat} {D : Domain} {U V : List Nat} {α F : Int} {K : Rows}

def SharesRow (I : Rows) (i j : Nat) := ∃ r ∈ I, i ∈ r ∧ j ∈ r

structure Contracted (D : Domain) (v : Values) (X Y : List Nat) (I J : Rows)
    (P U Z : List Nat) (q i : Nat) (K : Rows) : Prop where
  lin : Lin X (Y.erase i) (K ++ J) P
  holds : Holds D v (K ++ J)
  price : cost X (Y.erase i) (K ++ J) P ≤ cost X Y (I ++ J) P
  minor : Minor (Y.erase i) K J (U.erase i) Z
  iso : Isolates (Y.erase i) K q
  bound : boundary Z K = boundary Z I
  labels : (places X K).Perm (places X I)
  count : ∀ l, l ≠ i → ((K ++ J).flatten ++ P).count l = ((I ++ J).flatten ++ P).count l
  share : ∀ x ∈ X, ∀ y ∈ X, SharesRow I i x → SharesRow I i y → SharesRow K x y

theorem Lin.contract_block (h : Lin X Y (I ++ J) P) (hv : Holds D v (I ++ J))
    (hm : Minor Y I J U Z) (hs : Isolates Y I q) (hi : i ∈ U)
    (hn : ∀ r ∈ I, r.Nodup) (two : I.flatten.count i = 2)
    (all : ((I ++ J).flatten ++ P).count i = 2) :
    ∃ K, Contracted D v X Y I J P U Z q i K := by
  obtain ⟨r,s,S,L,M,hp,hl,hr,il,im,is⟩ := places_two two hn
  let K := (L ++ M) :: S
  have iy := hm.1.mem_iff.mpr (List.mem_append_left _ hi)
  have ix := h.out iy
  have iz : i ∉ Z := fun he =>
    (List.nodup_append.mp (hm.1.nodup_iff.mp h.square.cols)).2.2 i hi i he rfl
  have pre := ((Simplifies.refl h hv).perm (hp.append_right J)).row hl
  have post := ((pre.perm (List.Perm.swap _ _ _)).row hr).perm (List.Perm.swap _ _ _)
  rw [List.count_append,List.flatten_append,List.count_append,two] at all
  have off : i ∉ (S ++ J).flatten := by
    rw [List.flatten_append,List.mem_append]
    exact not_or.mpr ⟨is,List.count_eq_zero.mp (by omega)⟩
  obtain ⟨lin,fee⟩ := post.lin.glue iy il im off (List.count_eq_zero.mp (by omega))
  have flat : I.flatten.Perm (i::i::K.flatten) := by
    have hh := hp.flatten
    rw [List.flatten_cons,List.flatten_cons] at hh
    refine hh.trans ((hl.append (hr.append_right S.flatten)).trans ?_)
    simp only [K,List.flatten_cons,List.cons_append,List.append_assoc]
    exact List.perm_middle.cons _
  have mem (j) (ne : j ≠ i) : j ∈ K.flatten ↔ j ∈ I.flatten := by
    rw [flat.mem_iff];simp [ne]
  have sub (j) (hj : j ∈ U.erase i) : j ∈ K.flatten := by
    obtain ⟨ne,he⟩ := (List.nodup_append.mp (hm.1.nodup_iff.mp h.square.cols)).1.mem_erase_iff.mp hj
    exact (mem _ ne).mpr (hm.2.2.1 _ he)
  have merge (x) (hx : x ∈ X) (sh : SharesRow I i x) : x ∈ L ++ M := by
    obtain ⟨t,ht,ti,tx⟩ := sh
    rcases List.mem_cons.mp (hp.mem_iff.mp ht) with rfl|ht
    · exact List.mem_append_left _ ((List.mem_cons.mp (hl.mem_iff.mp tx)).resolve_left (h.sep hx iy))
    rcases List.mem_cons.mp ht with rfl|ht
    · exact List.mem_append_right _ ((List.mem_cons.mp (hr.mem_iff.mp tx)).resolve_left (h.sep hx iy))
    exact (is (List.mem_flatten.mpr ⟨_,ht,ti⟩)).elim
  refine ⟨K,lin,post.holds.glue,Nat.le_trans fee post.cost_le,
    ⟨?_,?_,sub,hm.2.2.2⟩,?_,?_,?_,?_,fun x hx y hy sx sy =>
      ⟨_,List.mem_cons_self,merge x hx sx,merge y hy sy⟩⟩
  · have ee := hm.1.erase i
    rw [List.erase_append_left _ hi] at ee
    exact ee
  · rw [List.length_erase_of_mem hi,hm.2.1,hp.length_eq]
    simp [K]
  · intro z hz
    have eq := hs z (hz.mono (fun _ e => List.mem_of_mem_erase e))
    rw [par_perm flat] at eq
    change xor (z i) (xor (z i) _) = _ at eq
    rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at eq
    exact eq
  · apply List.filter_congr
    intro j hj
    have ne : j ≠ i := fun e => iz (e ▸ hj)
    exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem,mem _ ne])
  · have hh := flat.filter (fun i => X.contains i)
    simp only [List.filter_cons,List.contains_iff_mem,ix,ite_false] at hh
    exact hh.symm
  intro j ne
  simp only [List.count_append,List.flatten_append,flat.count_eq,List.count_cons,beq_iff_eq,
    ne.symm,ite_false,Nat.add_zero]

/-! ## A merged pair accounts for one of the two exceptional signs -/

theorem GateShadow.merged_conflict (h : GateShadow σ ρ n a m d f q g e)
    (hh : Multi σ ρ t F W) (hp : Limited σ ρ n.v n.X m.X 2)
    (he : e ∈ n.U) (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j)
    (same : Same ρ.Dom (n.port i) (n.port j))
    (steady : ∀ z, Shift ρ z → Steady σ n z i → Steady σ n z e) : False := by
  obtain ⟨D,len,pr⟩ := hp
  have source := h.read_real (List.mem_map_of_mem hi)
  have read := (h.reads _ hi).2.restrict hh.sub.dom
  have choice : ∃ p, (∃ L : List Nat, L.length ≤ 1 ∧ Protected σ ρ n.v n.X m.X (p::L)) ∧
      (Fixed ρ.Dom (n.port i) ∨ (p ∈ ρ.Re ∧ Same ρ.Dom (n.port i) (coord p))) := by
    rcases sign_or_fixed hh.sub h.inst h.clean source with fixed|⟨p,hp,eq⟩
    · have fi := read.fixed fixed
      cases D with
      | nil => exact ⟨0,⟨[],by simp,fun _ e _ => pr _ e (by simp)⟩,.inl fi⟩
      | cons p D => exact ⟨p,⟨D,by simp at len;omega,pr⟩,.inl fi⟩
    have mem : p ∈ D := by
      apply Classical.byContradiction
      intro out
      have single := (pr _ (h.clean.normal.realSub _ hp) out).1
      have left := single _ (h.reads i hi).1 eq
      have right := single _ (h.reads j hj).1
        (((h.reads j hj).2.symm.restrict hh.sub.dom).trans (same.symm.trans (read.trans eq)))
      exact ne (h.reads.injective h.opt
        (nonconstant h.inst (by have := h.big;omega)) hi hj (left.trans right.symm))
    exact ⟨p,⟨D.erase p,by rw [List.length_erase_of_mem mem];omega,fun _ e hn =>
      pr _ e (fun h => hn ((List.perm_cons_erase mem).mem_iff.mp h))⟩,.inr ⟨hp,read.trans eq⟩⟩
  obtain ⟨p,protected',status⟩ := choice
  apply h.except_sign hh p protected'
  intro l hl u c w hm hr avoid z hz
  have move := hz.support
  have held : n.port i ρ.x0 = n.port i (xorDir ρ.x0 z) := by
    rcases status with hf|⟨hp,hs⟩
    · exact hf.eq (base ρ) (dom_translate (base ρ) move.1)
    exact hs.agree (base ρ) (dom_translate (base ρ) move.1)
      (by simp [coord,xorDir,move.2 _ hp avoid])
  have st := (affine_atom (h.fit.atoms _ hi)).steady (move.1.lift hh.sub.dom)
    (hh.sub.dom _ (base ρ)) held
  exact h.permit (h.clear move.1 (steady _ move.1 st))
    (fun _ _ _ => h.private_of (fun e => (h.fit.run.chain.sep he e).elim))

/-! ## Charging the lost leaf to the merged pair -/

theorem Absorption.pair_multi (h : Absorption σ τ ρ n a q t p b g e T Z S Q)
    (hx : i::j::X ⊆ n.X) (nd : (i::j::X).Nodup) (len : 3 ≤ X.length)
    (hf : ∀ l ∈ X, Fixed ρ.Dom (n.port l)) (same : Same ρ.Dom (n.port i) (n.port j))
    (sum : Same σ.Dom (n.port q) (par n.v (i::j::X))) :
    ∃ W, Multi σ ρ t (n.remaining g ρ σ T Z S Q) W := by
  have hi := hx List.mem_cons_self
  have hj := hx (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases atom_iff.mp (h.toll.sub.atoms _ (h.fit.atoms _ hi)) with fi|⟨u,hu,eu⟩
  · apply h.multi hx nd (by simp;omega) _ (fun _ hz _ => h.parity hx sum hz)
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact fi
    rcases List.mem_cons.mp hl with rfl|hl
    · exact same.symm.fixed fi
    exact hf _ hl
  have sub : X ⊆ n.X := fun _ e => hx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e))
  apply h.multi sub (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 len hf
  intro z hz hc
  have i0 := hc _ (h.reads _ hi).1 _ hu (((h.reads _ hi).2.symm.restrict h.toll.sub.dom).trans eu)
  have j0 := hc _ (h.reads _ hj).1 _ hu
    (((h.reads _ hj).2.symm.restrict h.toll.sub.dom).trans (same.symm.trans eu))
  rw [h.parity hx sum hz,List.map_cons,List.map_cons]
  change xor (z (a i)) (xor (z (a j)) _) = _
  rw [i0,j0,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor];rfl

theorem AbsorbGate.paid_pair (h : AbsorbGate σ τ n a q t p b g e)
    (hs : Measured σ ρ n.v n.X Y R P T Z S Q 1 2) (sub : Y ⊆ n.Y)
    (hu : q ∈ U) (fix : ∀ l ∈ U, Fixed ρ.Dom (n.port l))
    (route : Routes ρ.Dom n.v n.v (V ++ omitNames U (n.leads g)) Q)
    (inside : ∀ x, ρ.Dom x → τ.Dom x)
    (hx : i::j::X ⊆ n.X) (nd : (i::j::X).Nodup) (len : 3 ≤ X.length)
    (hf : ∀ l ∈ X, Fixed ρ.Dom (n.port l)) (same : Same ρ.Dom (n.port i) (n.port j))
    (sum : Same σ.Dom (n.port q) (par n.v (i::j::X)))
    (fee : cost n.X Y R P + 1 ≤ n.linearCost) (he : e ∈ n.U)
    (pay : (∀ l ∈ V, Fixed ρ.Dom (n.port l)) →
      ∀ z, Shift ρ z → Steady σ n z i → Steady σ n z e) : False := by
  obtain ⟨B,L,rfl,hl,back⟩ := AbsorbGate.split hu fix route
  obtain ⟨lin,le⟩ := hs.move.lin.fewer_ports (List.sublist_append_right _ L)
  have mv : Move ρ.Dom n.v n.X n.Y n.R (n.kept g q) T Z S L :=
    ⟨lin,hs.move.holds,hs.move.inputs,fun i hi => sub (hs.move.names i hi),hl⟩
  have nx := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  obtain ⟨c,hc,_,_⟩ := third_of_large nx len 0 0
  have cx := hx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  have frozen := ((h.reads _ cx).2.symm.restrict hs.sub.dom).fixed (hf _ hc)
  have := List.count_pos_iff.mpr h.used
  have reserve : (cost n.X Y R P : Int) + (refs (n.G.erase g) n.o).count g.dst ≤ n.reserve g := by
    rw [h.reserve,ite_eq_left he];omega
  have hh : Absorption σ τ ρ n a q t p b g e T Z S L :=
    ⟨h,inside,⟨_,h.read_real (List.mem_map_of_mem cx),frozen⟩,mv,hs.toll.mono (by omega)⟩
  obtain ⟨W,hm⟩ := hh.pair_multi hx nd len hf same sum
  have := hs.toll.price
  have eq := hm.tight
  unfold Net.remaining at eq
  obtain ⟨m,d,f,sh,ht,_,keep⟩ := hh.project hm (by omega) hs.move.lin (by omega)
  have hp := (hs.bound (by omega) hm.clean.noAux).limited
  have ne : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
  exact sh.merged_conflict hm (ht ▸ hp) he (hx List.mem_cons_self)
    (hx (List.mem_cons_of_mem _ List.mem_cons_self)) ne same (pay (back keep))

/-! ## Choosing the two labels and recovering the dropped leaf -/

namespace CyclePartner
variable (h : CyclePartner σ n a q I J g e r)
include h

theorem adjacent (hm : Minor n.Y I J U Z) (hu : q ∈ U) (hi : Vertex n q I i) :
    ∃ j w s t, CycleEdge n q I i j s ∧ CycleEdge n q I i w t ∧ s ≠ t ∧ j ∈ U := by
  obtain ⟨j,w,s,t,l,m,st,ne⟩ := h.neighbors hi
  by_cases ju : j ∈ U
  · exact ⟨_,_,_,_,l,m,st,ju⟩
  by_cases wu : w ∈ U
  · exact ⟨_,_,_,_,m,l,st.symm,wu⟩
  have bd (k) (hk : Vertex n q I k) (off : k ∉ U) : k ∈ boundary Z I :=
    boundary.mem.mpr ⟨(List.mem_append.mp (hm.1.mem_iff.mp hk.1)).resolve_left off,hk.2.2⟩
  have := nodup_length_le145 [j,w] (boundary Z I) (by simp [ne])
    (by simp [bd j l.right ju,bd w m.right wu])
  rw [(h.precise hm hu).1] at this
  simp at this

theorem select (hm : Minor n.Y I J U Z) (hu : q ∈ U) (hi : i ∈ r.erase e) (iy : i ∈ n.Y) :
    ∃ c w W, (places n.X I).Perm (c::w::W) ∧ 3 ≤ W.length ∧
      SharesRow I i c ∧ SharesRow I i w ∧
      ∀ ρ, Sub σ ρ → (∀ j ∈ U.erase i, Fixed ρ.Dom (n.port j)) →
        ∀ z, Shift ρ z → Steady σ n z c → Steady σ n z i := by
  obtain ⟨ie,ir⟩ := (h.basic.normal.distinct _ h.exit.row).mem_erase_iff.mp hi
  have vi := h.vertex ir iy ie
  obtain ⟨j,k,s,t,l,m,st,ju⟩ := h.adjacent hm hu vi
  obtain ⟨c,hc⟩ := h.label l ir
  obtain ⟨w,hw⟩ := h.label m ir
  obtain ⟨W,perm⟩ := tag_pair n l.row m.row st
  rw [hc,hw] at perm
  have cs := (mem_tags.mp (show c ∈ tags n s by rw [hc];simp)).1
  have wt := (mem_tags.mp (show w ∈ tags n t by rw [hw];simp)).1
  refine ⟨c,w,W,perm,?_,⟨_,l.row,l.fst,cs⟩,⟨_,m.row,m.fst,wt⟩,?_⟩
  · have := h.five_labels hi iy
    rw [perm.length_eq] at this
    simp only [List.length_append,List.length_cons,List.length_nil] at this
    omega
  intro ρ sub fix z hz steady
  have hx := sub.dom _ (base ρ)
  have hy := sub.dom _ (dom_translate (base ρ) hz)
  have fixed (k) (hk : k ∈ U.erase i) : n.v ρ.x0 k = n.v (xorDir ρ.x0 z) k :=
    (fix k hk).eq (base ρ) (dom_translate (base ρ) hz)
  have qq := fixed _ ((List.mem_erase_of_ne vi.2.1.symm).mpr hu)
  have jj := fixed _ ((List.mem_erase_of_ne l.ne.symm).mpr ju)
  have eq := l.parity h.toCycleEdges hx hy qq
  rw [hc] at eq
  apply (h.fit.atoms.affine h.fit.run.lin h.fit.run.holds i
    (List.mem_append_right _ iy)).steady (hz.lift sub.dom) hx
  simp [xorDir,parityOver,jj,steady _ hx] at eq
  exact eq

/-! ## Finishing the cycle when the other operand has an auxiliary leaf -/

theorem finish (side : AbsorbGate σ τ n a q t p b g e)
    (hi : i ∈ r.erase e) (iy : i ∈ n.Y) : False := by
  obtain ⟨U,Z,hm,hu⟩ := h.minor
  obtain ⟨ie,ir⟩ := (h.basic.normal.distinct _ h.exit.row).mem_erase_iff.mp hi
  have iv := h.vertex ir iy ie
  have iu : i ∈ U := by
    apply Classical.byContradiction
    intro hn
    exact h.unused_leaf side h.exit hm hu hi hn
      (fun he => h.fit.run.lin.out iy (places.mem.mp he).2)
  let Y := n.Y.erase e
  let V := (r.erase e).erase i
  let P := V ++ q :: n.leads g
  let R := J.erase r
  let A := U.erase i
  have aq : q ∈ A := (List.mem_erase_of_ne iv.2.1.symm).mpr hu
  obtain ⟨minor,bd⟩ := h.rows.minor_end h.exit side.ne hm
  obtain ⟨lin,_,sub,keep,count,fee⟩ := h.release side h.exit hi
  have iso : Isolates Y I q := fun _ hz =>
    h.rows.iso _ (hz.mono (fun _ e => List.mem_of_mem_erase e))
  have di := h.internal hm hu iu iv.2.1
  obtain ⟨K,hd⟩ := lin.contract_block (h.fit.run.holds.subset sub) minor iso iu
    (fun _ e => h.basic.normal.distinct _ (h.rows.row e)) (h.vertex_count iv) (by omega)
  let L := (K ++ R).flatten ++ P
  have retained (l) (hl : l ∈ I.flatten) (ne : l ≠ i) : n.d l = L.count l :=
    (keep l (fun f => h.outside (f ▸ hl)) ne).trans (hd.count l ne).symm
  have hb : (boundary (Z.erase e) K).length = 1 := by rw [hd.bound,bd,(h.precise hm hu).1]
  have excess_bound : (places n.X K).length ≤ excess L A 2 + 1 := by
    have nd := (List.nodup_append.mp (hm.1.nodup_iff.mp h.fit.run.lin.square.cols)).1
    have mon : excess n.L A 2 ≤ excess L A 2 := by
      apply excess_mono
      intro l hl
      obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hl
      exact Nat.le_of_eq (retained _ (hm.2.2.1 _ mem) ne)
    have old := h.load (P := n.L) hm hu (fun _ _ => Nat.le_refl _)
    rw [excess_erase _ _ iu,show n.L.count i = 3 from di] at old
    rw [hd.labels.length_eq]
    unfold A at *
    omega
  have clean : privateInputs n.X (K ++ R) P K.flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨lf,lx,one⟩ := privateInputs.mem.mp hl
    have lab := hd.labels.mem_iff.mp (places.mem.mpr ⟨lf,lx⟩)
    have le := retained l (places.mem.mp lab).1 (h.fit.run.lin.sep lx iy)
    rw [h.twice _ lab] at le
    change L.count l = 1 at one
    omega
  obtain ⟨c,w,W,perm,len,sc,sw,back⟩ := h.select hm hu hi iy
  have nd := perm.nodup_iff.mp h.unique
  have subx : c::w::W ⊆ n.X := fun _ he => (places.mem.mp (perm.mem_iff.mpr he)).2
  obtain ⟨η,hs,pl,same,fix,block⟩ := h.paired perm (n.port q τ.x0)
  have ass : Assigned η.Dom n.v (places n.X K) K := by
    have pp := hd.labels.trans perm
    have hw := List.mem_cons_of_mem c (List.mem_cons_self (a := w) (l := W))
    refine .inr ⟨hd.labels.nodup_iff.mpr h.unique,c,pp.mem_iff.mpr List.mem_cons_self,
      w,pp.mem_iff.mpr hw,fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e)),
      hd.share c (subx List.mem_cons_self) w (subx hw) sc sw,same,?_⟩
    intro l hl lc lw
    exact fix l ((List.mem_cons.mp ((List.mem_cons.mp (pp.mem_iff.mp hl)).resolve_left lc)).resolve_left lw)
  have plan : MeasuredPlan σ η n.v (places n.X K) 1 1 := MeasuredPlan.perm pl hd.labels.symm
  obtain ⟨ρ,T,Z',S,Q,sub',meas,hu',route⟩ :=
    plan.apply ass hd.lin hd.holds h.fit.atoms hd.iso hd.minor aq
      (e := (K.length : Int) - (places n.X K).length + 1) (by
        change (K.length : Int) + (privateInputs n.X (K ++ R) P K.flatten).length ≤
          (excess L A 2 : Int) + _
        rw [clean,List.length_nil]
        omega)
  have inside (x) (hx : ρ.Dom x) : τ.Dom x := by
    have hv := meas.sub.dom _ hx
    exact (side.face.dom _).mpr ⟨hv,(side.value.symm.agree hv (side.face.sub.dom _ (base τ))
      (block x (sub'.dom _ hx))).trans (((side.face.dom _).mp (base τ)).2)⟩
  have eq : P.filter (fun i => !A.contains i) =
      omitNames A V ++ omitNames A (n.leads g) := by simp [P,omitNames,aq]
  change Routes ρ.Dom n.v n.v (P.filter (fun i => !A.contains i)) Q at route
  rw [eq] at route
  have sum : Same σ.Dom (n.port q) (par n.v (c::w::W)) := by
    rw [← show par n.v (places n.X I) = par n.v (c::w::W) by funext x;exact par_perm perm _]
    exact h.support.2
  apply side.paid_pair (meas.mono (by omega) (by omega)) (fun _ e =>
    List.mem_of_mem_erase (List.mem_of_mem_erase e)) aq hu' route inside subx nd len
    (fun _ e => (fix _ e).restrict sub'.dom) (same.restrict sub'.dom) sum
    (Nat.le_trans (Nat.add_le_add_right hd.price _) fee) (List.mem_append_right _ h.exit.aux)
  intro vf z hz st
  apply h.exit.depends h.toMainCase hi _ meas.sub hz (back ρ meas.sub hu' _ hz st)
  intro l hl
  by_cases mem : l ∈ A
  · exact hu' _ mem
  exact vf _ (mem_omit.mpr ⟨hl,mem⟩)

end CyclePartner

end KnuthNet
