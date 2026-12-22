import KnuthConjecture.Network.SharedPair

set_option autoImplicit false

/-! # Factoring the shared sum to rule out a common input -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n m : Net} {I J : Rows} {r : Row} {q i j p : Nat}
    {b : Bool} {g : Box} {u w c e l₁ : Nat} {s : Sig} {l : Net} {s₁ : Row} {α : Int} {K : Rows}
    {s₂ : Row}

structure SharedFour (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (g : Box) (e : Nat) (s : Row) (u w c : Nat) (K : Rows) : Prop
    extends ClosePair σ n a q i j r p g e s where
  ends : Duo n g q e r s K
  partner : s.Perm [e,i,u,w]
  new : c ∉ n.U ++ ids n.G

def Net.center (n : Net) (q e : Nat) (r : Row) (i j u w c : Nat) (K : Rows) : Net :=
  let v := (n.recast q r [j,u,w]).v
  {n with
    Y := c::n.Y
    R := [c,u,w]::[c,q,j]::[c,e,i]::K
    v := extend v c (fun x => xor (v x u) (v x w))}

namespace SharedFour
variable (h : SharedFour σ n a q i j r p g e s₁ u w c K)
include h

local notation "N" => n.center q e r i j u w c K

theorem common : i ∈ s₁ := h.partner.mem_iff.mpr (by simp)

theorem shorter : SmallSaving n e := (h.private_mate h.common).2

theorem recast : Runs σ.Dom (target σ) (n.recast q r [j,u,w]) := by
  have pg : PrivateGate σ n a e g q r :=
    ⟨h.toMainCase,h.first,h.other,h.arg,h.apart.symm,h.exit⟩
  have pe := h.ends.right
  obtain ⟨sub,_,off⟩ := h.replaceable pe h.partner
  exact pg.runs (sub.trans (fun _ => h.fit.run.lin.rows _)) off (h.trade pe h.partner).2

theorem fresh (hi : l₁ ∈ n.U) : l₁ ≠ c := fun he => h.new (List.mem_append_left _ (he ▸ hi))

theorem unchanged (hi : l₁ ∈ n.U ++ ids n.G) :
    (N).port l₁ = (n.recast q r [j,u,w]).port l₁ := by
  have ne : l₁ ≠ c := fun e => h.new (e ▸ hi)
  funext x;simp [Net.center,Net.port,wire,extend,ne]

theorem agrees (hi : l₁ ∈ n.U ++ ids n.G) (ne : l₁ ≠ q) :
    (N).port l₁ = n.port l₁ := (h.unchanged hi).trans (Net.recast_at ne)

theorem center_value : (N).port q = par n.v [j,u,w] :=
  (h.unchanged (List.mem_append_left _ (List.mem_append_right _ h.exit.aux))).trans
    Net.recast_self

theorem run : Runs σ.Dom (target σ) (N) := by
  let k := n.recast q r [j,u,w]
  have pre := h.recast
  have perm : k.R.Perm ([q,j,u,w]::s₁::K) := by
    have hh := h.ends.perm.erase r
    rw [List.erase_cons_head] at hh
    exact hh.cons _
  have change (x y : Nat) : [x,y,u,w].Perm [u,w,x,y] :=
    List.perm_append_comm (l₁ := [x,y]) (l₂ := [u,w])
  have mv := ((((Simplifies.refl pre.lin pre.holds).perm perm).row (change q j)).perm
    (List.Perm.swap _ _ _)).row (h.partner.trans (change e i))
  have hs := mv.perm (List.Perm.swap _ _ _)
  have no : c ∉ n.U := fun e => h.fresh e rfl
  have lin := hs.lin.factor no
  have sup (i) (hi : i ∈ n.U) : i ∈ (N).U :=
    List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have ch : Chain (N).U n.G n.o := by
    apply h.fit.run.chain.change (fun i _ hi => sup i hi)
    intro l hl
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp
      (show l ∈ n.X ++ c::n.Y from hl)) with rfl | hl
    · exact fun he => h.new (List.mem_append_right _ he)
    exact h.fit.run.chain.sep hl
  refine ⟨lin.program_ports _ _,hs.holds.factor (fun e => no (hs.lin.rows _ e)),?_,ch,?_,?_⟩
  · intro s hs
    change s ∈ [c,u,w]::[c,q,j]::[c,e,i]::K at hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl|rfl|rfl|hs
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    exact h.fit.run.wide _ (h.ends.tailsub hs)
  · intro A ha
    obtain ⟨x,y⟩ := box_refs (show A ∈ n.G from ha) n.o
    exact (pre.sound _ ha).change
      (fun z _ => congrFun (h.unchanged (h.fit.run.chain.cover _ x)) z)
      (fun z _ => congrFun (h.unchanged (h.fit.run.chain.cover _ y)) z)
      (fun z _ => congrFun (h.unchanged (List.mem_append_right _
        (mem_ids.mpr ⟨_,ha,rfl⟩))) z)
  change Same _ _ ((N).port n.o)
  rw [h.unchanged h.fit.run.chain.answer]
  exact pre.result

end SharedFour

/-! ## The factored network is still a main case -/

namespace SharedFour
variable (h : SharedFour σ n a q i j r p g e s₁ u w c K)
include h

local notation "N" => n.center q e r i j u w c K

theorem price_eq : (N).price = n.price := by
  have hh := h.run.price
  have := h.fit.run.price
  have hr := h.ends.perm.length_eq
  have hf := h.ends.perm.flatten.length_eq
  simp only [List.flatten_cons,List.length_append,List.length_cons,h.partner.length_eq,
    h.row.length_eq,List.length_nil] at hr hf
  change (N).price + 2 * ([c,u,w]::[c,q,j]::[c,e,i]::K).length =
    n.X.length + ([c,u,w]::[c,q,j]::[c,e,i]::K).flatten.length + n.G.length at hh
  simp only [List.flatten_cons,List.length_append,List.length_cons,List.length_nil] at hh
  omega

theorem input_eq (hx : l₁ ∈ n.X) : (N).port l₁ = n.port l₁ :=
  h.agrees (List.mem_append_left _ (List.mem_append_left _ hx)) (h.fit.run.lin.sep hx h.exit.aux)

theorem opt' : Opt σ.Dom (target σ) (Input σ) (N) := by
  refine ⟨h.run,⟨?_⟩,fun _ e d => h.price_eq.symm ▸ h.opt.low _ e d⟩
  intro t ht
  rw [h.input_eq ht]
  exact h.opt.src.input _ ht

theorem counts (ne : l₁ ≠ c) :
    (N).R.flatten.count l₁ + (if i = l₁ then 1 else 0) = n.R.flatten.count l₁ := by
  rw [h.ends.perm.flatten.count_eq,List.flatten_cons,List.flatten_cons,
    List.count_append,List.count_append,h.row.count_eq,h.partner.count_eq]
  change ([c,u,w]::[c,q,j]::[c,e,i]::K).flatten.count l₁ + _ = _
  simp only [List.flatten_cons,List.count_append,List.count_cons,List.count_nil,beq_iff_eq,
    ne.symm,ite_false]
  omega

theorem degree_eq (hx : l₁ ∈ n.U) :
    (N).d l₁ + (if i = l₁ then 1 else 0) = n.d l₁ := by
  have mem : l₁ ∈ (N).U := List.perm_middle.mem_iff.mpr (List.mem_cons_of_mem _ hx)
  rw [(N).degree mem,n.degree hx]
  have := h.counts (h.fresh hx)
  change _ + (refs n.G n.o).count l₁ + _ = _
  omega

theorem new_branch : 3 ≤ (N).d c := by
  have mem : c ∈ (N).U := h.run.lin.rows _ (List.mem_flatten.mpr
    ⟨_,List.mem_cons_self,List.mem_cons_self⟩)
  rw [(N).degree mem]
  change 3 ≤ ([c,u,w]::[c,q,j]::[c,e,i]::K).flatten.count c + _
  simp only [List.flatten_cons,List.count_append,List.count_cons,beq_self_eq_true,ite_true]
  omega

theorem basic' : Basic (N) := by
  have neq : u ≠ w := by
    have := h.partner.nodup_iff.mp (h.basic.normal.distinct _ h.ends.right.row)
    simp at this
    exact this.2.2
  have ne (l) (hl : l ∈ s₁) : c ≠ l :=
    (h.fresh (h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,h.ends.right.row,hl⟩))).symm
  have use := h.opt'.used
  refine ⟨⟨?_,h.run.wide,h.opt'.paid,?_⟩,use,h.opt'.live⟩
  · intro s hs
    change s ∈ [c,u,w]::[c,q,j]::[c,e,i]::K at hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl|rfl|rfl|hs
    · simp [neq,ne u (h.partner.mem_iff.mpr (by simp)),ne w (h.partner.mem_iff.mpr (by simp))]
    · simp [(h.fresh (h.first.mem h.arg)).symm,
        (h.fresh (List.mem_append_left _ h.right)).symm,
        (h.fit.run.lin.sep h.right h.exit.aux).symm]
    · simp [(h.fresh (h.first.mem h.other)).symm,ne i h.common,h.ie.symm]
    exact h.basic.normal.distinct _ (h.ends.tailsub hs)
  intro l hl ho
  change 3 ≤ (N).d l
  rcases List.mem_cons.mp (show l ∈ c::n.Y from hl) with rfl|hl
  · exact h.new_branch
  have ix := h.fit.run.lin.sep h.left hl
  have hu : l ∈ n.U := List.mem_append_right _ hl
  have he := h.counts (h.fresh hu)
  have hd := h.degree_eq hu
  rw [ite_eq_right ix,Nat.add_zero] at he hd
  rw [hd]
  exact h.basic.normal.branch _ hl (he ▸ ho)

theorem main : MainCase σ (N) a := by
  have eq : Equality σ (N) a :=
    ⟨h.inst,h.large,by rw [h.price_eq];exact h.price,h.opt',h.basic',
      fun t ht => by rw [h.input_eq ht];exact h.reads _ ht,h.lowerIH,h.rankIH⟩
  refine ⟨eq,h.below,h.big,h.index,h.free,?_,?_⟩
  · have pg : PrivateGate σ n a e g q r :=
      ⟨h.toMainCase,h.first,h.other,h.arg,h.apart.symm,h.exit⟩
    apply pg.no_symmetry eq rfl (fun i hi ne => h.agrees hi ne)
    rw [h.center_value]
    exact (h.trade h.ends.right h.partner).2
  intro hb A ha hc l hx al
  obtain ⟨hd,alone⟩ := h.ports hb _ ha hc l hx al
  refine ⟨?_,alone⟩
  have he := h.degree_eq (List.mem_append_left _ hx)
  have hu : 1 ≤ (N).d l := List.count_pos_iff.mpr (h.basic'.used _ hx)
  omega

/-! ## The shared auxiliary would branch without a heavy row -/

theorem rest (hs : SupportRows n e I J) : K.Perm (I.erase s₁ ++ J.erase r) := by
  have hp := List.perm_cons_erase (h.ends.right.supported hs)
  exact (h.ends.perm.symm.trans ((hs.without_end h.exit h.apart).trans
    ((hp.append_right _).cons r))).cons_inv.cons_inv

theorem support (hs : SupportRows n e I J) :
    SupportRows (N) c ([c,u,w]::I.erase s₁) ([c,q,j]::[c,e,i]::J.erase r) := by
  refine ⟨List.mem_cons_self,?_,?_⟩
  · have eq := (h.rest hs).cons [c,e,i]
    have eq' := (eq.trans List.perm_middle.symm).cons [c,q,j]
    exact (eq'.trans List.perm_middle.symm).cons [c,u,w]
  intro z hz
  let v t := if t = c then false else z t
  have he := hs.iso v (by
    intro t ht
    unfold v
    split
    · rfl
    rename_i ne
    exact hz t (by change t ∉ c::n.Y; simp [ne,ht]))
  have hv : parityOver I.flatten v = parityOver I.flatten z := par_congr (fun t ht =>
    ite_eq_right (h.fresh (h.fit.run.lin.rows _ (hs.sub ht))))
  have ve : v e = z e := ite_eq_right (h.fresh (h.first.mem h.other))
  have zi : z i = false := hz i (h.run.lin.avoid h.left)
  rw [ve,hv,par_perm (List.perm_cons_erase (h.ends.right.supported hs)).flatten,
    List.flatten_cons,par_append,par_perm h.partner] at he
  change xor (xor (z e) (xor (z i) (xor (z u) (xor (z w) false)))) _ = z e at he
  rw [List.flatten_cons,par_append]
  change xor (xor (z c) (xor (z u) (xor (z w) false))) _ = _
  rw [zi,Bool.false_xor, Bool.xor_assoc] at he
  rw [Bool.xor_assoc,Bool.xor_right_inj.mp (he.trans (Bool.xor_false _).symm),Bool.xor_false]

theorem packed : Packed (N) := by
  intro A ha hl hr
  have old {t} (he : A.reads t) (ht : t ∈ (N).U) : t ∈ n.U := by
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp
      (show t ∈ n.X ++ c::n.Y from ht)) with rfl | ht
    · exact (h.new (h.fit.run.chain.cover _ (he.refs ha _))).elim
    exact ht
  exact h.pack _ ha (old (.inl rfl) hl) (old (.inr rfl) hr)

theorem disjoint (hs : SupportRows n e I J) : i ∉ (I.erase s₁).flatten := by
  have he := h.ends.perm.flatten.count_eq i
  have hd := (h.degrees h.left).2
  rw [Net.d,Net.L,List.count_append,he,List.flatten_cons,List.flatten_cons,
    List.count_append,List.count_append,(h.rest hs).flatten.count_eq,
    List.flatten_append,List.count_append] at hd
  have := List.count_pos_iff.mpr h.ir
  have := List.count_pos_iff.mpr h.common
  exact List.count_eq_zero.mp (by omega)

theorem light (hs : SupportRows n e I J) (hr : s₂ ∈ [c,u,w]::I.erase s₁) :
    rowWeight (N) s₂ ≤ 3 := by
  have main (le : s₂.length = 3) (off : i ∉ s₂)
      (no : ∀ t ∈ s₂, t ∈ n.X → n.d t ≠ 1) : rowWeight (N) s₂ ≤ 3 := by
    have zero : (N).soleInputs s₂ = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      obtain ⟨hm,hx,hd⟩ := privateInputs.mem.mp ht
      have he := h.degree_eq (List.mem_append_left _ hx)
      have ne : i ≠ t := fun e => off (e.symm ▸ hm)
      rw [ite_eq_right ne,Nat.add_zero] at he
      exact no t hm hx (he ▸ (show (N).d t = 1 from hd))
    change s₂.length + ((N).soleInputs s₂).length ≤ 3
    rw [zero,le];decide
  rcases List.mem_cons.mp hr with rfl|hr
  · have hn := h.partner.nodup_iff.mp (h.basic.normal.distinct _ h.ends.right.row)
    simp at hn
    apply main rfl (by simp [h.fresh (List.mem_append_left _ h.left),hn])
    intro t ht hx hd
    have ne := h.fresh (List.mem_append_left _ hx)
    have mem : t ∈ s₁ := h.partner.mem_iff.mpr (by simp [ne] at ht; simp [ht])
    have := List.length_pos_of_mem (privateInputs.mem.mpr ⟨mem,hx,hd⟩ :
      t ∈ n.soleInputs s₁)
    have le := h.ends.right.low h.toMainCase h.shorter
    unfold rowWeight at le
    have : s₁.length = 4 := h.partner.length_eq
    omega
  obtain ⟨len,zero⟩ := h.ends.right.thin h.toMainCase h.shorter hs hr
  apply main len (fun hm => h.disjoint hs (List.mem_flatten.mpr ⟨_,hr,hm⟩))
  intro t ht hx hd
  have := List.length_pos_of_mem (privateInputs.mem.mpr ⟨ht,hx,hd⟩ : t ∈ n.soleInputs s₂)
  exact Nat.ne_of_gt this zero

theorem impossible : False := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support h.ends.right.aux
  obtain ⟨s,hr,hw⟩ := h.main.selected h.packed (h.support hs) h.new_branch
  have := h.light hs hr
  omega

#print axioms impossible

end SharedFour

/-! ## The two operands have no common leaf -/

open RowPair

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem disjoint : i ∉ s₁ := by
  intro hi
  obtain ⟨pe,sm⟩ := h.private_mate hi
  obtain ⟨W,pr⟩ := h.leaves hi
  have wide := h.basic.normal.wide _ pe.row
  have short := pe.low h.toMainCase sm
  unfold rowWeight at short
  have len := pr.length_eq
  match W with
  | [] => simp at len;omega
  | [u] =>
    have hu : u ∈ n.X := by
      have hy := h.fit.run.lin.rows u
        (List.mem_flatten.mpr ⟨_,pe.row,pr.mem_iff.mpr (by simp)⟩)
      exact (List.mem_append.mp hy).resolve_right (fun yu => pe.no_mixed h.toMainCase h.pack sm
        yu (pr.trans ((List.Perm.swap _ _ []).cons e)) (by simp [List.cons_subset,h.left]))
    obtain ⟨k,ht⟩ := h.tail
    exact (show SharedThree σ n a q i j r p g e s₁ k u from ⟨ht,hu,pr⟩).impossible
  | [u,w] =>
    obtain ⟨K,duo⟩ := h.duo pe
    obtain ⟨c,hc⟩ := fresh_bound (n.U ++ ids n.G)
    have new : c ∉ n.U ++ ids n.G := fun he => Nat.lt_irrefl _ (hc _ he)
    exact (show SharedFour σ n a q i j r p g e s₁ u w c K from ⟨h,duo,pr,new⟩).impossible
  | _::_::_::_ => simp at len;omega

end ClosePair

#print axioms ClosePair.disjoint

end KnuthNet
