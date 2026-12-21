import KnuthConjecture.Network.ClosePair

set_option autoImplicit false

/-! # Comparisons with a shared input -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n m k : Net} {x y z : Bits} {r : Row} {q i j p : Nat}
    {g : Box} {u w e : Nat} {W : List Nat} {s : Sig} {l : Net} {s₁ : Row}

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem private_mate (hi : i ∈ s₁) : PrivateEnd n e s₁ ∧ SmallSaving n e :=
  h.mate.resolve_left (by rintro ⟨rfl,_⟩;simp at hi)

theorem separated (pe : PrivateEnd n e s₁) : r ≠ s₁ := fun he => h.off (he.symm ▸ pe.mem)

theorem duo (pe : PrivateEnd n e s₁) : ∃ K, Duo n g q e r s₁ K :=
  ⟨_,h.exit,pe,h.first,h.arg,h.other,h.apart,(List.perm_cons_erase h.exit.row).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (h.separated pe).symm).mpr pe.row)).cons r)⟩

theorem private_gate (pe : PrivateEnd n e s₁) : PrivateGate σ n a q g e s₁ :=
  ⟨h.toMainCase,h.first,h.arg,h.other,h.apart,pe⟩

theorem unique_leaf (hi : i ∈ s₁) : j ∉ s₁ := by
  intro hj
  have pe := (h.private_mate hi).1
  have np := h.opt.no_pair (nonconstant h.inst (by have := h.big;omega)) h.basic.normal
  exact h.ne (np _ h.exit.row _ pe.row (h.separated pe) _ h.ir hi _ h.jr hj)

theorem leaves (hi : i ∈ s₁) : ∃ W, s₁.Perm (e::i::W) := by
  have pe := (h.private_mate hi).1
  exact ⟨_,(List.perm_cons_erase pe.mem).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne h.ie).mpr hi)).cons e)⟩

theorem xor_leaves (pe : PrivateEnd n e s₁) (pr : s₁.Perm (e::i::W)) :
    Same σ.Dom (n.port e) (fun x => xor (n.v x i) (par n.v W x)) := by
  obtain ⟨d,hd⟩ := h.fit.run.holds _ pe.row
  refine ⟨d,fun x hx => ?_⟩
  have hh := hd _ hx
  rw [par,par_perm pr] at hh
  exact hh

theorem trade (pe : PrivateEnd n e s₁) (pr : s₁.Perm (e::i::W)) :
    OnLevel σ.Dom (n.port q) (n.port e) (par n.v (j::W)) ∧
    OnLevel σ.Dom (n.port e) (n.port q) (par n.v (j::W)) := by
  have both {x y : Bits} (hx : σ.Dom x) (hy : σ.Dom y) :
      xor (xor (n.port q x) (n.port q y)) (xor (n.port e x) (n.port e y)) =
        xor (par n.v (j::W) x) (par n.v (j::W) y) := by
    rw [h.signal.diff hx hy,(h.xor_leaves pe pr).diff hx hy]
    change _ = xor (xor (n.v x j) (par n.v W x)) (xor (n.v y j) (par n.v W y))
    simp [Bool.xor_left_comm,Bool.xor_comm]
  constructor <;> intro x y hx hy he <;> simpa [he] using both hx hy

theorem replaceable (pe : PrivateEnd n e s₁) (pr : s₁.Perm (e::i::W)) :
    j::W ⊆ n.R.flatten ∧ e ∉ j::W ∧ q ∉ j::W := by
  have sub : W ⊆ s₁ := fun _ h => pr.mem_iff.mpr (by simp [h])
  have nd := pr.nodup_iff.mp (h.basic.normal.distinct _ pe.row)
  have no := h.private_partner pe h.first.gate h.first.conj h.arg h.other h.apart
  refine ⟨List.cons_subset.mpr ⟨List.mem_flatten.mpr ⟨_,h.exit.row,h.jr⟩,
    fun _ e => List.mem_flatten.mpr ⟨_,pe.row,sub e⟩⟩,?_,?_⟩
  · simp [h.je.symm,show e ∉ W by simp at nd;exact nd.1.2]
  simp [Ne.symm (h.fit.run.lin.sep h.right h.exit.aux),show q ∉ W from fun e => no (sub e)]

theorem shared (hi : i ∈ s₁) : n.d j = 1 := by
  have pe := (h.private_mate hi).1
  obtain ⟨W,pr⟩ := h.leaves hi
  obtain ⟨sub,off,_⟩ := h.replaceable pe pr
  have fee := pr.length_eq
  simp only [List.length_cons] at fee
  have hd := h.degrees h.right
  have ne : n.d j ≠ 2 := fun e => (h.private_gate pe).third sub off
    (h.trade pe pr).1 (by simp only [List.length_cons];omega) List.mem_cons_self (h.unique_leaf hi)
    h.right e
  omega

end ClosePair

/-! ## Two private comparisons around one common primary -/

theorem MainCase.close_pair (h : MainCase σ n a) (pack : Packed n) (max : MaxInputs σ n)
    (first : FirstAnd n g) (gq : g.reads q) (ge : g.reads e) (ne : q ≠ e)
    (pe : PrivateEnd n q r) (mate : ShortMate n e s₁)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (perm : r.Perm [q,i,j]) :
    ∃ p, ClosePair σ n a q i j r p g e s₁ := by
  have nd := perm.nodup_iff.mp (h.basic.normal.distinct _ pe.row)
  have ij : i ≠ j := by simp at nd;exact nd.2
  obtain ⟨p,hp,ho⟩ := h.fit.inst.distinct _ (h.reads _ hi).1 _ (h.reads _ hj).1
    (fun e => ij (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hi hj e))
  exact ⟨_,⟨h,pe.pivot h.fit.run,hi,hj,perm,hp,ho⟩,pack,max,pe,first,gq,ge,ne,mate⟩

structure SharedThree (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (g : Box) (e : Nat) (s : Row) (k : Net) (u : Nat) : Prop
    extends PairTail σ n a q i j r p g e s k where
  third : u ∈ n.X
  partner : s.Perm [e,i,u]

namespace SharedThree
variable (h : SharedThree σ n a q i j r p g e s₁ k u)
include h

theorem common : i ∈ s₁ := h.partner.mem_iff.mpr (by simp)

theorem swap_roles : ∃ p', ClosePair σ n a e i u s₁ p' g q r :=
  h.close_pair h.pack h.max h.first h.other h.arg h.apart.symm
    (h.private_mate h.common).1 (.inr ⟨h.exit,h.small⟩) h.left h.third h.partner

theorem distinct : i ≠ j ∧ i ≠ u ∧ j ≠ u := by
  obtain ⟨_,other⟩ := h.swap_roles
  exact ⟨h.ne,other.ne,fun he => h.unique_leaf h.common (he.symm ▸ other.jr)⟩

theorem labels : a i ≠ a j ∧ a i ≠ a u ∧ a j ≠ a u := by
  have inj {x y : Nat} := h.reads.injective (i := x) (j := y) h.opt
    (nonconstant h.inst (by have := h.big;omega))
  exact ⟨fun e => h.ne (inj h.left h.right e),fun e => h.distinct.2.1 (inj h.left h.third e),
    fun e => h.distinct.2.2 (inj h.right h.third e)⟩

theorem real : a i ∈ σ.Re ∧ a j ∈ σ.Re ∧ a u ∈ σ.Re :=
  ⟨h.pair.left,h.pair.right,h.read_real (List.mem_map_of_mem h.third)⟩

theorem remainder : ∃ W, σ.Re.Perm (a i::a j::a u::W) := by
  obtain ⟨a,b,c⟩ := h.labels
  have hi := (List.mem_erase_of_ne a.symm).mpr h.real.2.1
  have hj := (List.mem_erase_of_ne c.symm).mpr ((List.mem_erase_of_ne b.symm).mpr h.real.2.2)
  exact ⟨_,(List.perm_cons_erase h.real.1).trans
    (((List.perm_cons_erase hi).trans ((List.perm_cons_erase hj).cons _)).cons _)⟩

theorem sub : [i,j,u] ⊆ n.X := by simp [List.cons_subset,h.left,h.right,h.third]

theorem outside (hw : σ.Re.Perm (a i::a j::a u::W)) (hu : w ∈ omitNames [i,j,u] n.X) :
    a w ∈ W := by
  obtain ⟨wx,ne⟩ := mem_omit.mp hu
  have inj {x y : Nat} := h.reads.injective (i := x) (j := y) h.opt
    (nonconstant h.inst (by have := h.big;omega))
  have no : a w ∉ [a i,a j,a u] := by
    intro hm
    simp at hm
    exact ne (by simp; exact hm.imp (inj wx h.left) (Or.imp (inj wx h.right) (inj wx h.third)))
  exact (List.mem_append.mp (show a w ∈ [a i,a j,a u] ++ W from
    hw.mem_iff.mp (h.read_real (List.mem_map_of_mem wx)))).resolve_left no

theorem unused (t) (ht : t ∈ [i,j,u]) : t ∉ k.L := by
  obtain ⟨_,other⟩ := h.swap_roles
  apply List.count_eq_zero.mp
  change k.d t = 0
  have he := h.degree ((List.mem_erase_of_ne
    (h.fit.run.lin.sep (h.sub ht) other.exit.aux)).mpr (h.sub ht))
  have := h.degrees h.left
  have := h.shared h.common
  have := other.shared h.ir
  have := List.count_pos_iff.mpr h.common
  have := List.count_pos_iff.mpr h.ir
  have := List.count_pos_iff.mpr h.jr
  have := List.count_pos_iff.mpr other.jr
  simp at ht
  rcases ht with rfl|rfl|rfl <;> omega

end SharedThree

/-! ## Deleting a triple after setting its three signs equal -/

namespace SharedThree
variable (h : SharedThree σ n a q i j r p g e s₁ k u)
include h

theorem compare (hx : σ.Dom x) (hy : σ.Dom y)
    (hi : xor11 (a i) (a j) x = xor11 (a i) (a j) y)
    (hj : xor11 (a i) (a u) x = xor11 (a i) (a u) y) :
    n.v x g.dst = n.v y g.dst := by
  obtain ⟨_,other⟩ := h.swap_roles
  obtain ⟨c,d,t,he⟩ := Box.and_phases (h.fit.run.sound _ h.first.gate)
    h.first.conj h.arg h.other h.apart
  have eq : n.v x q = n.v y q := h.value.agree hx hy hi
  have eq' : n.v x e = n.v y e := other.value.agree hx hy hj
  rw [he _ hx,he _ hy,eq,eq']

theorem not_three (hw : σ.Re.Perm (a i::a j::a u::W)) (hz : Shift σ z)
    (off : ∀ t ∈ W, z t = false)
    (hi : z (a i) = true) (hj : z (a j) = true) (hu : z (a u) = true) : False := by
  have shift (x) (hx : σ.Dom x) : target σ x = target σ (xorDir x z) := by
    have hy := dom_translate hx hz
    apply (h.run.omit_unused [i,j,u] h.unused).agree hx hy
    intro w he
    change w ∈ omitNames [i,j,u] k.X at he
    rw [h.inputs] at he
    obtain ⟨hm,ne⟩ := mem_omit.mp he
    change k.v x w = k.v (xorDir x z) w
    rw [h.value']
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h.compare hx hy (by simp [xor11,xorDir,hi,hj]) (by simp [xor11,xorDir,hi,hu])
    have wx := List.mem_of_mem_erase hm
    have zw := off _ (h.outside hw (mem_omit.mpr ⟨wx,ne⟩))
    exact (h.reads _ wx).2.agree hx hy (by simp [coord,xorDir,zw])
  have all := (period_all h.inst (by have := h.index;omega) hz
    (by intro eq;rw [eq] at hi;contradiction) shift).2
  obtain ⟨w,hw'⟩ := List.exists_mem_of_length_pos (show 0 < W.length by
    have := h.six
    have : σ.Fp.length ≤ σ.Re.length := Nat.le_trans h.span.length h.read_count
    have he := hw.length_eq
    simp only [List.length_cons] at he
    omega)
  exact Bool.false_ne_true ((off _ hw').symm.trans (all w
    (h.inst.normal.realSub w (hw.mem_iff.mpr (by simp [hw'])))))

theorem phase (hw : σ.Re.Perm (a i::a j::a u::W)) (z) (hz : Shift σ z)
    (off : ∀ t ∈ W, z t = false) : xor (z (a j)) (z (a u)) = z (a i) := by
  obtain ⟨_,other⟩ := h.swap_roles
  obtain ⟨c,hc,ci,cj,cr⟩ := flip_choice h.flip (!z (a j))
  obtain ⟨d,hd,di,du,dr⟩ := flip_choice other.flip (!z (a u))
  obtain ⟨ij,iu,ju⟩ := h.labels
  apply Classical.byContradiction
  intro hn
  apply h.not_three hw (hz.add (hc.add hd))
  · intro l hl
    have nd := hw.nodup_iff.mp h.inst.normal.Renodup
    simp at nd
    have ne : l ≠ a i := fun e => nd.1.2.2 (e ▸ hl)
    have nj : l ≠ a j := fun e => nd.2.1.2 (e ▸ hl)
    have nu : l ≠ a u := fun e => nd.2.2.1 (e ▸ hl)
    have he := hw.mem_iff.mpr (by simp [hl] : l ∈ a i::a j::a u::W)
    simp [xorDir,off _ hl,cr _ he ne nj,dr _ he ne nu]
  · rw [xorDir,xorDir,ci,di]
    exact (by have aux : ∀ x y z : Bool, xor y z ≠ x → xor x (xor (!y) (!z)) = true := by decide
              exact aux _ _ _ hn)
  · simp [xorDir,cj,dr _ h.real.2.1 ij.symm ju]
  · simp [xorDir,du,cr _ h.real.2.2 iu.symm ju.symm]

theorem equalize (hw : σ.Re.Perm (a i::a j::a u::W)) :
    ∃ τ, EqualTriple σ τ W (a i) (a j) (a u) := by
  obtain ⟨_,other⟩ := h.swap_roles
  have mob : Mobile σ (fun _ => false) (a i) (a j) (a u) := by
    obtain ⟨ij,iu,ju⟩ := h.labels
    refine ⟨h.real,⟨ij.symm,iu.symm,ju⟩,?_,?_⟩
    · obtain ⟨_,e,g,k,r⟩ := h.flip.symm
      exact ⟨_,e,rfl,g,k,r⟩
    obtain ⟨_,e,g,k,r⟩ := other.flip.symm
    exact ⟨_,e,rfl,g,k,r⟩
  exact mob.equalize h.inst (by have := h.big;omega) hw (h.phase hw)

theorem impossible : False := by
  obtain ⟨W,hw⟩ := h.remainder
  obtain ⟨τ,he⟩ := h.equalize hw
  have sub (x) (hx : τ.Dom x) := ((he.dom _).mp hx).1
  have ht := inst11_of_inst37 he.clean
  have big := h.big
  have fee := he.price
  have run : Runs τ.Dom (target τ) n := h.fit.run.sample id sub he.answer
  have eq (x) (hx : τ.Dom x) : xor11 (a i) (a j) x = xor (σ.sign (a i)) (σ.sign (a j)) ∧
      xor11 (a i) (a u) x = xor (σ.sign (a i)) (σ.sign (a u)) := by
    obtain ⟨_,hj,hu⟩ := (he.dom x).mp hx
    have aux : ∀ a b c d : Bool, xor b d = xor a c → xor c d = xor a b := by decide
    exact ⟨aux _ _ _ _ hj,aux _ _ _ _ hu⟩
  have fq := (h.value.restrict sub).fixed ⟨_,fun x hx => (eq x hx).1⟩
  have fg : Fixed τ.Dom (n.port g.dst) := Fixed.of_eq fun x hx y hy =>
    h.compare (sub _ hx) (sub _ hy) ((eq _ hx).1.trans (eq _ hy).1.symm)
      ((eq _ hx).2.trans (eq _ hy).2.symm)
  obtain ⟨K,duo⟩ := h.duo (h.private_mate h.common).1
  have none (t) (ho : t ∈ [i,j,u]) : t ∉ Duo.rest n q e K := by
    have tx := h.sub ho
    have tk := (List.mem_erase_of_ne (h.fit.run.lin.sep tx duo.right.aux)).mpr tx
    have hx : k.d t = 0 := List.count_eq_zero.mpr (h.unused t ho)
    have := duo.count h.fit.run tx
    have := h.degree tk
    exact List.count_eq_zero.mp (by omega)
  have no := h.opt.no_pair (nonconstant h.inst (by omega)) h.basic.normal
  have nd : [i,j,u].Nodup := by simp [h.distinct]
  obtain ⟨m,hm,mx,mv,le⟩ := duo.clear run h.basic (varies_large ht (by omega)) fq fg h.sub nd
    (fun t ho hi => (none t ho hi).elim) (fun s hs =>
      duo.in_rows run h.basic no s hs fun t ho hi =>
        (none t ho (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,hs,hi⟩))).elim)
  have fit : Fit τ m := by
    refine ⟨ht,hm,?_⟩
    rw [mx,mv]
    intro t ho
    have hr : a t ∈ τ.Re := he.real.symm ▸ h.outside hw ho
    exact atom_iff.mpr (.inr ⟨_,ht.pre.realSub _ hr,
      (h.reads _ (mem_omit.mp ho).1).2.restrict sub⟩)
  have := he.rank
  have := h.lowerIH.large fit (by omega) (by omega)
  have := h.price
  rw [h.row.length_eq,h.partner.length_eq] at le
  simp only [List.length_cons,List.length_nil] at le
  omega

#print axioms impossible

end SharedThree

end KnuthNet
