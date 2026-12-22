import KnuthConjecture.Network.SwitchFormula

set_option autoImplicit false

/-! # Excluding the positive quartet -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {x y z : Bits} {q i j p : Nat} {t : Sig}
    {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {H : Program} {y₁ y₂ e₁ e₂ : Nat}
    {δ ε θ ν : Bool} {M : Box} {y₀ : Nat} {α₁ β₁ γ₁ : Bool}

theorem _root_.KnuthChart.FullFace.inherit_flip (f : FullFace σ τ t b)
    (hf : FlipPair τ i j) : FlipPair σ i j := by
  obtain ⟨z,hz,zi,zj,rest⟩ := hf
  exact ⟨z,hz.lift f.sub.dom,zi,zj,fun l hl => rest _ (f.perm.mem_iff.mp hl)⟩

private theorem covers_three {x y z u i j : Nat}
    (hu : u ∈ [x,y,z]) (hi : i ∈ [x,y,z]) (hj : j ∈ [x,y,z])
    (hd : [u,i,j].Nodup) (v : Bits) :
    xor (xor (v x) (v y)) (v z) = xor (v u) (xor (v i) (v j)) := by
  have perm : [u,i,j].Perm [x,y,z] := perm_of_nodup_subset145 _ _ hd (by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl <;> assumption) (by simp)
  have e := par_perm perm v
  simpa [parityOver,Bool.xor_assoc] using e.symm

theorem _root_.KnuthChart.FullFace.positive_free (f : FullFace σ τ t b)
    (hf : IndependentFour τ u i j w) (hp : p ∈ σ.Fp)
    (pos : Comparison.reversed σ p u i j w = false) : ¬FourAt σ w := by
  obtain ⟨W,hw⟩ := hf.group
  have hn := hw.nodup_iff.mp f.clean.normal.Renodup
  have sub (l) (hl : l ∈ [u,i,j,w]) := f.perm.mem_iff.mpr (hw.mem_iff.mpr
    (show l ∈ u::i::j::w::W by simp at hl ⊢;grind))
  simp at hn
  rintro ⟨x,hx,y,hy,z,hz,eq⟩
  have mem (l) (pair : FlipPair σ w l) : l ∈ [x,y,z] := by
    obtain ⟨v,hv,vw,_,rest⟩ := pair
    apply Classical.byContradiction
    intro no
    have zero {r} (hr : r ∈ σ.S.erase w) (hr' : r ∈ [x,y,z]) : v r = false := by
      obtain ⟨ne,hm⟩ := f.inst.normal.Snodup.mem_erase_iff.mp hr
      exact rest _ (real_of_mem f.inst hm) ne (fun e => no (e ▸ hr'))
    have hh := hv.preserved (linear_xor (linear_xor (boolLinear_pair114 x y)
      (coordinateEvaluation_boolLinear z)) (coordinateEvaluation_boolLinear w)) (by
        intro q hq
        change xor (xor (xor (σ.dir q x) (σ.dir q y)) (σ.dir q z)) (σ.dir q w) = false
        rw [eq q hq,Bool.xor_self])
    change xor (xor (xor (v x) (v y)) (v z)) (v w) = false at hh
    simp [zero hx (by simp),zero hy (by simp),zero hz (by simp),vw] at hh
  have pair := f.inherit_flip hf.third
  have hi := mem i (pair.join (f.inherit_flip hf.left) (sub w (by simp)) (sub i (by simp))
    (by grind) (by grind) (by grind))
  have hj := mem j (pair.join (f.inherit_flip hf.right) (sub w (by simp)) (sub j (by simp))
    (by grind) (by grind) (by grind))
  have he := (covers_three (mem _ pair) hi hj (by simp;grind) (σ.dir p)).symm.trans (eq p hp)
  simp [Comparison.reversed,← he,Bool.xor_comm,Bool.xor_left_comm] at pos

theorem Equality.repeated_four (he : Equality σ n a) (ih : Below Sharp σ)
    (big : 22 ≤ phi11 σ) (hb : Balanced σ) (hi : i ∈ n.X) (hd : 2 ≤ n.d i)
    (andI : AndInput n i) : FourAt σ (a i) := by
  obtain ⟨g,hg,hc,gi⟩ := andI
  obtain ⟨p,hp⟩ := he.reads.primary he.inst he.opt he.basic hi
  obtain ⟨b,hb'⟩ := hp.blocking_side hg hc gi
  have free := balanced_free he.fit.inst hb
  have cut := (isolated_of_free free hp.real).primary he.inst hp.real (by omega) hp.pivot hp.odd b
  have := cut.price
  obtain ⟨m,hm,fee⟩ := hp.block_repeated hg hd (by omega) hb'
  apply Classical.byContradiction
  intro no
  have hy : ¬Balanced (cut11 σ (input11 (a i)) p b) := by
    intro hy
    have := hy.1
    rw [primary_coefficient he.fit.inst hp.real hp.pivot hp.odd] at this
    have h0 := hb.1
    cases b <;> cases hj : σ.sign (a i) <;> simp [wt37,signZ,hj] at this <;> omega
  have := ih _ cut.clean (Nat.le_of_eq cut.rank) (by omega)
    ((primary_triangle he.inst free hp.real hp.pivot hp.odd b).mpr no) hy _ hm
  have := he.price
  omega

/-! ## The positive product would create a second read at a direct AND port -/

theorem mixBit.linear (σ : State145) (i j : Nat) :
    Same σ.Dom (mixBit σ i j) (xor11 i j) :=
  Same.of_phase (b := xor (σ.sign i) (σ.sign j)) (fun _ _ => by
    simp [mixBit,signBit,xorDir,xor11,Bool.xor_comm,Bool.xor_left_comm])

namespace SwitchCore
variable (h : SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε)
include h

theorem sign_product (hx : σ.Dom x) :
    signBit σ x u =
      fourth (if t x = b then true else Comparison.reversed σ p u (a i) (a j) (a w))
        (signBit σ x (a i)) (signBit σ x (a j)) (signBit σ x (a w)) := by
  split
  next tx =>
    have hh := h.four.fourth_eq ((h.face.dom _).mpr ⟨hx,tx⟩)
    obtain ⟨W,hw⟩ := h.four.group
    have eq (l) (hl : l ∈ u::a i::a j::a w::W) :
        signBit τ x l = signBit σ x l := by simp [signBit,xorDir,h.face.signs _ (hw.mem_iff.mpr hl)]
    rwa [eq u (by simp),eq (a i) (by simp),eq (a j) (by simp),eq (a w) (by simp)] at hh
  next tx => exact h.face.opposite_fourth h.linear h.pivot h.odd h.four hx (Bool.eq_not_of_ne tx)

theorem product_pair (pos : Comparison.reversed σ p u (a i) (a j) (a w) = false) :
    Same σ.Dom (fun x => xor (mixBit σ (a j) (a w) x) (t x)) (mixBit σ u (a i)) := by
  apply Same.of_phase (b := !b)
  intro x hx
  have eq := h.sign_product hx
  rw [pos] at eq
  simp only [mixBit,eq,fourth]
  cases b <;> cases t x <;> simp [Bool.xor_comm]

theorem on_pair (pos : Comparison.reversed σ p u (a i) (a j) (a w) = false)
    (hs : Same (cut11 σ t p (!b)).Dom (n.port e) (mixBit σ (a j) (a w))) :
    Colliding σ n e ∧ OnLevel σ.Dom (n.port q) (n.port e) (par n.v [j,w]) := by
  let L := mixBit σ (a j) (a w)
  have he : Affine σ.Dom (n.port e) := h.opt.affine _ (List.mem_append_right _ h.aux_e)
  have pair : Same σ.Dom (n.port e) L ∨
      Same σ.Dom (n.port e) (fun x => xor (L x) (t x)) := by
    rcases Affine.on_half h.linear (he.xor (mixBit.affine _ _ _)) h.fit.inst h.pivot h.odd hs with hf|hf
    · exact .inl hf
    obtain ⟨d,hd⟩ := hf.phase
    right
    apply Same.of_phase (b := d)
    intro x hx
    have heq : xor (n.port e x) (L x) = xor d (t x) := hd _ hx
    rw [← Bool.xor_left_inj (z := L x),heq]
    simp [Bool.xor_left_comm,Bool.xor_comm]
  constructor
  · have old {i} (hi : i ∈ n.X.map a) := h.read_real hi
    rcases pair with pair|pair
    · exact ⟨_,old (List.mem_map_of_mem (h.old h.sel.left)),
        _,old (List.mem_map_of_mem (h.old h.sel.right)),pair.trans (mixBit.linear _ _ _)⟩
    obtain ⟨W,hw⟩ := h.four.group
    exact ⟨_,h.face.old _ (hw.mem_iff.mpr List.mem_cons_self),
      _,old (List.mem_map_of_mem (h.old h.sel.input)),(pair.trans (h.product_pair pos)).trans
        (mixBit.linear _ _ _)⟩
  have read : Same σ.Dom (par n.v [j,w]) L := by
    have hv := (h.real_bit h.sel.left false).xor (h.real_bit h.sel.right false)
    simp only [phaseBit,Bool.false_xor] at hv
    have eq : par n.v [j,w] = (fun x => xor (n.port j x) (n.port w x)) := by
      funext x;simp [par,parityOver,Net.port,wire]
    rw [eq]
    exact hv
  intro x y hx hy eq
  rw [read.diff hx hy]
  rcases pair with pair|pair
  · exact pair.diff hx hy
  rw [pair.diff hx hy,h.value.symm.agree hx hy eq]
  simp [Bool.xor_comm,Bool.xor_left_comm]

end SwitchCore

namespace SwitchFormula
variable (h : SwitchFormula σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂
  α₁ β₁ γ₁ θ ν)
include h

theorem negative : Comparison.reversed σ p u (a i) (a j) (a w) = true := by
  cases pos : Comparison.reversed σ p u (a i) (a j) (a w)
  case true => rfl
  exfalso
  obtain ⟨eq,s,hv⟩ := h.positive pos
  have hs : Same (cut11 σ t p (!b)).Dom (n.port e) (mixBit σ (a j) (a w)) := by
    cases s
    · obtain ⟨x,y,hx,hy,tx,ty,diff⟩ := h.varies_partner h.ge h.ne
      have ex := hv _ hx tx
      have ey := hv _ hy ty
      simp only [gateSignal,Bool.false_and,Bool.xor_false] at ex ey
      exact (diff (Bool.xor_right_inj.mp (ex.trans ey.symm))).elim
    apply Same.of_phase (b := xor ε (!α₁))
    intro x hx
    obtain ⟨hx,tx⟩ := (cut_dom11 h.fit.inst h.linear h.pivot h.odd (!b) _).mp hx
    have val := hv _ hx tx
    simp only [gateSignal,Bool.true_and] at val
    rw [Bool.xor_assoc,← val];simp [Net.port,wire]
  obtain ⟨collide,level⟩ := h.on_pair pos hs
  obtain ⟨r,pe⟩ := h.private_sum h.aux_e ⟨_,h.gate,h.conj,h.ge⟩ collide
  have pg : PrivateGate σ n a q g e r := ⟨h.toMainCase,h.front,h.arg,h.ge,h.ne.symm,pe⟩
  have hj := h.old h.sel.left
  have hw := h.old h.sel.right
  have sub : [j,w] ⊆ n.U := by simp [Net.U,hj,hw]
  have off : e ∉ [j,w] := by simp [(h.fit.run.lin.sep hj pe.aux).symm,(h.fit.run.lin.sep hw pe.aux).symm]
  obtain ⟨_,m',hm,_,gl⟩ := pg.reprice sub off level (h.basic.normal.wide _ pe.row)
  have wm : w ∈ m'.X := gl.inputs.symm ▸ hw
  obtain ⟨D,hd,conj,dw⟩ : AndInput n w := eq ▸ h.and_drive h.bK h.sel.second
  have deg := (h.ports h.balance _ hd conj _ hw dw).1
  have nr : w ∉ r := fun hv => (Net.private_reader hw deg hd dw).1 (List.mem_flatten.mpr ⟨_,pe.row,hv⟩)
  have := pg.higher gl (List.mem_append_left _ wm) (by simp) nr
  exact h.face.positive_free h.four h.pivot pos
    (hm.repeated_four h.below.sharp h.big h.balance wm (by omega) ⟨_,gl.gates.symm ▸ hd,conj,dw⟩)

end SwitchFormula

end KnuthNet
