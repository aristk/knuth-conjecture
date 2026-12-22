import KnuthConjecture.Network.HeavyFrame

set_option autoImplicit false

/-! # Supplying the unread parity on the outside section -/

namespace KnuthNet.Heavy

open KnuthMatrix KnuthChart KnuthEquality Restriction TableSearch

variable {σ τ ρ : State145} {n : Net} {a : Nat → Nat} {W T R : List Nat}
    {u q s d o : Nat} {v : Values} {G : Program}

theorem parity_read (H : Unfolded σ n a G v o) (read : s ∈ n.X)
    (h : Outside σ ρ W u (a q) (a s)) (hs : Merged σ τ W u (a q) (a s))
    (hr : Relates τ (a s :: R)) {b : Bool} {l : Nat → Quint → Bool}
    {row : Quint → Bits} (valid : ∀ t, ρ.Dom (row t))
    (showL : ∀ t, ∀ i ∈ R, oriented ρ b (row t) i = l i t) :
    ∃ p, ∀ t, v (row t) s = xor p (product false (R.map l) t) := by
  have eq : Same ρ.Dom (coord (a s)) (fun x => parityOver R (oriented ρ b x)) := by
    apply Same.of_diff
    intro x hx y hy
    have hz := hs.cut.shift.mpr (h.cut.shift.mp (difference_direction hx hy))
    rw [← parityOver_xor]
    have same : (fun i => xor (oriented ρ b x i) (oriented ρ b y i)) = xorDir x y := by
      funext i
      unfold oriented signBit xorDir
      rw [xor_exchange,Bool.xor_self,Bool.false_xor,xor_exchange,Bool.xor_self,Bool.false_xor]
    rw [same]
    exact bxor_false145 (hr.direction hz)
  obtain ⟨p,hp⟩ := (((H.value s read).restrict h.cut.sub).trans eq).phase
  refine ⟨p,fun t => ?_⟩
  rw [product_map,Bool.false_xor,← par_congr (show ∀ i ∈ R, oriented ρ b (row t) i =
    (fun j => l j t) i from showL t)]
  exact hp _ (valid t)

theorem signed_five (tr : ReadTriangle σ n a W u q s) (H : Unfolded σ n a G v o)
    (h : Outside σ ρ W u (a q) (a s)) (hs : Merged σ τ W u (a q) (a s)) (hb : Balanced τ)
    (hd : ρ.Fp.length = 5) (perm : W.Perm T) (len : T.length = 5)
    (hr : Relates τ (a s :: T.take d))
    (ord : (((n.X.erase q).erase s).map a).Perm R) (sub : R ⊆ T) :
    ∃ L, L ⊆ quint ∧ Nonempty (Model ρ.Dom (target ρ) v (n.X.erase q) outside (parity d :: L)) := by
  have pm : ρ.Re.Perm T := h.real.symm ▸ perm
  obtain ⟨b,c,hc⟩ := orientation ρ
  have card : ρ.Re.length = ρ.Fp.length := pm.length_eq.trans (len.trans hd.symm)
  have one : c = true := by
    cases c
    · exact (h.not_balanced hs hb (independent_balanced h.clean card hc.zero)).elim
    rfl
  subst c
  obtain ⟨l,hl⟩ := index_list (V := quint) (pm.nodup_iff.mp h.clean.normal.Renodup)
    (by rw [len];rfl)
  let B := (n.X.erase q).erase s
  have read (j) (hj : j ∈ B) : a j ∈ ρ.Re ∧ Same ρ.Dom (wire v j) (coord (a j)) :=
    ⟨pm.symm.subset (sub (ord.subset (List.mem_map_of_mem hj))),
      (H.value _ (List.erase_subset (List.erase_subset hj))).restrict h.cut.sub⟩
  have free := FreeOn.of_span h.clean card (fun _ hz => hz.zero_of_real h.clean)
  have ex (t : Quint) : ∃ x, ρ.Dom x ∧ ∀ j ∈ ρ.Re, oriented ρ b x j = l j t :=
    free.oriented b _
  let row t := (ex t).choose
  have valid t : ρ.Dom (row t) := (ex t).choose_spec.1
  have showL t : ∀ i ∈ ρ.Re, oriented ρ b (row t) i = l i t := (ex t).choose_spec.2
  have right := (List.mem_erase_of_ne tr.ne).mpr tr.right
  let label (j) := if j = s then parity d else l (a j)
  have pmL : quint.Perm (ρ.Re.map l) := hl ▸ (pm.map l).symm
  have data : (R.map l).Perm (B.map label) := by
    apply (ord.map l).symm.trans
    rw [List.map_map]
    exact List.Perm.of_eq (List.map_congr_left (fun i hi =>
      (ite_eq_right ((H.active.nd.erase q).mem_erase_iff.mp hi).1).symm))
  refine ⟨R.map l,hl ▸ List.map_subset _ sub,⟨row,valid,label,?_,?_,false,?_⟩⟩
  · apply List.Perm.trans _ ((List.perm_cons_erase right).map label).symm
    rw [List.map_cons,show label s = parity d from ite_eq_left rfl]
    exact data.cons _
  · intro j hj
    by_cases e : j = s
    · subst j
      have par := parity_read H tr.right h hs hr valid (b := b) (l := l)
        (fun t _ hi => showL t _ (pm.symm.subset (List.mem_of_mem_take hi)))
      rw [List.map_take,hl] at par
      rw [show label s = parity d from ite_eq_left rfl]
      exact par
    obtain ⟨real,same⟩ := read j ((H.active.nd.erase q).mem_erase_iff.mpr ⟨e,hj⟩)
    obtain ⟨p,hp⟩ := same.phase
    refine ⟨xor p (xor b (ρ.sign (a j))),fun t => ?_⟩
    change wire v j (row t) = xor _ (label j t)
    rw [hp _ (valid t),show label j = l (a j) from ite_eq_right e,← showL _ _ real]
    simp [coord,oriented,signBit,xorDir,Bool.xor_left_comm]
  intro t
  apply Bool.eq_iff_iff.mpr
  rw [hc.target (inst11_of_inst37 h.clean),Bool.false_xor,outside,sumTest,decide_eq_true_eq,
    sum_map_perm_int145 _ pmL,List.map_map]
  rw [List.map_congr_left (fun j hj => congrArg signZ (showL t j hj))]
  rfl

end KnuthNet.Heavy
