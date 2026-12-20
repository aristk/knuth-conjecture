import KnuthConjecture.Network.TwoContacts
import KnuthConjecture.Network.TriplePrice

set_option autoImplicit false

/-! # Deleting three primary names and all four of their positions -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n : Net} {q i j : Nat} {s : Sig} {D : Domain} {M : List Nat}
  {σ τ : State145} {a : Nat → Nat} {u : Nat} {W : List Nat}

/-- Without tracking wires through normalization we can charge all
    primary positions even when some equations shrink to singletons. -/
theorem Runs.remove_inputs (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (hm : M ⊆ n.X) (hn : M.Nodup) (hf : ∀ i ∈ M, Fixed D (n.port i)) :
    ∃ m, Runs D s m ∧ m.X = omitNames M n.X ∧ m.v = n.v ∧
      m.price + M.length + (M.map n.d).sum ≤ n.price := by
  let R := n.R.map (omitNames M)
  let P := omitNames M n.P
  let X := omitNames M n.X
  have ha := h.lin.omit hm
  have hl : Lin X n.Y R P := by
    refine ⟨ha.names,ha.rows,?_,ha.square⟩
    intro i hi
    obtain ⟨hi,hni⟩ := mem_omit.mp hi
    rcases List.mem_append.mp (h.lin.ports _ hi) with hi | hi
    · exact List.mem_append_left _ (mem_omit.mpr ⟨hi,hni⟩)
    exact List.mem_append_right _ hi
  have he : R.flatten ++ P = omitNames M n.L := by
    unfold R P Net.L omitNames
    rw [flat_filter_names,List.filter_append]
  have hs : Solvent n.Y R P := by
    intro t ht
    rw [he,omitNames,count_filter_keep (by simp [show t ∉ M from fun e => h.lin.out ht (hm e)])]
    exact hb.normal.paid t ht
  have hv : Move D n.v n.X n.Y n.R n.P X n.Y R P := by
    refine ⟨hl,h.holds.drop hf,fun _ e => (mem_omit.mp e).1,fun _ e => e,?_⟩
    apply Routes.filter
    intro t _ e
    exact hf t (by simpa using e)
  obtain ⟨m,f,ht,hx,hc⟩ := h.move hb ho hv
  refine ⟨m,ht.run,hx,ht.val,?_⟩
  have h1 := hl.formula hs
  have h2 := h.lin.formula hb.normal.paid
  have h3 := length_omit_sub hm hn h.lin.inputs
  have h4 : (omitNames M n.L).length + (M.map n.d).sum = n.L.length := length_omit M n.L hn
  rw [← he,List.length_append,Net.L,List.length_append] at h4
  have h5 : R.length = n.R.length := List.length_map _
  change X.length + M.length = n.X.length at h3
  unfold Net.linearCost at hc
  omega

theorem TwoContacts.remove (h : TwoContacts n q i j) (hr : Runs D s n) (hb : Basic n)
    (ho : ¬Fixed D s) (ha : Same D (n.port i) (n.port q)) (hc : Same D (n.port j) (n.port q)) :
    ∃ m, Runs D s m ∧ m.X = omitNames [q,i,j] n.X ∧
      (∀ k ∈ m.X, m.port k = n.port k) ∧ m.price + 7 ≤ n.price := by
  obtain ⟨m,hm,hx,hv,hp⟩ := (h.shift_runs hr).remove_inputs ⟨hb.normal,hb.used,hb.live⟩ ho h.mem h.nd (shift_fixed ha hc)
  refine ⟨m,hm,hx,?_,?_⟩
  · intro k hk
    rw [Net.port,hv]
    rw [hx] at hk
    exact shift_other (mem_omit.mp hk).2
  change m.price + 3 + ([q,i,j].map n.d).sum ≤ n.price at hp
  simpa [h.twice,h.once,h.other,Nat.add_assoc] using hp

#print axioms TwoContacts.remove

theorem Face.product {k : Nat} {b : Bool} (h : Face σ τ (input11 k) b)
    (hd : Direct τ u i j) {ρ : State145} (he : EqualTriple σ ρ W u i j) :
    Same ρ.Dom (coord i) (coord k) ∧ Same ρ.Dom (coord j) (coord k) := by
  have eq (x y : Bits) (hx : ρ.Dom x) (hy : ρ.Dom y) :
      xor (x i) (y i) = xor (x k) (y k) ∧ xor (x j) (y j) = xor (x k) (y k) := by
    obtain ⟨hx',ha,hb⟩ := (he.dom x).mp hx
    obtain ⟨hy',ha',hb'⟩ := (he.dom y).mp hy
    have same (t) (ht : signBit σ x t = signBit σ x u)
        (ht' : signBit σ y t = signBit σ y u) : xor (x t) (y t) = xor (x u) (y u) := by
      have hh : xor (signBit σ x t) (signBit σ y t) = xor (signBit σ x u) (signBit σ y u) :=
        by rw [ht,ht']
      unfold signBit xorDir at hh
      simpa only [xor_exchange (σ.sign t) (x t) (σ.sign t) (y t),
        xor_exchange (σ.sign u) (x u) (σ.sign u) (y u),Bool.xor_self,Bool.false_xor] using hh
    have hf := h.frequency (h.old _ hd.rel.pair.left) (h.old _ hd.rel.pair.right)
      (h.old _ (hd.rel.real _ (by simp))) (fun _ hz =>
        hd.rel.pair.dir (coordinateEvaluation_boolLinear _) hz) (difference_direction hx' hy')
    unfold input11 xorDir at hf
    rw [same _ ha ha',same _ hb hb',Bool.xor_self] at hf
    have hu := bxor_false145 hf.symm
    exact ⟨(same _ ha ha').trans hu,(same _ hb hb').trans hu⟩
  exact ⟨Same.of_diff fun x hx y hy => (eq x y hx hy).1,
    Same.of_diff fun x hx y hy => (eq x y hx hy).2⟩

theorem Violation.no_contacts {b : Bool} (h : Violation σ n a) (hp : 22 ≤ phi11 σ)
    (hc : TwoContacts n q i j) (hf : Face σ τ (input11 (a q)) b)
    (hg : Direct τ u (a i) (a j)) (hu : u ∉ n.X.map a) : False := by
  have hm := hf.mobile hg
  obtain ⟨hu',hi,hj⟩ := hm.real
  obtain ⟨ei,ej,eij⟩ := hm.distinct
  have hi' := (List.mem_erase_of_ne ei).mpr hi
  have hj' := (List.mem_erase_of_ne eij.symm).mpr ((List.mem_erase_of_ne ej).mpr hj)
  let W := ((σ.Re.erase u).erase (a i)).erase (a j)
  have hw : σ.Re.Perm (u::a i::a j::W) := (List.perm_cons_erase hu').trans
    (((List.perm_cons_erase hi').trans ((List.perm_cons_erase hj').cons _)).cons _)
  have hq := hc.mem (by simp : q ∈ [q,i,j])
  have k : a q ∈ W := by
    apply (List.mem_erase_of_ne (hf.outside hg.rel.pair.right).symm).mpr
    apply (List.mem_erase_of_ne (hf.outside hg.rel.pair.left).symm).mpr
    apply (List.mem_erase_of_ne (hf.outside (hg.rel.real _ (by simp : u ∈ [u,a i,a j]))).symm).mpr
    exact real_of_mem h.inst (h.reads _ hq).1
  obtain ⟨ρ,he⟩ := hf.equalize (by omega) hg hw (fun _ _ ho => ho _ k)
  obtain ⟨ha,hb⟩ := Face.product hf hg he
  have hd (x) (hx : ρ.Dom x) := ((he.dom x).mp hx).1
  have run := (h.opt.run.restrict hd).target (Same.of_eq he.answer)
  have read (t) (ht : t ∈ n.X) := (h.reads t ht).2.restrict hd
  have hv := he.price
  obtain ⟨m,hr,hx,hm,hl⟩ := hc.remove run h.basic (nonconstant he.clean (by omega))
    ((read i (hc.mem (by simp))).trans (ha.trans (read q hq).symm))
    ((read j (hc.mem (by simp))).trans (hb.trans (read q hq).symm))
  have fit : Fit ρ m := by
    refine ⟨inst11_of_inst37 he.clean,hr,?_⟩
    intro t ht
    have ht' := ht
    rw [hx] at ht'
    obtain ⟨htx,htn⟩ := mem_omit.mp ht'
    have hne (r) (he : r ∈ [q,i,j]) : a t ≠ a r := fun eq =>
      htn ((h.reads.injective h.opt (nonconstant h.inst (by omega)) htx (hc.mem he) eq).symm ▸ he)
    have mem : a t ∈ W := by
      apply (List.mem_erase_of_ne (hne _ (by simp : j ∈ [q,i,j]))).mpr
      apply (List.mem_erase_of_ne (hne _ (by simp : i ∈ [q,i,j]))).mpr
      apply (List.mem_erase_of_ne (fun eq : a t = u => hu (List.mem_map.mpr ⟨_,htx,eq⟩))).mpr
      exact real_of_mem h.inst (h.reads _ htx).1
    refine atom_iff.mpr (.inr ⟨a t,he.clean.normal.realSub _ (he.real.symm ▸ mem),?_⟩)
    change Same ρ.Dom (m.port t) _
    rw [hm t ht]
    exact read _ htx
  have := he.rank
  have := h.below.large fit (by omega) (by omega)
  have := h.bad
  omega

#print axioms Violation.no_contacts

end KnuthNet
