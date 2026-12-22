import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.Triad

set_option autoImplicit false

/-! # The gate compares three signed literals -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

variable {z w : Nat} {c : Bool}

def allThree (σ : State145) (i j k : Nat) (w : Bits) : Bool :=
  (signBit σ w i == signBit σ w j) && (signBit σ w i == signBit σ w k)

theorem Duo.op (h : Duo n g i j r s K) {v : Values} :
    g.ok D v ↔ Op D true (wire v i) (wire v j) (wire v g.dst) := by
  unfold Box.ok
  rw [h.gate.conj]
  rcases Box.ports h.one h.two h.ne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Iff.rfl
  exact ⟨Op.swap,Op.swap⟩

theorem Duo.sole (h : Duo n g i j r s K) : Sole n.G n.o j g :=
  sole_of_count h.gate.gate h.two
    ((count_ports (h.gate.mem h.two) _ _).symm.trans h.right.port)

namespace Triad
variable (h : Triad σ n a q l g i j r s K x y z)
include h

theorem logic : Same σ.Dom (n.port g.dst) (allThree σ (a x) (a y) (a z)) := by
  have he := h.ends.op.mp (h.opt.run.sound g h.ends.gate.gate)
  simp only [Op,ite_true] at he
  obtain ⟨c,d,hc⟩ := he
  obtain ⟨e,he⟩ := hc.phase
  have f := h.signed (c := c) h.center h.left h.first (by
    refine ⟨e,fun w hw eq => ?_⟩
    simpa [wire,eq] using he w hw)
  have f' := h.toPaidDuo.swap.signed (c := d) h.center h.right h.second (by
    refine ⟨e,fun w hw eq => ?_⟩
    simpa [wire,eq] using he w hw)
  exact hc.trans (Same.of_eq (by intro w hw; simp only [wire,f _ hw,f' _ hw,allThree]))

theorem turned :
    g.ok σ.Dom (extend n.v j (fun u => xor (n.v u y) (n.v u z))) := by
  let v := extend n.v j (fun u => xor (n.v u y) (n.v u z))
  have gd : g.dst ≠ j := fun e => h.opt.run.chain.sep (h.ends.gate.mem h.ends.two)
    (mem_ids.mpr ⟨_,h.ends.gate.gate,e⟩)
  have h1 : wire v i = n.port i := by funext u; simp [v,wire,extend,h.ends.ne,Net.port]
  have h2 : wire v j = fun u => xor (n.v u y) (n.v u z) := by funext u; simp [v,wire,extend]
  have h3 : wire v g.dst = n.port g.dst := by funext u; simp [v,wire,extend,gd,Net.port]
  apply h.ends.op.mpr
  rw [h1,h2,h3]
  have same (u) (hu : u ∈ n.X.erase q) : Same σ.Dom (n.port u) (fun w => signBit σ w (a u)) :=
    (h.reads _ hu).2.trans (Same.of_phase (b := σ.sign (a u))
      (fun w _ => by simp [coord,signBit,xorDir]))
  have xy := (h.signal h.first).trans ((same _ h.cx).xor (same _ h.ly))
  have yz := (same _ h.ly).xor (same _ h.swap.ly)
  refine Op.congr (f := fun u => xor (signBit σ u (a x)) (signBit σ u (a y)))
    (g := fun u => xor (signBit σ u (a y)) (signBit σ u (a z))) ?_ xy yz h.logic
  simp only [Op,ite_true]
  refine ⟨true,true,Same.of_eq (fun w _ => ?_)⟩
  unfold allThree
  simp only [Bool.true_xor, xor_test]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h,k⟩ => ⟨h,h.symm.trans k⟩, fun ⟨h,k⟩ => ⟨h,h.trans k⟩⟩

theorem rotated : ∃ m, Runs σ.Dom (target σ) m ∧ m.price = n.price ∧ m.X = n.X ∧
    (∀ u ∈ n.X, m.port u = n.port u) ∧ m.d y = n.d y + 1 := by
  let v := extend n.v j (fun u => xor (n.v u y) (n.v u z))
  let m := {n with R := [j,y,z] :: r :: K, v := v}
  have run := h.opt.run
  have jm := h.ends.right.aux
  have jn : j ∉ r := h.ends.left.separate run jm h.ends.right.single h.ends.ne
  have keep (u) (e : u ≠ j) : wire v u = wire n.v u := by funext u; simp [v,wire,extend,e]
  have aux (u) (he : u ∈ n.X) := run.lin.sep he jm
  have sq : Square n.Y m.R := by
    have old := run.lin.square.perm h.ends.swap.perm
    refine ⟨old.cols,old.size,?_⟩
    intro w hw e
    apply old.det w hw
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have he := e _ List.mem_cons_self
      rw [par_perm h.second]
      simp only [parityOver,List.foldr_cons,List.foldr_nil,hw _ (run.lin.avoid h.center),
        hw _ (run.lin.avoid h.left),hw _ (run.lin.avoid h.right)] at he ⊢
      exact he
    exact e _ (List.mem_cons_of_mem _ ha)
  have lin : Lin n.X n.Y m.R n.P := by
    refine ⟨run.lin.names,?_,run.lin.ports,sq⟩
    intro u hu
    rw [show m.R = [j,y,z]::r::K from rfl,List.flatten_cons] at hu
    rcases List.mem_append.mp hu with hm | hm
    · simp at hm
      rcases hm with rfl | rfl | rfl
      · exact List.mem_append_right _ jm
      · exact List.mem_append_left _ h.left
      exact List.mem_append_left _ h.right
    apply run.lin.rows
    exact h.ends.swap.perm.flatten.mem_iff.mpr (by rw [List.flatten_cons];exact List.mem_append_right _ hm)
  have hd (g : Box) (hg : g ∈ n.G) : g.dst ≠ j :=
    fun e => run.chain.sep (h.ends.gate.mem h.ends.two) (mem_ids.mpr ⟨_,hg,e⟩)
  refine ⟨m,⟨lin,?_,?_,run.chain,?_,?_⟩,?_,rfl,fun _ e => keep _ (aux _ e),?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨false,fun u _ => ?_⟩
      simp [par,parityOver,v,m,extend,aux _ h.left,aux _ h.right]
    have hm : a ∈ n.R := h.ends.swap.perm.mem_iff.mpr (List.mem_cons_of_mem _ ha)
    have no : j ∉ a := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact jn
      exact fun he => h.ends.tail.2 (List.mem_flatten.mpr ⟨_,ha,he⟩)
    exact (Same.parity (fun u hu => Same.of_eq (fun w _ =>
      congrFun (keep u (fun e => no (e ▸ hu))) w))).fixed (run.holds a hm)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_refl 3
    exact run.wide _ (h.ends.swap.perm.mem_iff.mpr (List.mem_cons_of_mem _ ha))
  · intro b hb
    by_cases ne : b = g
    · subst b; exact h.turned
    have no := h.ends.sole.only b hb
    change b.ok σ.Dom v
    unfold Box.ok
    rw [keep _ (fun e : b.a = j => ne (no (.inl e.symm))),
      keep _ (fun e : b.b = j => ne (no (.inr e.symm))),keep _ (hd b hb)]
    exact run.sound _ hb
  · change Same _ _ (wire v n.o)
    rw [keep _ h.ends.sole.out.symm]
    exact run.result
  · unfold Net.price Net.gates
    rw [h.ends.swap.perm.flatten.length_eq,h.ends.swap.perm.length_eq]
    simp only [m,List.flatten_cons,List.length_append,h.swap.short,List.length_cons,List.length_nil]
  change (([j,y,z]::r::K).flatten ++ n.P).count y = n.d y + 1
  rw [Net.d,Net.L,(h.ends.swap.perm.flatten.append_right _).count_eq]
  simp only [List.flatten_cons,List.count_append,h.second.count_eq,List.count_cons,List.count_nil]
  simp [h.names.1,h.names.2.2.symm,(aux _ h.left).symm]
  omega

#print axioms rotated
theorem private_left : n.d y = 1 := by
  obtain ⟨m,run,price,X,hv,hd⟩ := h.rotated
  have gr := h.grant.keep run (fun _ e => X ▸ e) (fun u e => hv _ (X ▸ e))
  have opt : Opt σ.Dom (target σ) (Allowed σ l) m :=
    ⟨run,gr.sources,fun k r s => price.symm ▸ h.opt.low k r s⟩
  obtain ⟨k,ok,bk,pk,xk,vk,gk,ok',_,ck⟩ := opt.tidy_with h.varies run.holds
  have hk := h.transfer ok bk (xk.trans X) (pk.trans price) (by
    intro u hu;rw [Net.port,vk];exact hv _ hu)
  have ym : y ∈ m.X := X.symm ▸ h.left
  have eq : k.d y = m.d y := by
    rw [Net.d,Net.d,Net.L,Net.L,List.count_append,List.count_append,ck y ym,Net.P,Net.P,Net.U,Net.U,
      count_ports (List.mem_append_left k.Y (xk.symm ▸ ym : y ∈ k.X)),count_ports (List.mem_append_left m.Y ym),gk,ok']
  have := hk.degree ((xk.trans X).symm ▸ h.ly : y ∈ k.X.erase q)
  have := h.degree h.ly
  omega

theorem unused (t) (ht : t ∈ [x,y,z]) : t ∉ Duo.rest n i j K := by
  simp at ht
  rcases ht with rfl | rfl | rfl
  · exact h.center_used.2
  · have := h.ends.count h.opt.run h.left
    have := h.private_left
    have := List.count_pos_iff.mpr (show t ∈ r from h.first.mem_iff.mpr (by simp))
    exact List.count_eq_zero.mp (by omega)
  have := h.ends.count h.opt.run h.right
  have := h.swap.private_left
  have := List.count_pos_iff.mpr (show t ∈ s from h.second.mem_iff.mpr (by simp))
  exact List.count_eq_zero.mp (by omega)

#print axioms private_left

end Triad
end KnuthNet
