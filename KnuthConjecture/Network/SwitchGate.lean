import KnuthConjecture.Network.SwitchValue

set_option autoImplicit false

/-! # Removing a switch whose closed side ignores the selected bit -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {c : Nat} {s : Row} {T : Box}

theorem RowPair.discard_switch (h : RowPair σ n a q i j r p)
    (hi : n.d i = 2) (hj : n.d j = 1) (hg : g ∈ n.G) (gc : g.reads c)
    (ci : c ≠ i) (cj : c ≠ j) (cu : c ∈ n.U) (once : (refs n.G n.o).count g.dst = 1)
    (ht : T ∈ n.G) (ti : T.reads i) (tg : T.reads g.dst) (lin : T.conj = false)
    (e : Bits → Bits) (d : Bool)
    (how : ∀ v, σ.Dom v → σ.Dom (e v) ∧ target σ v = target σ (e v) ∧
      (∀ t ∈ n.X, t ≠ i → t ≠ j → n.v v t = n.v (e v) t) ∧ n.v v q = n.v (e v) q ∧
      xor (n.v (e v) i) (n.v (e v) g.dst) = xor (n.v v i) (xor d (n.v v c)))
    (stay : ∀ v, σ.Dom v → n.v v c = n.v (e v) c) : False := by
  let v : Values := fun x t => if t = i ∨ t = j then n.v x t else
    if t = g.dst then xor d (n.v x c) else n.v (e x) t
  let B : Box := ⟨g.dst,c,c,true⟩
  have run := h.fit.run
  have samp := run.sample e (fun x hx => (how _ hx).1) (s := target σ) (fun x hx => (how _ hx).2.1)
  have aux := h.turn.run run
  have xi : i ∈ (n.turn q r).X := List.mem_cons_of_mem _ h.left
  have xj : j ∈ (n.turn q r).X := List.mem_cons_of_mem _ h.right
  have di := h.turn.one h.basic i (List.mem_append_left _ h.left) h.ir
  have dj := h.turn.one h.basic j (List.mem_append_left _ h.right) h.jr
  obtain ⟨ir,si⟩ := Net.private_reader xi (by omega) ht ti
  have never : j ∉ (n.turn q r).L := List.count_eq_zero.mp
    (show (n.turn q r).d j = 0 by omega)
  have jr : j ∉ (n.turn q r).R.flatten := fun hj => never (List.mem_append_left _ hj)
  have stop : j ∉ refs n.G n.o := fun e => never (List.mem_append_right _
    (mem_ports.mpr ⟨e,List.mem_append_left _ xj⟩))
  have sg := sole_of_count ht tg once
  have sep (t) (ht : t ∈ n.U) : t ≠ g.dst := fun e =>
    run.chain.sep ht (mem_ids.mpr ⟨_,hg,e.symm⟩)
  have gi := (sep _ (List.mem_append_left _ h.left)).symm
  have gj := (sep _ (List.mem_append_left _ h.right)).symm
  have vi : wire v i = n.port i := by funext x;simp [wire,v,Net.port]
  have vj : wire v j = n.port j := by funext x;simp [wire,v,Net.port]
  have vg : wire v g.dst = fun x => xor d (n.v x c) := by funext x;simp [wire,v,gi,gj]
  have keep (t) (a : t ≠ i) (b : t ≠ j) (c : t ≠ g.dst) : wire v t = wire (n.v ∘ e) t := by
    funext x;simp [v,a,b,c,wire]
  have src (t) (ht : t ∈ n.X) : Same σ.Dom (wire v t) (n.port t) := by
    by_cases a : t = i
    · rw [a,vi];exact Same.refl _ _
    by_cases b : t = j
    · rw [b,vj];exact Same.refl _ _
    rw [keep t a b (sep _ (List.mem_append_left _ ht))]
    exact Same.of_eq (fun _ hx => ((how _ hx).2.2.1 _ ht a b).symm)
  obtain ⟨G,J,hp,he,hc⟩ := run.chain.retarget (r := B) hg rfl (.inr gc) (.inr gc)
  let m := {n with G := G, v := v}
  have good : Runs σ.Dom (target σ) m := by
    refine ⟨run.lin.program_ports _ _,?_,run.wide,hc,?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp ((List.perm_cons_erase h.turn.row).mem_iff.mp hs) with eq | hs
      · subst s
        have hq : Same σ.Dom (wire v q) (n.port q) := by
          rw [keep q (run.lin.sep h.left h.turn.aux).symm (run.lin.sep h.right h.turn.aux).symm
            (sep _ (List.mem_append_right _ h.turn.aux))]
          exact Same.of_eq (fun _ hx => (how _ hx).2.2.2.1.symm)
        exact (run.holds.subset (S := [r]) (by simpa using h.turn.row)).congr (w := v) (by
          intro t hm
          have : t ∈ r := by simpa using hm
          rcases List.mem_cons.mp (h.row.mem_iff.mp this) with rfl | e
          · exact hq
          simp at e
          rcases e with rfl | rfl
          · exact src _ h.left
          exact src _ h.right) r List.mem_cons_self
      have eq : par v s = par (n.v ∘ e) s := by
        funext x
        apply par_congr
        intro t ht
        have me : t ∈ (n.turn q r).R.flatten := List.mem_flatten.mpr ⟨_,hs,ht⟩
        exact congrFun (keep _ (fun e => ir (e ▸ me)) (fun e => jr (e ▸ me))
          (sep t (h.turn.names.mem_iff.mpr (aux.lin.rows _ me)))) x
      change Fixed σ.Dom (par v s)
      rw [eq]
      exact samp.holds _ (List.mem_of_mem_erase hs)
    · intro l hl
      rcases List.mem_cons.mp (he.mem_iff.mp hl) with eq | hl
      · subst l
        change Op σ.Dom true (wire v c) (wire v c) (wire v g.dst)
        have vc : Same σ.Dom (wire v c) (n.port c) := by
          rw [keep c ci cj (sep _ cu)]
          exact Same.of_eq (fun _ hx => (stay _ hx).symm)
        refine Op.congr (f := n.port c) (g := n.port c) (k := n.port c) ?_
          vc vc ?_
        · exact ⟨false,false,Same.of_eq (by intro x _;simp)⟩
        rw [vg]
        exact Same.of_phase (b := d) (fun _ _ => rfl)
      have old := hp.mem_iff.mpr (List.mem_cons_of_mem _ hl)
      have fresh (x) (hx : x ∈ n.X) : l.dst ≠ x := fun e =>
        run.chain.sep (List.mem_append_left _ hx) (mem_ids.mpr ⟨_,old,e⟩)
      have ne : l.dst ≠ g.dst := fun e => (List.nodup_cons.mp
        ((hp.map Box.dst).nodup_iff.mp run.chain.nd)).1 (List.mem_map.mpr ⟨_,hl,e⟩)
      have op : l.ok σ.Dom (n.v ∘ e) := samp.sound l old
      change l.ok σ.Dom v
      rw [Box.ok,keep _ (fresh _ h.left) (fresh _ h.right) ne]
      by_cases eq : l = T
      · subst l
        rw [Box.ok,lin] at op
        rw [lin]
        apply Same.trans op
        apply Same.of_eq
        intro x hx
        have eq := (how _ hx).2.2.2.2
        rcases Box.inputs ti tg gi.symm with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
        · simpa [v,gi,gj,wire] using eq
        simpa [v,gi,gj,wire,Bool.xor_comm] using eq
      have arg (x) (hx : l.reads x) : wire v x = wire (n.v ∘ e) x :=
        keep _ (fun e => eq (si.only l old (e ▸ hx)))
          (fun e => stop (e ▸ hx.mem (box_refs old n.o).1 (box_refs old n.o).2))
          (fun e => eq (sg.only l old (e ▸ hx)))
      rw [arg _ (.inl rfl),arg _ (.inr rfl)]
      exact op
    · change Same σ.Dom _ (wire v n.o)
      rw [keep n.o si.out.symm (fun e => stop (e ▸ answer_ref n.G n.o)) sg.out.symm]
      exact samp.result
  have opt : Opt σ.Dom (target σ) (Input σ) m := by
    refine ⟨good,⟨fun t ht => ?_⟩,fun l hl src => ?_⟩
    · obtain ⟨u,hu,hu'⟩ := h.opt.src.input t ht
      exact ⟨_,hu,(src _ ht).trans hu'⟩
    have eq : m.price = n.price := by simp [m,Net.price,Net.gates,hp.length_eq,he.length_eq]
    rw [eq];exact h.opt.low _ hl src
  exact opt.different (nonconstant h.inst (by have := h.big;omega)) B (he.mem_iff.mpr List.mem_cons_self) rfl

namespace SumPartner
variable (h : SumPartner σ n a q i j r p b g c)
include h

theorem impossible_left (hi : n.d i = 2) (hj : n.d j = 1) : False := by
  obtain ⟨T,ht,ti,tg⟩ := h.meets hi hj
  obtain ⟨e,d,how⟩ := h.select
  exact h.toRowPair.discard_switch hi hj h.gate h.partner h.ci h.cj (List.mem_append_left _ h.input)
    h.budget.2 ht ti tg (h.linear_i ht ti) e d how (fun _ hx => (how _ hx).2.2.1 c h.input h.ci h.cj)

theorem impossible : False := by
  have := h.budget.1
  rcases h.repeat_one with hi | hj
  · exact h.impossible_left hi (by omega)
  exact h.flip_pair.impossible_left hj (by omega)

end SumPartner

#print axioms SumPartner.impossible
end KnuthNet
