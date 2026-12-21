import KnuthConjecture.Network.FreeRowCut

set_option autoImplicit false

/-! # A singly blocked ordinary gate during a linear restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

theorem Lin.finish {X Y : List Nat} {v : Values} {G : Program} {o : Nat}
    (h : Lin X Y R []) (hv : Holds D v R) (hw : ∀ a ∈ R, 2 ≤ a.length)
    (hc : Chain (X ++ Y) G o) (hs : Sound D v G) (hr : Same D u (wire v o)) (ho : ¬Fixed D u) :
    ∃ m, Runs D u m ∧ m.X = X ∧ m.v = v ∧
      m.price + 2 * R.length ≤ X.length + R.flatten.length + G.length := by
  obtain ⟨Z,S,g,c⟩ := h.contract hv hw
  obtain ⟨f,r,tr⟩ := hc.trace hs (fun e => ho (hr.fixed e))
    (Routes.map (f := g) (fun _ _ => c.same _))
    (V := X ++ Z) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact c.image _ (mem_ports.mp hj).2)
    (fun _ e => hc.sep (List.mem_append.mpr ((List.mem_append.mp e).imp_right (fun a => c.kept a))))
  let m : Net := ⟨X,Z,S,rewrite f G,r,v⟩
  have run : Runs D u m :=
    ⟨c.lin.program_ports _ _,c.holds,c.wide,tr.chain,tr.sound,hr.trans tr.result⟩
  have fee := run.price
  change m.price + 2 * S.length = X.length + S.flatten.length + (rewrite f G).length at fee
  have := c.size
  have : (rewrite f G).length ≤ G.length := List.length_filterMap_le _ _
  exact ⟨_,run,rfl,rfl,by omega⟩

/-- A private ordinary argument can be assigned pointwise, provided
    its reader is constant on the chosen domain. -/
theorem Runs.mark_external (h : Runs D u n) (hl : Live n.G n.o) (ho : ¬Fixed D u)
    (hi : i ∈ n.X) (hd : n.d i = 1) (hq : q ∈ n.X) (ne : q ≠ i)
    (fixed : Fixed D (n.port q)) (hg : g ∈ n.G) (gi : g.reads i)
    (fg : Fixed D (n.port g.dst)) (ap : Apart [q,i] n.G)
    (hw : ∀ r ∈ n.R, 2 ≤ (omitNames [q,i] r).length) :
    ∃ m, Runs D u m ∧ m.X = omitNames [q,i] n.X ∧ m.v = n.v ∧
      m.price + n.d q + 4 ≤ n.price := by
  let M := [q,i]
  let X := omitNames M n.X
  have sub : M ⊆ n.X := by simp [M,List.cons_subset,hq,hi]
  have nd : M.Nodup := by simp [M,ne]
  obtain ⟨zero,sole⟩ := Net.private_reader hi hd hg gi
  have keep (t) : t ∈ X ++ n.Y ↔ t ∈ n.U ∧ t ∉ M := by
    have : t ∈ n.Y → t ∉ n.X := fun e => h.lin.out e
    simp only [X,mem_omit,List.mem_append,Net.U]
    exact ⟨fun e => e.elim (fun a => ⟨.inl a.1,a.2⟩) (fun a => ⟨.inr a,fun he => this a (sub he)⟩),
      fun e => e.1.imp_left fun a => ⟨a,e.2⟩⟩
  have fixed' (t) (ht : t ∈ M) (hn : t ∉ [i]) : Fixed D (wire n.v t) :=
    ((List.mem_cons.mp ht).resolve_right hn).symm ▸ fixed
  obtain ⟨G,o,hc,hs,eq,_,le⟩ := h.chain.mark_many hl h.sound
    (fun e => ho (h.result.fixed e)) (M := M) (fun _ e => List.mem_append_left _ (sub e))
    nd keep (L := [i]) (by simp [M]) (by simp [Ne.symm sole.out]) fixed' (by
      intro t ht he
      rw [sole.only t ht (by simpa [Box.reads,eq_comm] using he)]
      exact fg)
  have he := le ap ⟨i,by simp,gi.mem (box_refs hg n.o).1 (box_refs hg n.o).2⟩
  have hh : Holds D n.v (n.R.map (omitNames M)) := by
    have heq : n.R.map (omitNames M) = n.R.map (omitNames [q]) := by
      apply List.map_congr_left
      intro r hr
      apply List.filter_congr
      intro j hj
      have nj : j ≠ i := fun e => zero (List.mem_flatten.mpr ⟨_,hr,e ▸ hj⟩)
      simp [M,nj]
    rw [heq]
    exact h.holds.drop (by simpa)
  obtain ⟨m,run,hx,hv,fee⟩ := (h.lin.omit sub).finish hh (by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact hw _ hr) hc hs (h.result.trans eq) ho
  have e1 := length_omit_sub sub nd h.lin.inputs
  have e2 := length_omit M n.R.flatten nd
  have fee' := h.price
  rw [n.degree (List.mem_append_left _ hi)] at hd
  rw [n.degree (List.mem_append_left _ hq)]
  unfold omitNames at fee e1 e2
  rw [flat_filter_names,List.length_map] at fee
  simp only [M,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
    List.length_nil] at he e1 e2 fee
  exact ⟨m,run,hx,hv,by omega⟩

#print axioms Runs.mark_external

end KnuthNet
