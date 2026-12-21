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

theorem Runs.marked_inputs {L : List Nat} (h : Runs D u n) (hl : Live n.G n.o)
    (ho : ¬Fixed D u) (sub : M ⊆ n.X) (nd : M.Nodup) (hs : L ⊆ M)
    (hno : n.o ∉ L) (hr : ∀ t ∈ L, t ∉ n.R.flatten)
    (fixed : ∀ t ∈ M, t ∉ L → Fixed D (wire n.v t))
    (gate : ∀ g ∈ n.G, g.a ∈ L ∨ g.b ∈ L → Fixed D (wire n.v g.dst))
    (hw : ∀ r ∈ n.R, 2 ≤ (omitNames M r).length) :
    ∃ m f, Runs D u m ∧ m.X = omitNames M n.X ∧ m.v = n.v ∧
      Action f n.G ∧ Forced D n.v f n.G ∧ (∀ t ∈ n.U, f t = none ↔ t ∈ M) ∧
      m.price + M.length + (M.map n.d).sum + bonus f n.G n.o ≤ n.price := by
  let X := omitNames M n.X
  have keep (t) : t ∈ X ++ n.Y ↔ t ∈ n.U ∧ t ∉ M := by
    have : t ∈ n.Y → t ∉ n.X := fun e => h.lin.out e
    simp only [X,mem_omit,List.mem_append,Net.U]
    exact ⟨fun e => e.elim (fun a => ⟨.inl a.1,a.2⟩) (fun a => ⟨.inr a,fun he => this a (sub he)⟩),
      fun e => e.1.imp_left fun a => ⟨a,e.2⟩⟩
  have cover : M ⊆ n.U := fun _ e => List.mem_append_left _ (sub e)
  obtain ⟨f,o,hc,hs',eq,ha,hf,hm,le⟩ := h.chain.mark_trace hl h.sound
    (fun e => ho (h.result.fixed e)) cover nd keep hs hno fixed gate
  have hh : Holds D n.v (n.R.map (omitNames M)) := by
    apply h.holds.trim
    intro i hi he
    exact fixed i (by simpa using he) fun e => hr _ e hi
  obtain ⟨m,run,hx,hv,fee⟩ := (h.lin.omit sub).finish hh (by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact hw _ hr) hc hs' (h.result.trans eq) ho
  have e1 := length_omit_sub sub nd h.lin.inputs
  have e2 := length_omit M n.R.flatten nd
  have fee' := h.price
  unfold omitNames at fee e1 e2
  rw [flat_filter_names,List.length_map] at fee
  exact ⟨m,f,run,hx,hv,ha,hf,hm,by rw [degrees_sum n cover];omega⟩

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
  have sub : M ⊆ n.X := by simp [M,List.cons_subset,hq,hi]
  have nd : M.Nodup := by simp [M,ne]
  obtain ⟨zero,sole⟩ := Net.private_reader hi hd hg gi
  have fixed' (t) (ht : t ∈ M) (hn : t ∉ [i]) : Fixed D (wire n.v t) :=
    ((List.mem_cons.mp ht).resolve_right hn).symm ▸ fixed
  obtain ⟨m,f,run,hx,hv,ha,hf,hm,fee⟩ := h.marked_inputs hl ho sub nd (L := [i])
    (by simp [M]) (by simp [Ne.symm sole.out]) (by simpa using zero) fixed' (by
      intro t ht he
      rw [sole.only t ht (by simpa [Box.reads,eq_comm] using he)]
      exact fg) hw
  have he : bonus f n.G n.o ≠ 0 := by
    intro e
    have hi' : f i = none := (hm _ (List.mem_append_left _ hi)).mpr (by simp [M])
    exact h.chain.no_internal ha ap (fun _ hu => (hm _ hu).mp) e _ (mem_ids.mpr ⟨_,hg,rfl⟩)
      (hf g hg (gi.marked hi') fg)
  simp [M,hd] at fee
  exact ⟨m,run,hx,hv,by omega⟩

#print axioms Runs.mark_external

end KnuthNet
