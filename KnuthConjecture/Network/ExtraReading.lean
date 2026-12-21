import KnuthConjecture.Network.TripleConflict

set_option autoImplicit false

/-! # Keeping all old readings while introducing one new sign -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

def nameAt (a : Nat → Nat) (j u : Nat) : Nat → Nat := fun i => if i = j then u else a i

theorem MainCase.extend_at (h : MainCase σ n a) (hj : j ∉ n.U ++ ids n.G) (u : Nat) :
    MainCase σ {n with v := extend n.v j (coord u)} (nameAt a j u) := by
  have ne (i) (hi : i ∈ n.X) : i ≠ j :=
    fun e => hj (List.mem_append_left _ (List.mem_append_left _ (e ▸ hi)))
  refine ⟨⟨h.inst,h.large,h.price,h.opt.extend_fresh hj _,⟨h.basic.normal,h.basic.used,h.basic.live⟩,?_,h.lowerIH,h.rankIH⟩,
    h.below,h.big,h.index,h.free,?_,h.ports⟩
  · intro l hl
    have := h.reads l hl
    unfold Net.port wire at *
    simpa [extend,nameAt,ne l hl] using this
  rintro ⟨z,hz,nz,w,lab,hw⟩
  exact h.asymmetric ⟨z,hz,nz,w,⟨lab.rows,lab.gates⟩,fun l hl => by simpa [nameAt,ne l hl] using hw l hl⟩

theorem MainCase.more (h : MainCase σ n a) (run : Runs σ.Dom (target σ) k) (read : Reads σ k a)
    (hx : n.X ⊆ k.X) (hr : ∀ i ∈ k.X, i ∈ refs n.G n.o → i ∈ n.X)
    (hv : k.v = n.v) (hg : k.G = n.G) (he : k.o = n.o) (hp : k.price ≤ n.price) :
    ∃ m, MainCase σ m a ∧ m.v = n.v ∧ RowGlue k m := by
  have src : Sources σ.Dom (Input σ) k :=
    ⟨fun i hi => ⟨_,⟨a i,(read _ hi).1,rfl⟩,(read _ hi).2⟩⟩
  have ho : Opt σ.Dom (target σ) (Input σ) k :=
    ⟨run,src,fun t ht hs => Nat.le_trans hp (h.opt.low _ ht hs)⟩
  obtain ⟨m,hm,hb,pm,mv,_,gl⟩ := ho.tidy_track
    (nonconstant h.inst (by have := h.big;omega)) run.holds
  have ha : Reads σ m a := by
    intro i hi
    rw [Net.port,mv]
    exact read _ (gl.inputs ▸ hi)
  have eq : Equality σ m a :=
    ⟨h.inst,h.large,by rw [pm,Nat.le_antisymm hp (h.opt.low _ run src)];exact h.price,
      hm,hb,ha,h.lowerIH,h.rankIH⟩
  exact ⟨m,h.matrix_of_superset eq (gl.inputs ▸ hx) (gl.inputs ▸ hr)
    (mv.trans hv) (gl.gates.trans hg) (gl.out.trans he),mv.trans hv,gl⟩

def MaxInputs (σ : State145) (n : Net) :=
  ∀ m a, MainCase σ m a → m.X.length ≤ n.X.length

theorem MainCase.no_wide_pair (h : MainCase σ n a) (pivot : PivotRow n q r)
    (hd : 3 ≤ n.d q ∨ MaxInputs σ n) (hl : 4 ≤ r.length) (hi : i ∈ n.X) (hu : u ∈ σ.S)
    (signal : Same σ.Dom (n.port q) (fun v => xor (n.v v i) (v u))) : False := by
  obtain ⟨j,hj⟩ := fresh_bound (n.U ++ ids n.G)
  have new : j ∉ n.U ++ ids n.G := fun h => (Nat.lt_irrefl _) (hj _ h)
  let w := extend n.v j (coord u)
  let b := nameAt a j u
  let m := {n with X := j :: n.X, v := w}
  have old := h.extend_at new u
  have run : Runs σ.Dom (target σ) m := h.fit.run.introduce new (coord u)
  have pv : PivotRow m q r := ⟨pivot.aux,pivot.row,pivot.minor⟩
  have ij : i ≠ j := fun e => new (List.mem_append_left _ (List.mem_append_left _ (e ▸ hi)))
  have qj : q ≠ j := fun e =>
    new (List.mem_append_left _ (List.mem_append_right _ (e ▸ pivot.aux)))
  have ix : i ∈ m.X := List.mem_cons_of_mem _ hi
  have jx : j ∈ m.X := List.mem_cons_self
  have sg : Same σ.Dom (m.port q) (fun v => xor (m.v v i) (m.v v j)) := by
    have eq : m.port q = n.port q := funext (fun x => by simp [m,Net.port,wire,w,extend,qj])
    rw [eq]
    simpa [m,w,extend,ij,coord] using signal
  obtain ⟨k,hr,hx,hv,hg,he,_,fee,hy,deg,_⟩ := pv.install_at run
    (h.basic.normal.distinct _ pivot.row) ix jx sg
  have read : Reads σ k b := by
    intro t ht
    rw [hx] at ht
    rw [Net.port,hv]
    rcases List.mem_cons.mp ht with rfl | hh
    · exact ⟨by simpa [b,nameAt] using hu,Same.of_eq (by simp [m,w,wire,extend,b,nameAt])⟩
    exact old.reads _ hh
  have subset : n.X ⊆ k.X := by rw [hx];exact fun _ e => List.mem_cons_of_mem _ e
  have keep (l) (ht : l ∈ k.X) (hp : l ∈ refs n.G n.o) : l ∈ n.X := by
    rw [hx] at ht
    exact (List.mem_cons.mp ht).resolve_left (fun e => new (e ▸ h.fit.run.chain.cover _ hp))
  have eq : m.price = n.price + 1 := by simp [m,Net.price,Net.gates,Nat.add_assoc]
  obtain ⟨z,hz,val,gl⟩ := old.more hr read subset keep hv hg he (by
    change k.price ≤ n.price;omega)
  have high : 3 ≤ n.d q := hd.resolve_right (fun bound => by
    have := bound z b hz
    rw [gl.inputs,hx] at this
    change (j :: n.X).length ≤ n.X.length at this
    simp only [List.length_cons] at this;omega)
  have di : n.d q = m.d q := by
    rw [n.degree (List.mem_append_right _ pivot.aux),m.degree (List.mem_append_right _ pv.aux)]
  have hy' := gl.keep q hy (by omega)
  have zx := gl.inputs.trans hx
  exact hz.no_pair_sum hy' (by rw [gl.degree (List.mem_append_right _ hy')];omega)
    (zx.symm ▸ ix) (zx.symm ▸ jx) ij (by rw [Net.port,val]; exact sg)

end KnuthNet
