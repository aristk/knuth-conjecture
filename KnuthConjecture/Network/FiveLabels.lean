import KnuthConjecture.Network.FiveGates
import KnuthConjecture.Network.DiagonalSigns
import KnuthConjecture.Network.Identify

set_option autoImplicit false

/-! # The critical face of a bottom XOR with two readers

Identifying its operands removes an input, the XOR, and every
reader. At least ten units of price must remain. Thus both readers
transmit and the network on the face has an LA labeling.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {b : Nat → Sig}
  {p q g : Box} {i j : Nat} {H : Program} {f : Wiring}

theorem Identified.labels (id : Identified n k j i) (hj : j ∈ n.X) (ne : j ≠ i)
    (la : LA k) (run : Chain n.U n.G n.o) (hi : i ∈ n.X) : LA n := by
  obtain ⟨w,hw,prim,out⟩ := la
  refine ⟨fun t => w (replaceName j i t),⟨?_,?_⟩,?_,?_⟩
  · intro r hr
    rw [← par_map]
    exact hw.rows _ (id.rows.symm ▸ List.mem_map_of_mem hr)
  · intro g hg
    have old := hw.gates (replaceBox j i g) (id.gates.symm ▸ List.mem_map_of_mem hg)
    have nd : g.dst ≠ i := fun e => run.sep (List.mem_append_left _ hi) (mem_ids.mpr ⟨_,hg,e⟩)
    simp only [replaceName,nd,↓reduceIte]
    exact old
  · intro t ht
    apply prim
    rw [id.inputs]
    unfold replaceName
    split
    · exact (List.mem_erase_of_ne ne).mpr hj
    exact (List.mem_erase_of_ne (by assumption : t ≠ i)).mpr ht
  exact (congrArg w id.output.symm).trans out

namespace FiveGates

variable (h : FiveGates σ n a b)
include h

theorem chart (ha : p.a ∈ n.X) (hb : p.b ∈ n.X) (hp : p ∈ n.G) :
    ∃ τ, Diagonal σ τ (a p.a) (a p.b) := by
  have nc := nonconstant h.inst (by have := h.large;omega)
  exact diagonal h.inst h.signs (by rw [h.dim];decide)
    (real_of_mem h.inst (h.reads _ ha).1) (real_of_mem h.inst (h.reads _ hb).1)
    (fun e => h.diff hp (h.reads.injective h.opt nc ha hb e))

theorem equal (face : Diagonal σ τ (a i) (a j)) (ha : i ∈ n.X) (hb : j ∈ n.X) :
    Same τ.Dom (n.port i) (n.port j) := by
  have sub (x) (hx : τ.Dom x) := ((face.domain x).mp hx).1
  apply ((h.reads i ha).2.restrict sub).trans
  apply Same.trans _ ((h.reads j hb).2.restrict sub).symm
  refine ⟨xor (σ.sign (a i)) (σ.sign (a j)),fun x hx => ?_⟩
  have eq := ((face.domain x).mp hx).2
  change xor (σ.sign (a i)) (x (a i)) = xor (σ.sign (a j)) (x (a j)) at eq
  have := congrArg (xor (σ.sign (a i))) eq
  simp at this
  change xor (x (a i)) (x (a j)) = _
  rw [this]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem fixed (face : Diagonal σ τ (a p.a) (a p.b)) (ha : p.a ∈ n.X) (hb : p.b ∈ n.X)
    (hp : p ∈ n.G) (hx : p.conj = false) : Fixed τ.Dom (n.port p.dst) := by
  have good := h.fit.run.sound p hp
  rw [Box.ok,hx] at good
  exact (Same.restrict good (fun x e => ((face.domain x).mp e).1)).fixed (h.equal face ha hb)

def tail (n : Net) (p : Box) (H : Program) : Net := ⟨p.dst :: n.X,[],[],H,n.o,n.v⟩

theorem trace (face : Diagonal σ τ (a p.a) (a p.b)) (ha : p.a ∈ n.X) (hb : p.b ∈ n.X)
    (hp : p ∈ n.G) (hx : p.conj = false) :
    ∃ H m f, n.G.Perm (p :: H) ∧ Chain (tail n p H).U H n.o ∧
      InputTrace τ.Dom (target τ) (tail n p H) m [p.dst] f ∧ m.X = n.X := by
  obtain ⟨H,perm,chain,_⟩ := h.masks.chain.early hp ha hb
  have sub (x) (hx : τ.Dom x) := ((face.domain x).mp hx).1
  have live : Live (p :: H) n.o := fun g hg => (refs_perm perm n.o).mem_iff.mp
    (h.basic.live _ (perm.mem_iff.mpr hg))
  have run : Runs τ.Dom (target τ) (tail n p H) := plain
    (List.nodup_cons.mpr ⟨chain.2.2.1,h.fit.run.lin.inputs⟩) chain.2.2.2
    (fun _ hg => Op.restrict (h.fit.run.sound _ (perm.mem_iff.mpr
      (List.mem_cons_of_mem _ hg))) sub)
    ((Same.of_eq face.answer).trans (h.fit.run.result.restrict sub))
  have big : 0 < phi11 τ := by
    have := face.rank
    have := h.dim
    rw [phi11,face.clean.noAux,face.real,List.length_erase_of_mem
      (real_of_mem h.inst (h.reads _ ha).1), h.signs]
    omega
  obtain ⟨m,f,proj⟩ := run.trace_inputs (live.tail chain) (nonconstant face.clean big)
    (M := [p.dst]) (by simp [tail]) (by simp)
    (fun _ e => (List.mem_singleton.mp e).symm ▸ h.fixed face ha hb hp hx) (by simp [tail])
  refine ⟨H,m,f,perm,run.chain,proj,?_⟩
  rw [proj.inputs]
  simp [tail,omitNames,List.filter_eq_self]
  exact fun _ e ne => chain.2.2.1 (ne ▸ e)

theorem face_labels (face : Diagonal σ τ (a p.a) (a p.b)) (ha : p.a ∈ n.X)
    (hb : p.b ∈ n.X) (hp : p ∈ n.G) (branch : 2 ≤ (refs n.G n.o).count p.dst)
    (perm : n.G.Perm (p :: H)) (tr : InputTrace τ.Dom (target τ) (tail n p H) m [p.dst] f)
    (inputs : m.X = n.X) : (refs n.G n.o).count p.dst = 2 ∧ bonus f H n.o = 0 ∧ LA m := by
  have sub (x) (hx : τ.Dom x) := ((face.domain x).mp hx).1
  have dim : τ.Fp.length = 4 := by have := face.rank;have := h.dim;omega
  have rank : τ.Re.length = τ.Fp.length := by
    rw [face.real,List.length_erase_of_mem (real_of_mem h.inst (h.reads _ ha).1),
      h.signs,h.dim,dim]
  have val : phi11 τ = 16 := by rw [phi11,face.clean.noAux,rank,dim];rfl
  have nc := nonconstant face.clean (by omega)
  have mv : m.v = n.v := tr.val
  have same : Same τ.Dom (m.port p.a) (m.port p.b) := by
    rw [Net.port,Net.port,mv]
    exact h.equal face ha hb
  obtain ⟨k,run,id,_⟩ := tr.run.identify_full (inputs.symm ▸ hb) (inputs.symm ▸ ha)
    (h.diff hp).symm same nc
  have read : Reads τ k a := by
    intro i hi
    rw [id.inputs,inputs] at hi
    obtain ⟨ne,mem⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hi
    refine ⟨face.clean.normal.realSub _ ?_,?_⟩
    · rw [face.real]
      apply (List.mem_erase_of_ne (show a i ≠ a p.a from fun e => ne
        (h.reads.injective h.opt (nonconstant h.inst (by have := h.large;omega)) mem ha e))).mpr
      exact real_of_mem h.inst (h.reads _ mem).1
    rw [Net.port,id.values,mv]
    exact (h.reads i mem).2.restrict sub
  have fit := read.fit (inst11_of_inst37 face.clean) run
  have bound (t) (ht : Fit τ t) := ht.cube_price face.clean rank (by omega) (by omega)
  have fee := tr.price
  have he : (tail n p H).d p.dst = (refs n.G n.o).count p.dst := by
    have nd : p.dst ∉ n.X := fun e => h.masks.chain.sep e (mem_ids.mpr ⟨_,hp,rfl⟩)
    rw [Net.degree _ (List.mem_append_left _ List.mem_cons_self),
      (refs_perm perm _).count_eq]
    simp [tail,refs,show p.a ≠ p.dst by rintro e; exact nd (e ▸ ha),
      show p.b ≠ p.dst by rintro e; exact nd (e ▸ hb)]
  have price : (tail n p H).price = n.price := by
    simp [tail,Net.price,Net.gates,h.masks.rows,perm.length_eq,Nat.add_right_comm]
    omega
  simp only [price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_singleton,
    he,Nat.add_zero] at fee
  change m.price + 1 + (refs n.G n.o).count p.dst + bonus f H n.o ≤ n.price at fee
  have pot : phi11 σ = 20 := by rw [phi11,h.inst.noAux,h.signs,h.dim];rfl
  have := h.price
  have := id.price
  obtain ⟨low,hb'⟩ := bound _ fit
  have opt := fit.opt_of_low nc (fun t ht => by have := (bound _ ht).1;omega)
  have la := opt.cube_labels face.clean read rank (hb' (by omega)) (by omega) (by omega) (by omega)
  exact ⟨by omega,by omega,id.labels (inputs.symm ▸ hb) (h.diff hp).symm la tr.run.chain
    (inputs.symm ▸ ha)⟩

#print axioms face_labels

end FiveGates

end KnuthNet
