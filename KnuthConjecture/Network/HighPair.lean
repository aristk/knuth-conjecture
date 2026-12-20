import KnuthConjecture.Network.PairRow

set_option autoImplicit false

/-! # The two private rows at a primary of degree three -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {q p l r u i j : Nat}
  {W : List Nat} {b : Bool}

structure HighPair (σ τ : State145) (n m : Net) (a : Nat → Nat) (q p l r u i j : Nat)
    (b : Bool) (W : List Nat) : Prop extends HighRead σ n a q p where
  chart : τ = cut11 σ (input11 (a q)) p b
  face : Face σ τ (input11 (a q)) b
  direct : Direct τ u (a i) (a j)
  lone : ∀ t ∈ τ.Re, t ∉ [u,a i,a j] → Isolated τ t
  unread : u ∉ n.X.map a
  perm : σ.Re.Perm (u::a i::a j::W)
  left : i ∈ n.X
  right : j ∈ n.X
  run : Runs σ.Dom (target σ) m
  tidy : Basic m
  packed : Packed m
  gates : m.G = n.G
  out : m.o = n.o
  val : m.v = n.v
  cost : m.price + 2 = n.price
  one : m.d q = 1
  mem : q ∈ m.X
  dist : [q,l,r].Nodup
  first : l ∈ m.X
  second : r ∈ m.X
  rest : ∀ t ∈ m.X, t ≠ l → t ≠ r → t ∈ n.X ∧ t ≠ i ∧ t ≠ j ∧ (t ≠ q → m.d t = n.d t)
  old : ∀ t ∈ n.X, t ≠ i → t ≠ j → t ∈ m.X
  first_wire : Same σ.Dom (m.port l) (fun x => xor (n.v x q) (n.v x i))
  second_wire : Same σ.Dom (m.port r) (fun x => xor (n.v x q) (n.v x j))
  external : m.d l = 1 → l ∉ m.R.flatten
  external' : m.d r = 1 → r ∉ m.R.flatten

theorem HighRead.pair (h : HighRead σ n a q p) (hp : Packed n) (b : Bool) :
    ∃ m l r u i j W, HighPair σ (cut11 σ (input11 (a q)) p b) n m a q p l r u i j b W := by
  obtain ⟨_,_,_,u,i,j,hf,proj,ports,mount⟩ := h.triangle b
  obtain ⟨hi,qi,di,ci⟩ := h.contact hf proj mount
  obtain ⟨hj,qj,dj,cj⟩ := h.contact hf proj mount.swap
  obtain ⟨W,hw⟩ := mount.direct.rel.split (fun _ e => hf.old _ (mount.direct.rel.real _ e))
  have ij : i ≠ j := fun e => (hf.mobile mount.direct).distinct.2.2 (congrArg a e)
  have hq := h.prim.input
  have ri := ci.row hp hq hi h.linear qi
  have rj := cj.row hp hq hj h.linear qj
  have d := h.three
  obtain ⟨k,l,cl⟩ := ri.expose h.fit.run h.basic hq hi qi di (by omega)
  have old (t) (ht : t ∈ n.X) (hn : t ≠ i) : t ∈ k.X := by
    rw [cl.inputs]
    exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hn).mpr ht)
  have j' := old _ hj ij.symm
  have q' := old _ hq qi
  have d' := cl.partner
  obtain ⟨m,r,cr⟩ := (cl.keep _ hj qj.symm ij.symm rj).expose cl.run cl.basic q' j' qj
    ((cl.other _ hj qj.symm ij.symm).trans dj) (by omega)
  have keep (t) (ht : t ∈ k.X) (hn : t ≠ j) : t ∈ m.X := by
    rw [cr.inputs]
    exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hn).mpr ht)
  have meml : l ∈ k.X := by simp [cl.inputs]
  have lr := cl.run.lin.sep meml cr.aux
  have ql := h.fit.run.lin.sep hq cl.aux
  have qr := cl.run.lin.sep q' cr.aux
  have lj := (h.fit.run.lin.sep hj cl.aux).symm
  have lone (t) (ht : t ∈ (cut11 σ (input11 (a q)) p b).Re) (ne : t ∉ [u,a i,a j]) :
      Isolated (cut11 σ (input11 (a q)) p b) t := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨v,x,y,other,memt⟩ := ports t ht hn
    have crossed {z} (hz : z ∈ [v,a x,a y]) (hz' : z ∈ [u,a i,a j]) : False := by
      obtain ⟨s,t',hs⟩ := other.direct.at_name hz
      have ⟨h1,h2,_⟩ := mount.direct.group hf.clean hz' hs.rel
      have ⟨h3,h4,_⟩ := other.direct.group hf.clean hz hs.rel
      have perm := perm_of_nodup_subset145 [z,s,t'] [v,a x,a y] hs.rel.nd
        (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> assumption) (by exact Nat.le_refl _)
      apply ne
      have hh := perm.mem_iff.mpr memt
      simp at hh
      rcases hh with rfl | rfl | rfl <;> assumption
    have fresh {z} (hz : a z ∈ [v,a x,a y]) (hc : Contact n q z)
        (nz : z ∈ n.X) (nq : q ≠ z) : z ∈ m.X ∧ q ≠ z ∧ Contact m q z := by
      have zi : z ≠ i := fun e => crossed hz (by rw [e]; simp)
      have zj : z ≠ j := fun e => crossed hz (by rw [e]; simp)
      exact ⟨keep z (old z nz zi) zj,nq,.inl (cr.keep _ (old z nz zi) nq.symm zj
        (cl.keep _ nz nq.symm zi (hc.row hp hq nz h.linear nq)))⟩
    obtain ⟨hx,nx,_,cx⟩ := h.contact hf proj other
    obtain ⟨hy,ny,_,cy⟩ := h.contact hf proj other.swap
    obtain ⟨hx',_,cx'⟩ := fresh (by simp : a x ∈ [v,a x,a y]) cx hx nx
    obtain ⟨hy',_,cy'⟩ := fresh (by simp : a y ∈ [v,a x,a y]) cy hy ny
    have xy : x ≠ y := fun e => other.direct.mobile.distinct.2.2 (congrArg a e)
    exact cx'.single cr.run (keep _ q' qj) hx' hy' (by simp [nx,ny,xy])
      (by have := cr.partner; omega) cy'
  refine ⟨m,l,r,u,i,j,W,h,rfl,hf,mount.direct,lone,h.unread hf proj mount,hw,hi,hj,cr.run,cr.basic,
    fun g hg ha hb => hp _ (by rwa [← cl.gates,← cr.gates]) (cl.subset (cr.subset ha))
      (cl.subset (cr.subset hb)),cr.gates.trans cl.gates,cr.out.trans cl.out,
    cr.values.trans cl.values,?_,?_,keep _ q' qj,by simp [ql,qr,lr],keep _ meml lj,
    by simp [cr.inputs],?_,fun t ht a b => keep _ (old t ht a) b,?_,?_,?_,cr.single⟩
  · have := cr.price
    have := cl.price
    omega
  · have := cr.partner
    omega
  · intro t ht ne ne'
    rw [cr.inputs] at ht
    obtain ⟨tj,ht⟩ := (List.Nodup.mem_erase_iff cl.run.lin.inputs).mp
      ((List.mem_cons.mp ht).resolve_left ne')
    have ht' := ht
    rw [cl.inputs] at ht'
    obtain ⟨ti,ht'⟩ := (List.Nodup.mem_erase_iff h.fit.run.lin.inputs).mp
      ((List.mem_cons.mp ht').resolve_left ne)
    exact ⟨ht',ti,tj,fun hn => (cr.other _ ht hn tj).trans (cl.other _ ht' hn ti)⟩
  · rw [Net.port,cr.values,cl.values]
    exact cl.signal
  · rw [Net.port,cr.values,← cl.values]
    exact cr.signal
  intro hd he
  obtain ⟨v,hv,hl⟩ := List.mem_flatten.mp he
  exact cl.single ((cr.other _ meml ql.symm lj).symm.trans hd)
    (List.mem_flatten.mpr ⟨_,cr.rows hv,hl⟩)

namespace HighPair

variable (h : HighPair σ τ n m a q p l r u i j b W)
include h

theorem real (t) (ht : t ∈ m.X) (hl : t ≠ l) (hr : t ≠ r) : a t ∈ W := by
  obtain ⟨hm,ne,ne',_⟩ := h.rest t ht hl hr
  have inj {x} (hx : x ∈ n.X) := h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) hm hx
  have mem := h.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hm))
  exact (List.mem_cons.mp ((List.mem_cons.mp ((List.mem_cons.mp mem).resolve_left
    (fun e => h.unread (List.mem_map.mpr ⟨_,hm,e⟩)))).resolve_left
      (fun e => ne (inj h.left e)))).resolve_left (fun e => ne' (inj h.right e))

theorem main : a q ∈ W :=
  h.real q h.mem (by have := h.dist; simp at this; exact this.1.1)
    (by have := h.dist; simp at this; exact this.1.2)

theorem equalize : ∃ ρ, EqualTriple σ ρ W u (a i) (a j) :=
  h.face.equalize (by have := h.big; omega) h.direct h.perm (fun _ _ ho => ho _ h.main)

end HighPair

#print axioms HighRead.pair

end KnuthNet
