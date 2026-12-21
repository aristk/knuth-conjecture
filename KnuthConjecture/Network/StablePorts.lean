import KnuthConjecture.Network.NoDouble

set_option autoImplicit false

/-! # Changing only the equations preserves the AND port condition -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}
namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem reaches (only : Sole n.G n.o q g) :
    ∃ r ∈ n.R, ∃ l ∈ n.X, ∃ c, r.Perm [q,c,l] ∧ t.reads c ∧ c ≠ q ∧ l ≠ q := by
  have build {i c} (hi : i ∈ n.X) (qi : q ≠ i) (hs : StartFeed n f q i c)
      (tc : t.reads c) : ∃ r ∈ n.R, ∃ l ∈ n.X, ∃ c, r.Perm [q,c,l] ∧ t.reads c ∧ c ≠ q ∧ l ≠ q := by
    rcases hs with hs | ⟨r,hr,he⟩
    · obtain ⟨C,hc,e,cq,_⟩ := hs.gate
      have := hs.out
      rw [← e,only.only _ hc cq,h.fix] at this
      contradiction
    have nd := he.nodup_iff.mp (h.basic.normal.distinct _ hr)
    simp at nd
    exact ⟨_,hr,_,hi,_,he,tc,Ne.symm nd.1.1,qi.symm⟩
  by_cases ey : y = j
  · exact build h.old_left h.qi (h.starts ey) h.tx
  by_cases ex : x = i
  · exact build h.swap.old_left h.swap.qi (h.swap.starts ex) h.ty
  rcases h.both ex ey with ⟨hs,_⟩ | ⟨hs,_⟩
  · exact build h.old_left h.qi hs h.tx
  exact build h.swap.old_left h.swap.qi hs h.ty

variable {ρ' : Net}

theorem not_private (other : MainCase σ ρ' a) (hx : ρ'.X ⊆ n.X) (hq : q ∈ ρ'.X)
    (hv : n.v = ρ'.v) (hg : n.G = ρ'.G) (he : n.o = ρ'.o)
    (hd : ρ'.d q = 1) : False := by
  obtain ⟨none,only⟩ := Net.private_reader hq hd (hg ▸ h.gate) h.arg
  obtain ⟨r,hr,s,hs,c,perm,tc,cq,sq⟩ := h.reaches (by rw [hg,he];exact only)
  have hc : c ∈ n.U := h.fit.run.lin.rows _ (List.mem_flatten.mpr
    ⟨_,hr,perm.mem_iff.mpr (by simp)⟩)
  have hc' : c ∈ ρ'.U := by
    apply (List.mem_append.mp (other.fit.run.chain.cover _ (tc.refs (hg ▸ h.before) _))).resolve_right
    rw [← hg]
    exact h.fit.run.chain.sep hc
  obtain ⟨z,hz,zq,_,zero⟩ := h.independent.third
  have same (l) (hl : l ∈ n.X) (ne : l ≠ q) :
      n.v σ.x0 l = n.v (xorDir σ.x0 z) l := by
    apply bxor_false145
    rw [h.reads.delta hz (base σ) _ hl]
    exact zero _ (h.read_real (List.mem_map_of_mem hl))
      (fun e => ne (h.reads.injective h.opt h.varies hl h.prim.input e))
      (fun e => h.unread h.triangle (List.mem_map.mpr ⟨_,hl,e⟩))
  have eq : n.v σ.x0 c = n.v (xorDir σ.x0 z) c := by
    rw [hv]
    exact other.fit.run.other_wires hq none (base σ) (dom_translate (base σ) hz)
      (fun l hl ne => by rw [← hv];exact same l (hx hl) ne) _ hc' cq
  have row := h.fit.run.row_xor hr (perm.trans (List.Perm.swap _ _ _))
  have he := row.diff (base σ) (dom_translate (base σ) hz)
  simp only [Net.port,wire,← eq,← same _ hs sq,Bool.xor_self] at he
  rw [xor_exchange, Bool.xor_self,Bool.xor_false,h.reads.delta hz (base σ) _ h.prim.input,zq] at he
  contradiction

end Splice


theorem MainCase.matrix_of_superset (h : MainCase σ n a) (eq : Equality σ m a)
    (hx : n.X ⊆ m.X) (hr : ∀ i ∈ m.X, i ∈ refs n.G n.o → i ∈ n.X) (hv : m.v = n.v) (hg : m.G = n.G) (he : m.o = n.o) :
    MainCase σ m a := by
  have ha : SameAnd n m := ⟨by rw [hg],fun _ _ _ => by simp [Net.port,hv]⟩
  refine ⟨eq,h.below,h.big,h.index,h.free,fun sy => h.asymmetric
    (sy.transfer h.fit.run eq.fit.run h.reads eq.reads ha),?_⟩
  intro hb C hc cc i hi ci
  have old := hr i hi (ci.refs (hg ▸ hc) _)
  obtain ⟨di,alone⟩ := h.ports hb _ (hg ▸ hc) cc _ old ci
  refine ⟨?_,fun j hj cj => alone j (hr j hj (cj.refs (hg ▸ hc) _)) cj⟩
  have ho : Obstructed σ m a := ⟨eq,h.below,hb,.inl ⟨h.big,h.index⟩⟩
  obtain ⟨_,_,_,ha⟩ := ho.block hi hc cc ci
  apply ha.degree.resolve_right
  intro hd
  obtain ⟨_,_,_,hr⟩ := ha.repeat hd
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := hr.some_splice
  exact hs.not_private h hx old hv hg he di

theorem MainCase.matrix (h : MainCase σ n a) (eq : Equality σ m a)
    (hx : m.X = n.X) (hv : m.v = n.v) (hg : m.G = n.G) (he : m.o = n.o) :
    MainCase σ m a := h.matrix_of_superset eq (fun _ e => hx.symm ▸ e) (fun _ e _ => hx ▸ e) hv hg he

#print axioms MainCase.matrix
end KnuthNet
