import KnuthConjecture.Network.NoPair
import KnuthConjecture.Network.FromCircuit

set_option autoImplicit false

/-! # Turning an input into a parity equation

A primary can be computed instead from the remaining inputs. Its
column may already occur in the linear system. The new equation
determines this column before the old square system is solved.
-/

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {n : Net} {q t : Nat} {L : List Nat}

theorem Runs.introduce (h : Runs D s n) (hq : q ∉ n.U ++ ids n.G) (b : Sig) :
    Runs D s {n with X := q :: n.X, v := extend n.v q b} := by
  let w := extend n.v q b
  have keep (i) (hi : i ∈ n.U ++ ids n.G) : wire w i = wire n.v i := by
    have ne : i ≠ q := fun e => hq (e ▸ hi)
    funext x; simp [w,wire,extend,ne]
  have hn : q ∉ n.U ∧ q ∉ ids n.G := by simpa using hq
  have ch : Chain (q :: n.U) n.G n.o := by
    refine h.chain.change (fun _ _ e => List.mem_cons_of_mem _ e) ?_
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hn.2
    exact h.chain.sep hi
  refine ⟨⟨List.nodup_cons.mpr ⟨hn.1,h.lin.names⟩,
    fun _ e => List.mem_cons_of_mem _ (h.lin.rows _ e),fun _ e => (mem_ports.mp e).2,
    h.lin.square⟩,?_,h.wide,ch,?_,?_⟩
  · change Holds D w n.R
    apply h.holds.congr
    intro i hi
    rw [keep _ (List.mem_append_left _ (h.lin.rows _ hi))]
    exact Same.refl _ _
  · change Sound D w n.G
    intro g hg
    obtain ⟨ha,hb⟩ := box_refs hg n.o
    unfold Box.ok
    rw [keep _ (h.chain.cover _ ha),keep _ (h.chain.cover _ hb),
      keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,hg,rfl⟩))]
    exact h.sound _ hg
  change Same D s (wire w n.o)
  rw [keep _ h.chain.answer]
  exact h.result

theorem Runs.equation (h : Runs D s n) (ht : t ∈ n.X) (hl : L ⊆ n.X.erase t)
    (len : 2 ≤ L.length) (hf : Fixed D (fun x => parityOver (t :: L) (n.v x))) :
    Runs D s {n with X := n.X.erase t, Y := t :: n.Y, R := (t :: L) :: n.R} := by
  let m := {n with X := n.X.erase t, Y := t :: n.Y, R := (t :: L) :: n.R}
  have pm : m.U.Perm n.U :=
    List.perm_middle.trans ((List.perm_cons_erase ht).append_right _).symm
  have ne : t ∉ n.Y := fun e => h.lin.out e ht
  have sq : Square m.Y m.R := by
    refine ⟨List.nodup_cons.mpr ⟨ne,h.lin.square.cols⟩,by simp [m,h.lin.square.size],?_⟩
    intro z hz zero
    have e : parityOver L z = false := par_zero (fun i hi => hz _ (fun h' =>
      have he := h.lin.inputs.mem_erase_iff.mp (hl hi)
      h.lin.out ((List.mem_cons.mp h').resolve_left he.1) he.2))
    have et := zero _ List.mem_cons_self
    change xor (z t) (parityOver L z) = false at et
    rw [e,Bool.xor_false] at et
    apply h.lin.square.det
    · intro i hi
      by_cases a : i = t
      · exact a.symm ▸ et
      exact hz _ (by simp [m,a,hi])
    exact fun _ e => zero _ (List.mem_cons_of_mem _ e)
  refine ⟨⟨pm.nodup_iff.mpr h.lin.names,?_,fun _ e => (mem_ports.mp e).2,sq⟩,?_,?_,
    h.chain.change (fun _ _ e => pm.mem_iff.mpr e) (fun _ e => h.chain.sep (pm.mem_iff.mp e)),
    h.sound,h.result⟩
  · intro i hi
    apply pm.mem_iff.mpr
    rw [List.flatten_cons] at hi
    rcases List.mem_append.mp hi with hi | hi
    · apply List.mem_append_left
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ht
      exact List.mem_of_mem_erase (hl hi)
    exact h.lin.rows _ hi
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hf
    exact h.holds _ hr
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · simpa using len
  exact h.wide _ hr

/-- Replace t by a fresh input b such that t is the XOR of b and
    a nonempty list of other inputs. Each old operand stays in a row. -/
theorem Runs.replace_input (h : Runs D s n) (ht : t ∈ n.X) (hl : L ⊆ n.X.erase t)
    (len : 0 < L.length) (b : Sig)
    (hf : Same D (n.port t) (fun x => xor (b x) (parityOver L (n.v x)))) :
    ∃ m q, Runs D s m ∧ m.X = q :: n.X.erase t ∧ m.port q = b ∧
      (∀ i ∈ n.X, m.port i = n.port i) ∧ (∀ i ∈ L, i ∈ m.R.flatten) ∧
      m.price = n.price + L.length := by
  obtain ⟨q,hq⟩ := fresh_bound (n.U ++ ids n.G)
  have hn : q ∉ n.U ++ ids n.G := fun e => Nat.lt_irrefl _ (hq q e)
  have ne (i) (hi : i ∈ n.X) : i ≠ q := fun e =>
    hn (e ▸ List.mem_append_left _ (List.mem_append_left _ hi))
  let p := {n with X := q :: n.X,v := extend n.v q b}
  have hp := h.introduce hn b
  have eq : p.X.erase t = q :: n.X.erase t := by simp [p,(ne _ ht).symm]
  have keep (i) (hi : i ∈ n.X) : p.port i = n.port i := by
    funext x; simp [Net.port,p,wire,extend,ne i hi]
  have hb : p.port q = b := by funext x; simp [Net.port,p,wire,extend]
  have fixed : Fixed D (fun x => parityOver (t :: q :: L) (p.v x)) := by
    obtain ⟨d,hd⟩ := hf
    refine ⟨d,fun x hx => ?_⟩
    change xor (p.port t x) (xor (p.port q x) (parityOver L (p.v x))) = d
    rw [keep _ ht,hb,par_congr (x := p.v x) (y := n.v x) (fun i hi =>
      congrFun (keep i (List.mem_of_mem_erase (hl hi))) x)]
    exact hd x hx
  let m := {p with X := p.X.erase t,Y := t :: p.Y,R := (t :: q :: L) :: p.R}
  have hm : Runs D s m := hp.equation (List.mem_cons_of_mem _ ht)
    (by change q :: L ⊆ p.X.erase t; rw [eq]; exact List.cons_subset_cons _ hl) (by simpa) fixed
  refine ⟨m,q,hm,eq,hb,keep,fun i hi => by simp [m,hi],?_⟩
  have hv := hm.gates
  have hv' := h.gates
  have := List.length_pos_of_mem ht
  rw [Net.price,Net.price,show m.X = _ from eq,List.length_cons,List.length_erase_of_mem ht]
  simp only [m,p,List.flatten_cons,List.length_append,List.length_cons] at hv ⊢
  omega

#print axioms Runs.replace_input

end KnuthNet
