import KnuthConjecture.Network.ConditionalSwitch

set_option autoImplicit false

/-! # A relay either has a private input or has a single reader -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

variable {l v w' : Nat} {T J : Box}

namespace ConditionalTrace
variable (h : ConditionalTrace σ ρ n a W u i j q e d g r s K m k f)
include h

local notation "N" => n.condTail i j e d g K

theorem rows : m.R.Perm K := by
  obtain ⟨d,hd,_⟩ := h.trace.reduction
  have he : K.map (omitNames [g.dst]) = K := by
    exact (List.map_congr_left (g := id) (fun _ e => h.width _ e)).trans (List.map_id _)
  have hc : ∀ L ∈ K.map (omitNames [g.dst]), 3 ≤ L.length := by
    rw [he];exact h.tail_run.wide
  have id' : d = id := by
    funext l
    exact Eq.symm (hd.closed (fun v => l = v) (fun L hL len => by have := hc _ hL;omega) _ rfl)
  have hh := hd.shape
  change m.R.Perm (((K.map (omitNames [g.dst])).filter _).map _) at hh
  rw [List.filter_eq_self.mpr fun _ e => decide_eq_true (hc _ e),id',
    show (fun r : Row => r.map id) = id by funext l; exact List.map_id _,List.map_id,he] at hh
  exact hh

theorem count_pass (hp : Passed n f g T c) (hc : c ∈ k.X) :
    (N).d c + (refs (n.G.erase g) n.o).count T.dst ≤ k.d c + 1 := by
  let G := n.G.erase g
  let H := G.erase T
  have perm : G.Perm (T::H) := List.perm_cons_erase hp.1
  have notin : g.dst ∉ refs H n.o := by
    have eq := h.count
    rw [(refs_perm perm _).count_eq,refs,List.count_cons,List.count_cons] at eq
    apply List.count_eq_zero.mp
    rcases hp.2.1 with e | e <;> simp only [← e,beq_self_eq_true,ite_true] at eq <;> omega
  have no : T.image f = none := by
    rcases hp.2.1 with e | e <;> simp [Box.image,← e,h.mark] <;> cases f T.a <;> rfl
  have ep : k.G.Perm (rewrite f H) := by
    rw [h.gates]
    have := perm.filterMap (fun g => g.image f)
    simpa [rewrite,no] using this
  have cu : c ∈ (N).U := List.mem_append_left _ (h.old hc)
  have ne : c ≠ T.dst := fun e => h.tail_run.chain.sep cu (mem_ids.mpr ⟨_,hp.1,e.symm⟩)
  have cg : c ≠ g.dst := fun e => h.fresh (List.mem_append_left _ (e ▸ (h.mem hc).1))
  have hh := count_pair_rewrite (G := H) ne h.output (h.initial cu cg) hp.2.2 (by
    intro A ha _
    have ah := List.mem_of_mem_erase ha
    obtain ⟨_,_,ea,eb,_⟩ := h.trace.image h.tail_run.chain h.distinct_gate h.zero ah
      (fun ar => notin (ar.refs ha _))
    simp [Box.image,ea,eb])
  rw [← (refs_perm ep _).count_eq] at hh
  have uk : c ∈ k.U := List.mem_append_left _ hc
  rw [k.degree uk,h.glue.count _ uk,h.rows.flatten.count_eq,(N).degree cu,
    show (N).R = K from rfl,show (N).G = G from rfl,show (N).o = n.o from rfl,
    (refs_perm perm _).count_eq,(refs_perm perm _).count_eq,refs,List.count_cons,
    List.count_cons,List.count_cons,List.count_cons]
  have ng : g.dst ≠ T.dst := fun e => h.tail_run.chain.sep
    (List.mem_append_left _ List.mem_cons_self) (mem_ids.mpr ⟨_,hp.1,e.symm⟩)
  rcases Box.inputs (h.source hp) hp.2.1 cg with ⟨a,b⟩ | ⟨a,b⟩ <;>
    simp [a,b,Ne.symm cg,ne,ng] <;> omega

end ConditionalTrace
#print axioms ConditionalTrace.count_pass
end KnuthNet
