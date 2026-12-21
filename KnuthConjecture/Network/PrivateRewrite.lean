import KnuthConjecture.Network.Colliding

set_option autoImplicit false

/-! # Rewriting a private auxiliary as a sum of two earlier wires -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}


namespace PrivateEnd
variable (h : PrivateEnd n e r)
include h

theorem pivot {D : Domain} (run : Runs D t n) : PivotRow n e r := by
  obtain ⟨_,_,sup⟩ := run.support h.aux
  obtain ⟨s,hs,es⟩ := List.mem_flatten.mp (sup.iso.mem h.aux)
  rw [h.only (sup.row hs) es] at hs
  exact sup.pivot run hs

theorem outside : e ∉ (n.R.erase r).flatten := by
  have he := h.single
  rw [(List.perm_cons_erase h.row).flatten.count_eq,List.flatten_cons,List.count_append] at he
  have := List.count_pos_iff.mpr h.mem
  exact List.count_eq_zero.mp (by omega)

theorem rewire {D : Domain} (run : Runs D t n) (hq : q ∈ n.Y) (ne : e ≠ q)
    (hi : i ∈ n.X) (he : Same D (n.port e) (fun v => xor (n.v v q) (n.v v i))) :
    Runs D t {n with R := [e,q,i]::n.R.erase r} := by
  have hr := h.pivot run
  have nd := run.lin.square.cols
  have sq := hr.minor.prepend (q := e) (a := [q,i])
    (fun hx => (nd.mem_erase_iff.mp hx).1 rfl)
    (by simp [ne,(run.lin.sep hi h.aux).symm]) h.outside
  refine ⟨⟨run.lin.names,?_,fun _ hx => (mem_ports.mp hx).2,
    sq.permCols (List.perm_cons_erase h.aux).symm⟩,?_,?_,run.chain,run.sound,run.result⟩
  · intro l hl
    obtain ⟨s,hs,hh⟩ := List.mem_flatten.mp hl
    rcases List.mem_cons.mp hs with rfl | hs
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hh
      rcases hh with rfl|rfl|rfl <;> simp [h.aux,hq,hi]
    exact run.lin.rows _ (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,hh⟩)
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · change Fixed D (fun v => xor (n.v v e) (xor (n.v v q) (xor (n.v v i) false)))
      simp only [Bool.xor_false]
      exact he
    exact run.holds _ (List.mem_of_mem_erase hs)
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Nat.le_refl _
  exact run.wide _ (List.mem_of_mem_erase hs)

theorem grow (main : MainCase σ n a) (hq : q ∈ n.Y) (ne : e ≠ q)
    (hi : i ∈ n.X) (he : Same σ.Dom (n.port e) (fun v => xor (n.v v q) (n.v v i))) :
    r.length = 3 ∧ ∃ m, MainCase σ m a ∧ m.v = n.v ∧ RowGlue {n with R := [e,q,i]::n.R.erase r} m ∧
      (3 ≤ n.d q ∨ q ∉ r → q ∈ m.Y ∧ m.d q + r.count q = n.d q + 1) := by
  let k := {n with R := [e,q,i]::n.R.erase r}
  have run : Runs σ.Dom (target σ) k := h.rewire main.fit.run hq ne hi he
  have fee : k.price + r.length = n.price + 3 := by
    have := run.price
    have := main.fit.run.price
    have hp := List.perm_cons_erase h.row
    have := hp.flatten.length_eq
    have := hp.length_eq
    simp only [k,List.length_cons,List.flatten_cons,List.length_append,List.length_nil] at *
    omega
  have := main.basic.normal.wide _ h.row
  have low := main.opt.low _ run (main.opt.src.inherit rfl (fun _ hx => hx))
  obtain ⟨m,hm,mv,gl⟩ := main.redesign run rfl rfl rfl rfl (by omega)
  refine ⟨by omega,m,hm,mv,gl,?_⟩
  have eq : k.d q + r.count q = n.d q + 1 := by
    rw [k.degree (List.mem_append_right _ hq),n.degree (List.mem_append_right _ hq),
      (List.perm_cons_erase h.row).flatten.count_eq,List.flatten_cons,List.count_append]
    simp [k,ne,main.fit.run.lin.sep hi hq]
    omega
  intro hn
  have deg : 3 ≤ k.d q := by
    have bound : 2 ≤ n.d q := main.opt.paid _ hq
    have := (main.basic.normal.distinct _ h.row).count (a := q)
    rcases hn with hd | off
    · split at this <;> omega
    rw [List.count_eq_zero.mpr off] at eq
    omega
  have hy := gl.keep _ hq deg
  exact ⟨hy,by rw [gl.degree (List.mem_append_right _ hy)];exact eq⟩

end PrivateEnd
end KnuthNet
