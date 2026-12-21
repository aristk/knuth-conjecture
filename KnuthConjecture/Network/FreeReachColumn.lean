import KnuthConjecture.Network.FreeReachPort

set_option autoImplicit false

/-! # Exchange a fictitious input with a changing column of high degree -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


theorem Runs.affected_column (h : Runs D s n) (nd : ∀ r ∈ n.R, r.Nodup)
    (hr : q ∈ n.R.flatten) (hx : D x) (hy : D y)
    (hn : n.v x q ≠ n.v y q) (he : ∀ i ∈ n.X.erase q, n.v x i = n.v y i) :
    ∃ e ∈ n.Y, n.v x e ≠ n.v y e := by
  apply Classical.byContradiction
  intro no
  obtain ⟨r,rr,qr⟩ := List.mem_flatten.mp hr
  have eq : parityOver (r.erase q) (n.v x) = parityOver (r.erase q) (n.v y) := by
    apply par_congr
    intro i hi
    obtain ⟨ne,ir⟩ := (nd _ rr).mem_erase_iff.mp hi
    rcases List.mem_append.mp (h.lin.rows _ (List.mem_flatten.mpr ⟨_,rr,ir⟩)) with ix | iy
    · exact he _ ((List.mem_erase_of_ne ne).mpr ix)
    exact Classical.byContradiction fun e => no ⟨_,iy,e⟩
  have hh : parityOver r (n.v x) = parityOver r (n.v y) := (h.holds _ rr).eq hx hy
  rw [par_perm (List.perm_cons_erase qr),par_perm (List.perm_cons_erase qr)] at hh
  change xor (n.v x q) (parityOver (r.erase q) (n.v x)) =
    xor (n.v y q) (parityOver (r.erase q) (n.v y)) at hh
  rw [eq] at hh
  exact hn (Bool.xor_left_inj.mp hh)

theorem Runs.free_reach_column (h : Runs D s n) (hl : Live n.G n.o)
    (nd : ∀ r ∈ n.R, r.Nodup) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hy : e ∈ n.Y) (hd : 3 ≤ n.d e)
    (hf : FreeAt D s n.v (n.X.erase q) q) (hx : D x) (hz : D z)
    (neq : n.v x q ≠ n.v z q) (changed : n.v x e ≠ n.v z e)
    (he : ∀ i ∈ n.X.erase q, n.v x i = n.v z i) :
    Drops D s n q 3 := by
  let k := {n with X := e::n.X.erase q, Y := q::n.Y.erase e}
  have eq : n.U.Perm k.U := by
    refine ((((List.perm_cons_erase hy).append_left n.X).trans List.perm_middle).trans ?_)
    exact ((List.perm_cons_erase hq).append_right _ |>.trans List.perm_middle.symm).cons _
  have lin := h.lin.swap_bit hq hy (z := xorDir (n.v x) (n.v z))
    (fun _ hr => h.holds.diff hx hz hr) (bne_iff_ne.mpr neq) (bne_iff_ne.mpr changed)
    (fun l hl ne => by simp [xorDir,he _ ((List.mem_erase_of_ne ne).mpr hl)])
  have hk : Runs D s k := ⟨lin.program_ports _ _,h.holds,h.wide,h.chain.change
    (fun _ _ => eq.mem_iff.mp) (fun _ i => h.chain.sep (eq.mem_iff.mpr i)),h.sound,h.result⟩
  have ex : e ∈ k.X := List.mem_cons_self
  have er : k.X.erase e = n.X.erase q := by simp [k]
  have free : FreeAt D s k.v (k.X.erase e) e := by
    rw [er]
    intro x hx
    obtain ⟨y,hy,es,agree,diff⟩ := hf x hx
    refine ⟨y,hy,es,agree,fun ee => diff (lin.unique ?_ (fun _ hr => (h.holds _ hr).eq hx hy)
      q (List.mem_append_right _ List.mem_cons_self))⟩
    intro i hi
    exact (List.mem_cons.mp hi).elim (fun eq => eq.symm ▸ ee) (agree i)
  have wide (r) (hr : r ∈ k.R) : 2 ≤ (omitNames [e] r).length := by
    have := h.wide _ hr
    have := length_omit [e] r (by simp)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      (nd _ hr).count] at this
    split at this <;> omega
  have deg : k.d e = n.d e := by
    rw [k.degree (List.mem_append_left _ ex),n.degree (List.mem_append_right _ hy)]
  obtain ⟨m,hm,hmx,hmv,fee⟩ := hk.drop_repeated hl ho ex wide free
  have := show k.gates = n.gates from rfl
  exact ⟨_,hm,hmx.trans er,hmv,by omega⟩

end KnuthNet
