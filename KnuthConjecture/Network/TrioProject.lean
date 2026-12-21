import KnuthConjecture.Network.RenamedInputs

set_option autoImplicit false

/-! # Identifying two primary readings in a ternary sum -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure TrioProject (σ τ : State145) (n : Net) (a : Nat → Nat) (q i j u : Nat)
    (r : Row) (k m : Net) : Prop extends Trio σ n a q i j u r where
  sub : Sub σ τ
  clash : Same τ.Dom (n.port i) (n.port j)
  turned : Runs τ.Dom (target τ) k
  one : Identified (n.turn q r) k u q
  run : Runs τ.Dom (target τ) m
  two : Identified k m i j

namespace Trio
variable (h : Trio σ n a q i j u r)
include h

theorem in_row : i ∈ r := h.row.mem_iff.mpr (by simp)

theorem twice : n.d i = 2 := h.heavy _ h.in_row h.left

theorem once : (n.turn q r).d i = 1 := by
  have := h.turn.one h.basic _ (List.mem_append_left _ h.left) h.in_row
  have := h.twice
  omega

theorem merge (hs : Sub σ τ) (he : Same τ.Dom (n.port i) (n.port j)) :
    Same τ.Dom (n.port q) (n.port u) := by
  have e := h.label.restrict hs.dom
  apply e.trans
  obtain ⟨b,hb⟩ := he
  apply Same.of_phase (b := b)
  intro x hx
  have eq : xor (n.v x i) (n.v x j) = b := hb _ hx
  rw [eq];rfl

theorem turn_normal : Normal (n.turn q r).Y (n.turn q r).R (n.turn q r).P := by
  have off (l) (hl : l ∈ (n.turn q r).Y) : l ∉ r := by
    obtain ⟨ne,hy⟩ := h.fit.run.lin.square.cols.mem_erase_iff.mp hl
    have := (h.fit.run.lin.sep h.left hy).symm
    have := (h.fit.run.lin.sep h.right hy).symm
    have := (h.fit.run.lin.sep h.third hy).symm
    rw [h.row.mem_iff];simp_all
  have eq (l) (hl : l ∈ (n.turn q r).Y) : (n.turn q r).d l = n.d l := by
    have := h.turn.count (List.mem_append_right _ (List.mem_of_mem_erase hl))
    rw [List.count_eq_zero.mpr (off _ hl),Nat.zero_add] at this
    exact this.symm
  refine ⟨fun _ e => h.basic.normal.distinct _ (List.mem_of_mem_erase e),
    (h.turn.run h.fit.run).wide,?_,?_⟩
  · intro l hl
    change 2 ≤ (n.turn q r).d l
    rw [eq _ hl]
    exact h.basic.normal.paid _ (List.mem_of_mem_erase hl)
  intro l hl he
  change 3 ≤ (n.turn q r).d l
  rw [eq _ hl]
  apply h.basic.normal.branch _ (List.mem_of_mem_erase hl)
  rw [(List.perm_cons_erase h.turn.row).flatten.count_eq,List.flatten_cons,List.count_append]
  exact Nat.le_add_left_of_le he

theorem apart (hs : r₂ ∈ (n.turn q r).R) (hx : w ∈ r) (hy : e ∈ r)
    (hw : w ∈ r₂) (he : e ∈ r₂) : w = e := by
  obtain ⟨ne,hr⟩ := h.fit.run.lin.square.rows.mem_erase_iff.mp hs
  exact h.opt.no_pair (nonconstant h.inst (by have := h.big;omega)) h.basic.normal
    _ hr _ h.turn.row ne _ hw hx _ he hy

theorem project (hs : Sub σ τ) (he : Same τ.Dom (n.port i) (n.port j))
    (ho : ¬Fixed τ.Dom (target τ)) :
    ∃ k m, TrioProject σ τ n a q i j u r k m := by
  have run := h.turn.run (h.fit.sub hs).run
  obtain ⟨k,hr,one,_⟩ := run.identify_full (List.mem_cons_of_mem _ h.third)
    List.mem_cons_self (h.fit.run.lin.sep h.third h.turn.aux) (h.merge hs he) ho
  have kx : k.X = n.X := by simp [one.inputs,Net.turn]
  obtain ⟨m,hm,two,_⟩ := hr.identify_full (kx.symm ▸ h.left) (kx.symm ▸ h.right)
    h.distinct.1 (by rw [Net.port,Net.port,one.values];exact he.symm) ho
  exact ⟨k,m,h,hs,he,hr,one,hm,two⟩

end Trio
end KnuthNet
