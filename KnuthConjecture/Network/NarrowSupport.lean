import KnuthConjecture.Network.StagePrice

set_option autoImplicit false

/-! # The limiting case of a four-unit pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure NarrowSupport (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat)
    (I J : Rows) (r : Row) : Prop extends MainCase σ n a where
  pack : Packed n
  rows : SupportRows n q I J
  three : n.d q = 3
  port : q ∈ n.P
  row : r ∈ I
  mem : q ∈ r
  one : I.flatten.count q = 1
  wide : r.length = 4
  thin : ∀ s ∈ I.erase r, s.length = 3 ∧ q ∉ s
  none : ∀ s ∈ I, n.soleInputs s = []
  equal : ∀ s ∈ I, saving n q s = 4

theorem MainCase.narrow (h : MainCase σ n a) (pack : Packed n)
    (hs : SupportRows n q I J) (hd : 3 ≤ n.d q) (hp : q ∈ n.P)
    (hl : ∀ s ∈ I, saving n q s ≤ 4) : ∃ r, NarrowSupport σ n a q I J r := by
  obtain ⟨r,hr,hw⟩ := h.selected pack hs hd
  have := hs.full h.basic hr hw
  have := hl _ hr
  have three : n.d q = 3 := by omega
  have := hs.count h.basic hr
  have hm := List.count_pos_iff.mp (by omega : 0 < r.count q)
  have := count_once (h.basic.normal.distinct _ (hs.row hr)) hm
  have one : I.flatten.count q = 1 := by
    have := (hs.iso.odd hs.aux).mpr rfl
    have := List.count_pos_iff.mpr hp
    rw [Net.d,Net.L,List.count_append,hs.perm.flatten.count_eq,
      List.flatten_append,List.count_append] at three
    omega
  have narrow (s) (he : s ∈ I.erase r) :
      s.length = 3 ∧ q ∉ s ∧ rowWeight n s = 3 ∧ saving n q s = 4 := by
    have hi := List.mem_of_mem_erase he
    have := hl _ hi
    have := hs.count h.basic hi
    have := h.basic.normal.wide _ (hs.row hi)
    have off : q ∉ s := by
      intro hq
      have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨s,he,hq⟩)
      rw [(List.perm_cons_erase hr).flatten.count_eq,List.flatten_cons,List.count_append] at one
      omega
    have := List.count_eq_zero.mpr off
    unfold rowWeight at *
    exact ⟨by omega,off,by omega,by omega⟩
  have := h.lone_wide pack hs hd hr hw hm (fun s he => Nat.le_of_eq (narrow s he).2.2.1)
  unfold rowWeight at *
  refine ⟨r,h,pack,hs,three,hp,hr,hm,one,by omega,
    fun s he => ⟨(narrow s he).1,(narrow s he).2.1⟩,?_,?_⟩
  · intro s he
    apply List.eq_nil_of_length_eq_zero
    change (privateInputs n.X n.R n.P s).length = 0
    rcases List.mem_cons.mp ((List.perm_cons_erase hr).mem_iff.mp he) with rfl | hv
    · omega
    have := narrow s hv
    omega
  · intro s he
    rcases List.mem_cons.mp ((List.perm_cons_erase hr).mem_iff.mp he) with rfl | hv
    · omega
    exact (narrow s hv).2.2.2

namespace NarrowSupport
variable (h : NarrowSupport σ n a q I J r)
include h

theorem heavy (hi : i ∈ n.X) (he : i ∈ I.flatten) : n.d i = 2 := by
  obtain ⟨s,hs,hm⟩ := List.mem_flatten.mp he
  have := h.degrees hi
  apply Classical.byContradiction
  intro hne
  have hh : i ∈ n.soleInputs s := privateInputs.mem.mpr ⟨hm,hi,show n.d i = 1 by omega⟩
  rw [h.none s hs] at hh
  contradiction

end NarrowSupport
end KnuthNet
