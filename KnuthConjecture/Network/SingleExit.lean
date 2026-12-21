import KnuthConjecture.Network.RestSelector

set_option autoImplicit false

/-! # The free pair reaches at most one of the two ANDs directly -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

/-- The extra wire outside the surviving program, either in the
    matrix or in the erased part of the program. -/
structure SingleExit (σ : State145) (n : Net) (i j q : Nat) (H L : Program) (e : Nat) : Prop where
  ne : e ≠ q
  lost : ∀ F ∈ L, F.dst = e
  absent : e ∉ refs H n.o
  stable : ∀ v v', σ.Dom v → σ.Dom v' → n.v v q = n.v v' q →
    (∀ l ∈ n.X, l ≠ i → l ≠ j → n.v v l = n.v v' l) →
    ∀ l ∈ n.U, l ≠ i → l ≠ j → l ≠ e → n.v v l = n.v v' l


namespace QuietCore
variable (h : QuietCore σ n a q i j r p b g T w H L f o)
include h

local notation "D" => Opp σ (a i) (a j) b
local notation "N" => n.coreNet q r g T H
local notation "J₀" => n.quiet q r H f o

local notation "J₁" => Net.forget J₀ j

theorem unused_j (hj : n.d j = 1) : j ∉ (n.R.erase r).flatten ∧ j ∉ refs H n.o := by
  have hn := (h.one hj).1
  refine ⟨fun e => hn (List.mem_append_left _ e),fun e => hn (List.mem_append_right _
    (mem_ports.mpr ⟨?_,List.mem_append_left _ h.right⟩))⟩
  exact (h.port (List.mem_append_left _ h.right)).mpr e

theorem single_exit (hj : n.d j = 1) : ∃ e, SingleExit σ n i j q H L e := by
  have nj := h.unused_j hj
  have lin := h.fit.run.lin
  have nd := (List.nodup_append.mp lin.names).2.1
  by_cases hi : i ∈ (n.R.erase r).flatten
  · obtain ⟨s,hs,hi⟩ := List.mem_flatten.mp hi
    have le : L = [] := by
      have := (h.one hj).2
      have pos := List.count_pos_iff.mpr (show i ∈ (N).L from
        List.mem_append_left _ (List.mem_flatten.mpr ⟨_,hs,hi⟩))
      change 0 < (N).d i at pos
      exact List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨e,he,_,run,_,_,no⟩ := h.column hj hs hi
    let t := {J₁ with X := n.omitPair i j, Y := (n.Y.erase q).erase e, R := (n.R.erase r).erase s}
    change Runs D (target σ) t at run
    change e ∉ t.L at no
    have neu := nd.mem_erase_iff.mp he
    have eu : e ∈ n.U := List.mem_append_right _ neu.2
    refine ⟨e,neu.1,by simp [le],?_,?_⟩
    · intro er
      have mem : e ∈ refs t.G t.o := (h.port eu).mpr er
      rcases List.mem_append.mp (run.chain.cover _ mem) with hu | hu
      · exact no (List.mem_append_right _ (mem_ports.mpr ⟨mem,hu⟩))
      obtain ⟨C,hc,ce⟩ := mem_ids.mp hu
      obtain ⟨A,ha,im⟩ := List.mem_filterMap.mp (show C ∈ rewrite f H from hc)
      exact h.core.sep (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ eu))
        (mem_ids.mpr ⟨_,ha,(Box.of_image im).2.2.1.trans ce⟩)
    intro v v' hv hv' hq old l hl li lj le
    by_cases eq : l = q
    · exact eq ▸ hq
    refine run.lin.unique (x := n.v v) (y := n.v v') ?_ ?_ l ?_
    · intro l hl
      obtain ⟨hl,li,lj⟩ := (Net.member_pair lin.inputs).mp hl
      exact old l hl li lj
    · intro s hs
      exact (h.fit.run.holds _ (List.mem_of_mem_erase (List.mem_of_mem_erase hs))).eq hv hv'
    rcases List.mem_append.mp hl with hx | hy
    · exact List.mem_append_left _ ((Net.member_pair lin.inputs).mpr ⟨hx,li,lj⟩)
    exact List.mem_append_right _ ((List.mem_erase_of_ne le).mpr ((List.mem_erase_of_ne eq).mpr hy))
  have agree (v v') (hv : σ.Dom v) (hv' : σ.Dom v') (hq : n.v v q = n.v v' q)
      (old : ∀ l ∈ n.X, l ≠ i → l ≠ j → n.v v l = n.v v' l) (l) (hl : l ∈ n.U)
      (li : l ≠ i) (lj : l ≠ j) : n.v v l = n.v v' l := by
    refine (h.turn.run h.fit.run).enclosed (fun t => t = i ∨ t = j) ?_ hv hv' ?_
      l (h.turn.names.mem_iff.mp hl) (not_or.mpr ⟨li,lj⟩)
    · intro R hr t ht e
      rcases e with rfl | rfl
      · exact (hi (List.mem_flatten.mpr ⟨_,hr,ht⟩)).elim
      exact (nj.1 (List.mem_flatten.mpr ⟨_,hr,ht⟩)).elim
    intro t ht hn
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hq
    exact old _ ht (not_or.mp hn).1 (not_or.mp hn).2
  by_cases el : L = []
  · exact ⟨i,fun e => lin.out h.turn.aux (e ▸ h.left),by simp [el],h.separated hj,
      fun v v' hv hv' hq old l hl li lj _ => agree v v' hv hv' hq old l hl li lj⟩
  obtain ⟨F,hF⟩ := List.exists_mem_of_ne_nil L el
  obtain ⟨eq,_⟩ := h.lost hF
  exact ⟨F.dst,fun e => (h.unused hF).1 (by simp [e,show q ∈ n.U from List.mem_append_right _ h.turn.aux]),
    by simp [eq],(h.unused hF).2.2,fun v v' hv hv' hq old l hl li lj _ => agree v v' hv hv' hq old l hl li lj⟩

end QuietCore
end KnuthNet
