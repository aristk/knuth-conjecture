import KnuthConjecture.Network.QuietPorts

set_option autoImplicit false

/-! # Exact deletion of the two opposite signs without changing the surviving ANDs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

namespace QuietCore
variable (h : QuietCore σ n a q i j r p b g T w H L f o)
include h

local notation "D" => Opp σ (a i) (a j) b
local notation "N" => n.coreNet q r g T H
local notation "J₀" => n.quiet q r H f o

local notation "J₁" => Net.forget J₀ j

theorem column (hj : n.d j = 1) (hs : s ∈ (J₁).R) (hi : i ∈ s) :
    ∃ c ∈ n.Y.erase q, c ∈ s ∧
      let t := {J₁ with X := n.omitPair i j, Y := (n.Y.erase q).erase c, R := (n.R.erase r).erase s}
      Runs D (target σ) t ∧ t.price + 8 ≤ n.price ∧ s.length = 3 ∧ c ∉ t.L := by
  have hh := h.reduced hj
  have inp : i ∈ (J₁).X := (List.mem_erase_of_ne h.toRowPair.ne).mpr h.left
  have hd : (J₁).d i = 1 := by
    have := (h.one hj).2
    rw [(N).degree (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.left)))] at this
    change L.length + ((n.R.erase r).flatten.count i + (refs H n.o).count i) = 1 at this
    have pos := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,hs,hi⟩)
    have no := mt (h.port (List.mem_append_left _ h.left)).mp (h.separated hj)
    rw [(J₁).degree (List.mem_append_left _ inp)]
    change (n.R.erase r).flatten.count i + (refs (rewrite f H) o).count i = 1
    change 0 < (n.R.erase r).flatten.count i at pos
    rw [List.count_eq_zero.mpr no]
    omega
  have nd (a) (ha : a ∈ (J₁).R) := h.basic.normal.distinct _ (List.mem_of_mem_erase ha)
  have hp := List.perm_cons_erase hs
  obtain ⟨c,hc,cs,run,degree,perm⟩ := hh.promote nd inp hd hp hi
  let v := {J₁ with X := c :: n.omitPair i j, Y := (n.Y.erase q).erase c, R := (n.R.erase r).erase s}
  change Runs D (target σ) v at run
  have hv : c ∈ v.X := List.mem_cons_self
  have free : FreeAt D (target σ) v.v (v.X.erase c) c := by
    have he := FreeAt.pivot (i := i) (b := c) (n := J₁) h.selects hh hs hi (nd _ hs) run perm rfl rfl
    change FreeAt D (target σ) v.v ((c :: n.omitPair i j).erase c) c
    rw [List.erase_cons_head]
    exact he
  have wide (a) (e : a ∈ v.R) : 2 ≤ (omitNames [c] a).length :=
    (single_width h.basic c a (List.mem_of_mem_erase (List.mem_of_mem_erase e))).1
  obtain ⟨m,hm,mx,mv,mg⟩ := run.drop_repeated h.living h.varies hv wide free
  have drop : v.gates + s.length = (J₀).gates + 2 := by
    have fee := hh.gates
    rw [hp.length_eq,hp.flatten.length_eq,List.length_cons,List.flatten_cons,List.length_append] at fee
    have := run.gates
    change (J₀).gates + 2 * (((n.R.erase r).erase s).length + 1) =
      s.length + ((n.R.erase r).erase s).flatten.length + (rewrite f H).length at fee
    change v.gates + 2 * ((n.R.erase r).erase s).length =
      ((n.R.erase r).erase s).flatten.length + (rewrite f H).length at this
    omega
  have he : v.X.erase c = n.omitPair i j := List.erase_cons_head _ _
  have := h.must hm (mx.trans he) mv
  have := hh.wide _ hs
  have hlen : s.length = 3 := by omega
  have hno : c ∉ v.L := List.count_eq_zero.mp (show v.d c = 0 by omega)
  let t := v.forget c
  have run' : Runs D (target σ) t := run.erase_input hv hno
  have tx : t.X = n.omitPair i j := he
  have no : c ∉ t.L := by
    intro e
    apply hno
    rcases List.mem_append.mp e with u | u
    · exact List.mem_append_left _ u
    exact List.mem_append_right _ (mem_ports.mpr ⟨(mem_ports.mp u).1,List.mem_append_left _ hv⟩)
  have price : t.price + 8 ≤ n.price := by
    have hp := h.fee'
    have hlen' := Net.pair_length h.left h.right h.toRowPair.ne
    rw [Net.price,tx]
    rw [Net.price] at hp
    change (J₀).gates + n.X.length + L.length + 5 ≤ _ at hp
    change v.gates + _ + 8 ≤ _
    omega
  refine ⟨_,hc,cs,?_⟩
  have et : t = {J₁ with X := n.omitPair i j, Y := (n.Y.erase q).erase c, R := (n.R.erase r).erase s} := by simp [t,v,Net.forget]
  exact et ▸ (show Runs D (target σ) t ∧ t.price + 8 ≤ n.price ∧ s.length = 3 ∧ c ∉ t.L from
    ⟨run',price,hlen,no⟩)

theorem erase (hj : n.d j = 1) :
    ∃ m, Runs D (target σ) m ∧ m.X = n.omitPair i j ∧ m.v = n.v ∧ m.G = rewrite f H ∧
      m.o = o ∧ m.price + 8 ≤ n.price ∧ m.R.Sublist n.R := by
  by_cases he : i ∈ (n.R.erase r).flatten
  · obtain ⟨s,hs,hi⟩ := List.mem_flatten.mp he
    obtain ⟨_,_,_,run,fee,_⟩ := h.column hj hs hi
    exact ⟨_,run,rfl,rfl,rfl,rfl,fee,List.erase_sublist.trans List.erase_sublist⟩
  have hm : i ∈ (J₁).X := (List.mem_erase_of_ne h.toRowPair.ne).mpr h.left
  have e := h.separated hj
  have hz : (N).d i = 0 := by
    rw [(N).degree (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.left)))]
    change (n.R.erase r).flatten.count i + (refs H n.o).count i = 0
    rw [List.count_eq_zero.mpr he,List.count_eq_zero.mpr e]
  have hh : i ∉ (J₁).L := fun he' => (List.mem_append.mp he').elim he
    (fun hr => e ((h.port (List.mem_append_left _ h.left)).mp (mem_ports.mp hr).1))
  refine ⟨_,(h.reduced hj).erase_input hm hh,rfl,rfl,rfl,rfl,?_,List.erase_sublist⟩
  have := (h.one hj).2
  have hp := h.fee'
  have := Net.pair_length h.left h.right h.toRowPair.ne
  rw [Net.price] at hp ⊢
  change (J₀).gates + n.X.length + L.length + 5 ≤ _ at hp
  change (J₀).gates + (n.omitPair i j).length + 8 ≤ _
  omega

end QuietCore

#print axioms QuietCore.erase
end KnuthNet
