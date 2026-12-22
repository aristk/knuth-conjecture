import KnuthConjecture.Network.BlockPort

set_option autoImplicit false

/-! # The blocking bonus from a private partner -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n : Net} {D : Domain} {s : Sig} {i j q k : Nat} {g : Box}
    {X Y P Q : List Nat} {R S I J : Rows} {r : Row} {v : Values}

theorem erase_single (hu : P.count j = 1) : P.erase j = without j P := by
  induction P with
  | nil => contradiction
  | cons t P ih =>
    rw [List.count_cons] at hu
    by_cases e : t = j
    · subst t
      simp only [beq_self_eq_true,ite_true] at hu
      have hn : j ∉ P := List.count_eq_zero.mp (by omega)
      rw [List.erase_cons_head,without,List.filter_cons_of_neg (by simp)]
      exact (List.filter_eq_self.mpr fun i hi => by
          simp [show i ≠ j from fun e => hn (e ▸ hi)]).symm
    simp [e] at hu
    simp [without,e,show P.erase j = _ from ih hu]

theorem FirstAnd.skip_private (h : FirstAnd n g) (run : Runs D s n) (hb : Basic n)
    (ht : ¬Fixed D s) (hi : g.reads i) (hj : g.reads j) (ne : i ≠ j)
    (hf : Fixed D (n.port i)) (hd : Fixed D (n.port g.dst))
    (h1 : n.P.count j = 1) (hr : Ready D n i j k) :
    ∃ m, Runs D s m ∧ m.X ⊆ n.X ∧ m.v = n.v ∧ m.price + k + 2 ≤ n.price := by
  obtain ⟨X,Y,R,hl,hv,hs,hx,hy,hc,hey,hr',hp,hw⟩ := hr.data
  obtain ⟨Z,S,hm,hh,hu,_,fee⟩ := hl.drop_partner hv hs hey hr' hp hw
  let Q := without j (without i n.P)
  have route : Routes D n.v n.v (n.P.erase j) Q := by
    rw [erase_single h1]
    have he : Q = without i (without j n.P) := by
      unfold Q without
      rw [List.filter_filter,List.filter_filter]
      simp only [Bool.and_comm]
    rw [he]
    exact Routes.fix hf _
  have mv : Move D n.v n.X n.Y n.R (n.P.erase j) X Z S Q :=
    ⟨hm,hh,hx,fun _ e => hy _ (hu _ e),route⟩
  obtain ⟨m,run',hmx,hv',fee'⟩ := h.block_move run hb ht hi hj ne hf hd mv
  change cost X Z S Q + 2 ≤ _ at fee
  exact ⟨m,run',fun _ e => hx _ (hmx ▸ e),hv',by omega⟩

theorem FirstAnd.skip_primary (h : FirstAnd n g) (run : Runs D s n) (hb : Basic n)
    (ht : ¬Fixed D s) (hi : g.reads i) (hj : g.reads j)
    (hf : Fixed D (n.port i)) (hd : Fixed D (n.port g.dst))
    (hx : j ∈ n.X) (hu : n.d j = 1)
    (hs : SupportRows n i I J) (hr : r ∈ I) :
    ∃ m, Runs D s m ∧ m.X ⊆ n.X.erase j ∧ m.v = n.v ∧
      m.price + saving n i r + 2 ≤ n.price := by
  have ne := run.lin.sep hx hs.aux
  have hpos := List.count_pos_iff.mpr (h.port hj)
  rw [Net.d,Net.L,List.count_append] at hu
  have zero : j ∉ n.R.flatten := List.count_eq_zero.mp (by omega)
  have hp : n.P.count j = 1 := by omega
  obtain ⟨hl,fee⟩ := run.lin.external hx zero
  have hn := hb.normal.external (run.lin.avoid hx)
  obtain ⟨T,S,Q,hm,hc⟩ := hl.pivot_move hn run.holds hs.aux hf hs.perm hs.iso hr
  have mv : Move D n.v n.X n.Y n.R (n.P.erase j) T (n.Y.erase i) S Q :=
    ⟨hm.lin,hm.holds,fun _ e => List.mem_of_mem_erase (hm.inputs _ e),hm.names,
      by rw [erase_single hp];exact hm.route⟩
  obtain ⟨m,hv,ht',he,hc'⟩ := h.block_move run hb ht hi hj ne.symm hf hd mv
  have count (t) (nt : t ≠ j) :
      (n.R.flatten ++ without j n.P).count t = n.L.count t := by
    rw [Net.L,List.count_append,List.count_append,without,count_filter_keep (by simpa using nt)]
  have priv : privateInputs (n.X.erase j) n.R (without j n.P) r =
      privateInputs n.X n.R n.P r := by
    apply List.filter_congr
    intro t htr
    have nt : t ≠ j := fun e => zero (List.mem_flatten.mpr ⟨r,hs.row hr,e ▸ htr⟩)
    rw [count t nt,Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,List.contains_iff_mem,List.mem_erase_of_ne nt,Net.L]
  rw [directPrice,priv,count i ne.symm] at hc
  refine ⟨m,hv,fun _ e => hm.inputs _ (ht' ▸ e),he,?_⟩
  unfold saving directPrice Net.linearCost Net.L at *
  omega

#print axioms FirstAnd.skip_private
#print axioms FirstAnd.skip_primary

end KnuthNet
