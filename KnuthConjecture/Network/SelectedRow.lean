import KnuthConjecture.Network.ExternalPort

set_option autoImplicit false

/-! # The isolating sum of a branching column contains a row of weight four -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n : Net} {σ : State145} {a : Nat → Nat} {q i j d : Nat} {l : Sig}
    {I J : Rows} {r : Row} {U Z : List Nat}

structure SupportRows (n : Net) (i : Nat) (I J : Rows) : Prop where
  aux : i ∈ n.Y
  perm : n.R.Perm (I ++ J)
  iso : Isolates n.Y I i

def rowWeight (n : Net) (r : Row) := r.length + (privateInputs n.X n.R n.P r).length

abbrev saving (n : Net) (i : Nat) (r : Row) := directPrice n.X n.R n.P i r

theorem Runs.support {D : Domain} {s : Sig} (h : Runs D s n) (hi : i ∈ n.Y) :
    ∃ I J, SupportRows n i I J := by
  obtain ⟨_,_,hp,hs⟩ := h.lin.square.inverse_rows hi
  exact ⟨_,_,hi,hp,hs⟩

namespace SupportRows

variable (h : SupportRows n i I J)
include h

theorem row (hr : r ∈ I) : r ∈ n.R := h.perm.mem_iff.mpr (List.mem_append_left _ hr)

theorem sub : I.flatten ⊆ n.R.flatten := by
  intro t ht
  apply h.perm.flatten.mem_iff.mpr
  rw [List.flatten_append]
  exact List.mem_append_left _ ht

theorem pivot {D : Domain} {s : Sig} (run : Runs D s n) (hr : r ∈ I) : PivotRow n i r :=
  ⟨h.aux,h.row hr,run.lin.square.pivot_erase h.aux h.perm h.iso hr⟩

theorem degree (hb : Basic n) (hi : 3 ≤ n.d i) (hj : j ∈ n.Y)
    (hj' : j ∈ I.flatten) : 3 ≤ n.d j := by
  by_cases e : i = j
  · exact e ▸ hi
  apply hb.normal.branch _ hj
  rw [h.perm.flatten.count_eq,List.flatten_append,List.count_append]
  have := h.iso.two hj hj' e
  omega

theorem count (hb : Basic n) (hr : r ∈ I) :
    saving n i r + 2 + r.count i = rowWeight n r + n.d i := by
  have he := hb.normal.wide r (h.row hr)
  have hc : r.count i ≤ n.d i := by
    rw [Net.d,Net.L,((List.perm_cons_erase (h.row hr)).flatten.append_right _).count_eq,
      List.flatten_cons,List.append_assoc,List.count_append]
    omega
  unfold saving directPrice rowWeight Net.d Net.L at *
  omega

theorem full (hb : Basic n) (hr : r ∈ I) (hw : 4 ≤ rowWeight n r) :
    n.d i + 1 ≤ saving n i r := by
  have hh := h.count hb hr
  have := (hb.normal.distinct _ (h.row hr)).count (a := i)
  split at this <;> omega

theorem allowance_eq :
    allowance n.X I J n.P Z i d =
      (places n.X I).length + ((privateInputs n.X n.R n.P I.flatten).length : Int) +
      (boundary Z I).length + 3 - d - I.length - n.d i := by
  unfold allowance privateInputs Net.d Net.L
  rw [(h.perm.flatten.append_right n.P).count_eq]
  simp only [(h.perm.flatten.append_right n.P).count_eq]

end SupportRows

theorem thin_rows (h : ∀ r ∈ I, r.length = 3 ∧ (privateInputs n.X n.R n.P r).length = 0) :
    I.flatten.length = 3 * I.length ∧ (privateInputs n.X n.R n.P I.flatten).length = 0 := by
  induction I with
  | nil => simp [privateInputs]
  | cons r I ih =>
    obtain ⟨hr,he⟩ := h r List.mem_cons_self
    obtain ⟨hl,hu⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    simp only [privateInputs,List.flatten_cons,List.filter_append,List.length_append,
      List.length_cons] at he hu ⊢
    omega

namespace PaidFront

variable (h : PaidFront σ n a q l)
include h

theorem few (hs : SupportRows n i I J) (hi : 3 ≤ n.d i)
    (hw : ∀ r ∈ I, r.length = 3) : (places n.X I).length ≤ I.length := by
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨r,hr,u,hu,ux,v,hv,vx,ne⟩ := primary_pair
    (fun _ e => h.basic.normal.distinct _ (hs.row e)) hn
  obtain ⟨k,hk,hp⟩ := h.opt.run.row_pivot (hs.row hr)
  have ku := h.opt.run.lin.sep ux hp.aux
  have kv := h.opt.run.lin.sep vx hp.aux
  have perm : [k,u,v].Perm r := perm_of_nodup_subset145 _ _ (by simp [ku.symm,kv.symm,ne])
    (by intro t ht; simp at ht;rcases ht with rfl | rfl | rfl <;> assumption)
    (by rw [hw _ hr];exact Nat.le_refl _)
  have := h.no_branch (hs.row hr) ux vx perm.symm
  have := hs.degree h.basic hi hp.aux (List.mem_flatten.mpr ⟨_,hr,hk⟩)
  omega

theorem selected (hs : SupportRows n i I J) (hi : 3 ≤ n.d i) :
    ∃ r ∈ I, 4 ≤ rowWeight n r := by
  apply Classical.byContradiction
  intro hn
  have hw (r) (hr : r ∈ I) : r.length = 3 ∧ (privateInputs n.X n.R n.P r).length = 0 := by
    have := h.basic.normal.wide _ (hs.row hr)
    have hu : ¬4 ≤ rowWeight n r := fun e => hn ⟨_,hr,e⟩
    unfold rowWeight at hu
    omega
  obtain ⟨hl,hu⟩ := thin_rows hw
  have ht := h.few hs hi (fun _ e => (hw _ e).1)
  have lin := ((Simplifies.refl h.opt.run.lin h.opt.run.holds).perm hs.perm).lin
  obtain ⟨U,Z,hm,he⟩ := hs.iso.minor lin.square hs.aux
  have hc : (places n.X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count lin hs.iso hm he
  have ha := h.positive hs.perm hs.iso he hm (d := 0) (.inl rfl)
  rw [hs.allowance_eq] at ha
  omega

theorem four (hi : i ∈ n.Y) (hd : 3 ≤ n.d i) :
    ∃ I J r, SupportRows n i I J ∧ r ∈ I ∧ 4 ≤ saving n i r := by
  obtain ⟨_,_,hs⟩ := h.opt.run.support hi
  obtain ⟨r,hr,hw⟩ := h.selected hs hd
  exact ⟨_,_,_,hs,hr,Nat.le_trans (Nat.succ_le_succ hd) (hs.full h.basic hr hw)⟩

#print axioms four

end PaidFront
end KnuthNet
