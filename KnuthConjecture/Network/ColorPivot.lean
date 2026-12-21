import KnuthConjecture.Network.ColorNormal
import KnuthConjecture.Network.Swap

set_option autoImplicit false

/-! # Changes on short equations and pivot equations -/

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R S : Rows} {r : Row} {q : Nat} {D : Domain} {v : Values}
    {x y z : Bits}

def OneShort (R : Rows) : Prop :=
  ∀ r ∈ R, r.Nodup ∧ 2 ≤ r.length ∧ (r.length < 3 → WideRows (R.erase r))

theorem Normal.one_short (h : Normal Y S P) (sub : R ⊆ S) (hq : R.flatten.count q ≤ 1) :
    OneShort (R.map (fun r => r.filter (fun i => i != q))) := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  have hw := h.filtered_wide q _ (List.mem_map_of_mem (sub hs))
  refine ⟨(h.distinct s (sub hs)).sublist List.filter_sublist,hw,?_⟩
  intro low
  have := h.wide _ (sub hs)
  have := filtered_count s q
  rw [(List.perm_cons_erase hs).flatten.count_eq,List.flatten_cons,List.count_append] at hq
  have hz : (R.erase s).flatten.count q = 0 := by omega
  have perm := (List.perm_cons_erase hs).map (fun r => r.filter (fun i => i != q))
  rw [List.map_cons] at perm
  have cut := perm.erase (s.filter (fun i => i != q))
  rw [List.erase_cons_head] at cut
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (cut.mem_iff.mp ha)
  have := filtered_count b q
  have := h.wide _ (sub (List.mem_of_mem_erase hb))
  have he : q ∉ b := fun e => List.count_eq_zero.mp hz (List.mem_flatten.mpr ⟨_,hb,e⟩)
  have := List.count_eq_zero.mpr he
  omega

def OneMoving (D : Domain) (v : Values) (Y : List Nat) (S : Rows) : Prop :=
  ∀ ⦃x y z⦄, D x → D y → D z → QuietRows v x y z S →
    ∃ q, ∀ i ∈ Y, i ≠ q → v x i = v y i ∧ v x i = v z i

theorem Lin.few_colors (h : Lin X Y R P) (hv : Holds D v R) (hp : Solvent Y R P)
    (hs : OneShort R) :
    ∃ Z S Q, Simplifies D v X Y R P Z S Q ∧ Normal Z S Q ∧
      (cost X Y R P = cost X Z S Q → RowTest D v X R S ∧ OneMoving D v Y S) := by
  by_cases hw : WideRows R
  · obtain ⟨_,_,_,k,hn,hk⟩ := h.color_normal hv
    refine ⟨_,_,_,k,hn,fun eq => ⟨hk eq hp,?_⟩⟩
    intro x y z hx hy hz ht
    have hh := (hk eq hp).back hw hx hy hz ht
    exact ⟨0,fun _ e _ => ⟨hh.1 _ (h.square.det.mem e),hh.2 _ (h.square.det.mem e)⟩⟩
  obtain ⟨r,hr,lt⟩ : ∃ r ∈ R, r.length < 3 := by
    apply Classical.byContradiction
    exact fun no => hw (fun r e => Nat.le_of_not_gt fun h => no ⟨_,e,h⟩)
  have start := (ColorReduction.refl h hv hp).perm (List.perm_cons_erase hr)
  obtain ⟨nd,le,wide⟩ := hs r hr
  rcases short_case start.lin.square nd lt with ⟨i,hi,rfl⟩ | ⟨i,hi,j,ne,e⟩
  · contradiction
  let f := fun u : Nat => if u = i then j else u
  obtain ⟨hk,_⟩ := (start.row e).two hi ne
  obtain ⟨_,_,_,k,hn,test⟩ := hk.lin.color_normal hk.holds
  refine ⟨_,_,_,hk.toSimplifies.trans k,hn,?_⟩
  intro eq
  have tk := test (by have := k.cost_le;have := hk.cost_le;omega) hk.paid
  refine ⟨hk.test.trans tk,?_⟩
  intro x y z hx hy hz ht
  have w : WideRows ((R.erase r).map (fun r => r.map f)) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [List.length_map];exact wide lt _ hb
  have hh := tk.back w hx hy hz ht
  refine ⟨i,?_⟩
  intro u hu neu
  have hm := hk.lin.square.det.mem ((List.mem_erase_of_ne neu).mpr hu)
  exact ⟨hh.1 _ hm,hh.2 _ hm⟩

/-! ## Two different changes need four positions in a pivot equation -/

theorem not_quiet_pair (h : ¬QuietOn v x y r) (nd : r.Nodup) (hv : Fixed D (par v r))
    (hx : D x) (hy : D y) :
    ∃ i ∈ r, ∃ j ∈ r, i ≠ j ∧ v x i ≠ v y i ∧ v x j ≠ v y j := by
  obtain ⟨i,hi,ne⟩ : ∃ i ∈ r, v x i ≠ v y i := by
    apply Classical.byContradiction
    exact fun no => h (fun i e => Classical.byContradiction fun c => no ⟨_,e,c⟩)
  have he : par v r = par v (i :: r.erase i) :=
    funext fun _ => par_perm (List.perm_cons_erase hi) _
  rw [he] at hv
  apply Classical.byContradiction
  intro no
  apply ne
  apply QuietOn.head _ hv hx hy
  intro j hj
  obtain ⟨ji,hr⟩ := nd.mem_erase_iff.mp hj
  exact Classical.byContradiction fun e => no ⟨_,hi,_,hr,ji.symm,ne,e⟩

theorem filtered_changes (h : ¬QuietOn v x y r) (nd : r.Nodup) (hv : Fixed D (par v r))
    (hx : D x) (hy : D y) (hf : Fixed D (wire v q)) :
    ∃ i ∈ r.filter (fun i => i != q), ∃ j ∈ r.filter (fun i => i != q),
      i ≠ j ∧ v x i ≠ v y i ∧ v x j ≠ v y j := by
  obtain ⟨i,hi,j,hj,ne,ei,ej⟩ := not_quiet_pair h nd hv hx hy
  obtain ⟨_,hold⟩ := hf
  have off (l) (e : v x l ≠ v y l) : l ≠ q := by
    intro eq
    exact e (eq.symm ▸ (hold x hx).trans (hold y hy).symm)
  exact ⟨i,List.mem_filter.mpr ⟨hi,by simp [off i ei]⟩,j,List.mem_filter.mpr ⟨hj,by simp [off j ej]⟩,
    ne,ei,ej⟩

theorem small_plain (nd : r.Nodup) (hv : Fixed D (par v r)) (hx : D x) (hy : D y) (hz : D z)
    (hf : Fixed D (wire v q)) (hs : (r.filter (fun i => i != q)).length ≤ 3)
    (ha : DisjointChange v r x y z) : Plain v x y z r := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,g⟩ := not_or.mp bad
  obtain ⟨i,hi,j,hj,ij,ei,ej⟩ := filtered_changes f nd hv hx hy hf
  obtain ⟨a,ha',b,hb,ab,ea,eb⟩ := filtered_changes g nd hv hx hz hf
  have off {l k} (hl : l ∈ r.filter (fun i => i != q)) (el : v x l ≠ v y l)
      (ek : v x k ≠ v z k) : l ≠ k := by
    rintro rfl
    exact ek ((ha l (List.mem_filter.mp hl).1).resolve_left el)
  have := nodup_length_le145 [i,j,a,b] _ (by
    simp [ij,ab,off hi ei ea,off hi ei eb,off hj ej ea,off hj ej eb])
    (show [i,j,a,b] ⊆ r.filter (fun i => i != q) by simp [hi,hj,ha',hb])
  change 4 ≤ _ at this
  omega

theorem moving_aux (h : ¬QuietOn v x y r) (nd : r.Nodup) (hv : Fixed D (par v r))
    (hx : D x) (hy : D y) (hf : Fixed D (wire v q))
    (hu : r ⊆ X ++ Y) (one : SingleChange v X x y) :
    ∃ i ∈ Y.erase q, v x i ≠ v y i := by
  obtain ⟨i,hi,j,hj,ne,ei,ej⟩ := filtered_changes h nd hv hx hy hf
  have step {u} (he : u ∈ r.filter (fun i => i != q)) : u ∈ X ∨ u ∈ Y.erase q := by
    obtain ⟨hr,neq⟩ := List.mem_filter.mp he
    exact (List.mem_append.mp (hu hr)).imp_right fun hy =>
      (List.mem_erase_of_ne (by simpa using neq)).mpr hy
  rcases step hi with ix | iy
  · rcases step hj with jx | jy
    · exact (ne (one i ix j jx ei ej)).elim
    exact ⟨j,jy,ej⟩
  exact ⟨i,iy,ei⟩

theorem large_plain (nd : r.Nodup) (hv : Fixed D (par v r)) (hx : D x) (hy : D y) (hz : D z)
    (hf : Fixed D (wire v q)) (hu : r ⊆ X ++ Y) (ha : DisjointChange v Y x y z)
    (one : SingleChange v X x y) (two : SingleChange v X x z)
    (few : OneMoving D v (Y.erase q) S) (ht : QuietRows v x y z S) :
    Plain v x y z r := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨f,g⟩ := not_or.mp bad
  obtain ⟨i,hi,ei⟩ := moving_aux f nd hv hx hy hf hu one
  obtain ⟨j,hj,ej⟩ := moving_aux g nd hv hx hz hf hu two
  obtain ⟨u,h⟩ := few hx hy hz ht
  have iu : i = u := Classical.byContradiction fun e => ei (h i hi e).1
  have ju : j = u := Classical.byContradiction fun e => ej (h j hj e).2
  subst i;subst j
  exact ej ((ha u (List.mem_of_mem_erase hi)).resolve_left ei)

end KnuthNet
