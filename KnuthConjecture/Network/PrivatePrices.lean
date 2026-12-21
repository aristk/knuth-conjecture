import KnuthConjecture.Network.PrivateFace

set_option autoImplicit false

/-! # The possible price pairs at a private operand -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

namespace PrivateFace
variable (h : PrivateFace σ n a q l g i j r s K t p b I J)
include h

theorem widths : 3 ≤ r.length ∧ r.length ≤ 4 ∧ 3 ≤ s.length ∧ s.length ≤ 4 := by
  obtain ⟨_,_,_,_,_,h'⟩ := h.swap.private_face
  have h1 := h.four
  have h2 := h'.four
  unfold rowWeight at h1 h2
  exact ⟨h.opt.run.wide _ h.ends.left.row,by omega,h.opt.run.wide _ h.ends.right.row,by omega⟩

theorem three_cases (len : r.length = 3) :
    (∃ x ∈ n.X, ∃ y ∈ n.X, r.Perm [i,x,y]) ∨
    (∃ x ∈ n.Y, ∃ y ∈ n.Y, r.Perm [i,x,y]) := by
  have hm := h.ends.left
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos
    (show 0 < (r.erase i).length by rw [List.length_erase_of_mem hm.mem,len]; decide)
  have nd := h.basic.normal.distinct _ hm.row
  obtain ⟨ne,xr⟩ := nd.mem_erase_iff.mp hx
  obtain ⟨y,hp⟩ := three_perm len hm.mem xr ne.symm
  have sub (u) (hu : u ∈ r) := h.opt.run.lin.rows u (List.mem_flatten.mpr ⟨_,hm.row,hu⟩)
  have yr : y ∈ r := hp.mem_iff.mpr (by simp)
  have yn : i ≠ y := by have := hp.nodup_iff.mp nd; simp at this; exact this.1.2
  have elem (u) (hu : u ∈ r) (neq : u ≠ i) : u = x ∨ u = y := by
    simpa [neq] using hp.mem_iff.mp hu
  rcases List.mem_append.mp (sub _ xr) with xx | xy <;>
      rcases List.mem_append.mp (sub _ yr) with yx | yy
  · exact .inl ⟨_,xx,_,yx,hp⟩
  · exact (h.no_pair_aux yy yn yr (fun u e ni ny => ((elem u e ni).resolve_right ny).symm ▸ xx)).elim
  · exact (h.no_pair_aux xy ne.symm xr (fun u e ni nx => ((elem u e ni).resolve_left nx).symm ▸ yx)).elim
  exact .inr ⟨_,xy,_,yy,hp⟩

theorem off (hx : x ∈ n.Y) (ne : i ≠ x) (xr : x ∈ r) :
    ∃ a ∈ I, a ≠ r ∧ x ∈ a := by
  have hp := List.perm_cons_erase h.inside
  have hn := h.rows.iso.two hx (List.mem_flatten.mpr ⟨_,h.inside,xr⟩) ne
  rw [hp.flatten.count_eq,List.flatten_cons,List.count_append,
    count_once (h.basic.normal.distinct _ h.ends.left.row) xr] at hn
  obtain ⟨a,ha,hm⟩ := List.mem_flatten.mp (List.count_pos_iff.mp
    (show 0 < (I.erase r).flatten.count x by omega))
  have nd := (List.nodup_append.mp (h.rows.perm.nodup_iff.mp h.opt.run.lin.square.rows)).1
  exact ⟨_,List.mem_of_mem_erase ha,(nd.mem_erase_iff.mp ha).1,hm⟩

theorem pair_value (hp : r.Perm [i,x,y]) (d) :
    Same (cut11 σ t p d).Dom (n.port x) (n.port y) := by
  have he := h.opt.run.holds _ h.ends.left.row
  rw [show par n.v r = par n.v [i,x,y] from funext (fun z => par_perm hp (n.v z))] at he
  change Fixed σ.Dom (fun z => xor (n.v z i) (xor (n.v z x) (xor (n.v z y) false))) at he
  simp only [Bool.xor_false] at he
  exact ((show Same σ.Dom (n.port i) (fun z => xor (n.port x z) (n.port y z))
    from he).symm.restrict (h.cut.sub d).dom).fixed (h.cut.fixed d)

theorem projection (hc : cost11 σ t p d ≤ 8) :
    ∃ m, Grant (cut11 σ t p d) m l ∧ m.price + 3 ≤ n.price ∧
      Separates (cut11 σ t p d).Dom m ∧
      (m.X = n.X ∨ ∃ x ∈ n.X, ∃ y ∈ n.X, r.Perm [i,x,y]) ∧ m.v = n.v := by
  have ht := h.grant.sub (h.cut.sub d)
  have big := h.big
  unfold cost11 at hc
  have vary := varies_large ht.inst (by omega)
  have clear (u) (hu : u ∈ I) := (h.rows.pivot h.opt.run hu).clear ht.run h.basic (h.cut.fixed d)
  by_cases pair : ∃ x ∈ n.X, ∃ y ∈ n.X, r.Perm [i,x,y]
  · obtain ⟨x,hx,y,hy,hr⟩ := pair
    have ne : x ≠ y := by
      have nd := hr.nodup_iff.mp (h.basic.normal.distinct _ h.ends.left.row)
      simp at nd; exact nd.2
    have eq := h.pair_value hr d
    obtain ⟨_,_,mv,_,fee,_⟩ := clear r h.inside
    obtain ⟨m,_,hm,he,le⟩ := ht.run.move h.basic vary mv
    have same : Same (cut11 σ t p d).Dom (m.port x) (m.port y) := by rw [Net.port,Net.port,hm.val]; exact eq
    obtain ⟨w,run,hX,hv,price,_⟩ := hm.run.identify (he.symm ▸ hy) (he.symm ▸ hx) ne.symm same vary
    rw [he] at hX
    rw [hm.val] at hv
    refine ⟨w,ht.keep run (fun _ e => List.mem_of_mem_erase (hX ▸ e))
      (by intro u _;rw [Net.port,hv]; rfl),?_,?_,.inr ⟨_,hx,_,hy,hr⟩,hv⟩
    · have := hr.length_eq
      simp only [List.length_cons,List.length_nil] at this
      have := h.ends.left.degree
      have := count_once (h.basic.normal.distinct _ h.ends.left.row) h.ends.left.mem
      omega
    intro z h1 u h2 ha
    rw [hv,hX] at ha
    apply h.separates _ ((h.cut.sub d).dom _ h1) _ ((h.cut.sub d).dom _ h2)
    intro k hk
    by_cases e : k = x
    · subst k
      exact eq.agree h1 h2 (ha _ ((List.mem_erase_of_ne ne.symm).mpr hy))
    exact ha _ ((List.mem_erase_of_ne e).mpr hk)
  obtain ⟨w,hw,len⟩ : ∃ w ∈ I, w.length = 4 ∨ w ≠ r := by
    by_cases len : r.length = 3
    · obtain ⟨x,hx,_,_,hp⟩ := (h.three_cases len).resolve_left pair
      have nd := hp.nodup_iff.mp (h.basic.normal.distinct _ h.ends.left.row)
      simp at nd
      obtain ⟨a,ha,ne,_⟩ := h.off hx nd.1.1 (hp.mem_iff.mpr (by simp))
      exact ⟨_,ha,.inr ne⟩
    have := h.widths
    exact ⟨_,h.inside,.inl (by omega)⟩
  obtain ⟨_,_,mv,_,fee,_⟩ := clear w hw
  obtain ⟨m,_,hm,he,le⟩ := ht.run.move h.basic vary mv
  refine ⟨m,ht.rebuilt hm,?_,?_,.inl he,hm.val⟩
  · have := h.ends.left.degree
    rcases len with e | e
    · have := (h.basic.normal.distinct _ (h.rows.row hw)).count (a := i)
      split at this <;> omega
    obtain ⟨_,_,hn⟩ := h.thin hw e
    have := List.count_eq_zero.mpr hn
    omega
  intro z h1 u h2 ha
  rw [he,hm.val] at ha
  exact h.separates _ ((h.cut.sub d).dom _ h1) _ ((h.cut.sub d).dom _ h2) ha

#print axioms projection

theorem primary_block (hx : x ∈ n.X) (hy : y ∈ n.X) (hr : r.Perm [i,x,y])
    (hc : cost11 σ t p b ≤ 8) :
    ∃ m, Grant (cut11 σ t p b) m l ∧ m.price + s.length + 2 ≤ n.price ∧
      Separates (cut11 σ t p b).Dom m := by
  have ht := h.grant.sub (h.cut.sub b)
  have no := h.big
  unfold cost11 at hc
  obtain ⟨m,hm,mx,mv,fee⟩ := h.clear (M := []) (h.cut.sub b) (by omega)
    (h.cut.fixed b) h.cut.blocked (by simp) (by simp) (by simp) (by simp)
  have ne : x ≠ y := by
    have nd := hr.nodup_iff.mp (h.basic.normal.distinct _ h.ends.left.row)
    simp at nd; exact nd.2
  rw [show omitNames [] n.X = n.X from List.filter_eq_self.mpr (by simp)] at mx
  have eq := h.pair_value hr b
  have same : Same (cut11 σ t p b).Dom (m.port x) (m.port y) :=
    by rw [Net.port,Net.port,mv]; exact eq
  obtain ⟨w,run,hX,hv,price,_⟩ := hm.run.identify (mx.symm ▸ hy) (mx.symm ▸ hx) ne.symm same
    (varies_large ht.inst (by omega))
  rw [mx] at hX
  rw [mv] at hv
  refine ⟨w,ht.keep run (fun _ e => List.mem_of_mem_erase (hX ▸ e))
    (by intro u _;rw [Net.port,hv]; rfl),?_,?_⟩
  · have := hr.length_eq
    simp at this fee
    omega
  intro z h1 u h2 ha
  rw [hv,hX] at ha
  apply h.separates _ ((h.cut.sub b).dom _ h1) _ ((h.cut.sub b).dom _ h2)
  intro k hk
  by_cases e : k = x
  · subst k
    exact eq.agree h1 h2 (ha _ ((List.mem_erase_of_ne ne.symm).mpr hy))
  exact ha _ ((List.mem_erase_of_ne e).mpr hk)

theorem block_five (hc : cost11 σ t p b ≤ 8) :
    ∃ m, Grant (cut11 σ t p b) m l ∧ m.price + 5 ≤ n.price := by
  have hv := h.widths
  have ht := h.grant.sub (h.cut.sub b)
  have big := h.big
  by_cases hr : r.length = 3
  · rcases h.three_cases hr with ⟨_,hx,_,hy,hp⟩ | ⟨x,hx,_,_,hp⟩
    · obtain ⟨m,hm,fee,_⟩ := h.primary_block hx hy hp hc
      exact ⟨m,hm,by omega⟩
    have nd := hp.nodup_iff.mp (h.basic.normal.distinct _ h.ends.left.row)
    simp at nd
    obtain ⟨a,ha,ne,_⟩ := h.off hx nd.1.1 (hp.mem_iff.mpr (by simp))
    have he := h.ends.right
    have ready := ht.run.ready_pivot h.basic h.rows.aux
      (fun w hw jw iw => (separate_columns h.opt.run.lin h.rows.aux he.aux h.ends.ne
        h.ends.left.single he.single hw jw iw).elim) (h.cut.fixed b) he.aux he.single he.port
      h.ends.ne h.rows.perm h.rows.iso ha
    unfold cost11 at hc
    obtain ⟨m,run,hx,hv',fee⟩ := h.ends.gate.skip_private ht.run h.basic
      (varies_large ht.inst (by omega)) h.ends.one h.ends.two h.ends.ne (h.cut.fixed b)
      h.cut.blocked he.port ready
    obtain ⟨_,w,ni⟩ := h.thin ha ne
    have := h.rows.count h.basic ha
    have := List.count_eq_zero.mpr ni
    have := h.ends.left.degree
    unfold saving at *
    exact ⟨_,ht.keep run hx (by intro t _;rw [Net.port,hv'];rfl),by omega⟩
  unfold cost11 at hc
  obtain ⟨m,hm,_,_,fee⟩ := h.clear (M := []) (h.cut.sub b) (by omega)
    (h.cut.fixed b) h.cut.blocked (by simp) (by simp) (by simp) (by simp)
  exact ⟨m,hm,by omega⟩

theorem prices :
    (cost11 σ t p b = 6 ∧ cost11 σ t p (!b) = 6) ∨
    (cost11 σ t p b = 8 ∧ cost11 σ t p (!b) = 4) := by
  have big := h.big
  have low : 6 ≤ cost11 σ t p b := by
    apply Int.le_of_not_gt
    intro hn
    obtain ⟨m,hm,fee⟩ := h.block_five (by omega)
    have := h.cut.rank b
    unfold cost11 at hn
    have := h.limit hm (by omega) (by omega)
    unfold bill at this
    omega
  have other : 4 ≤ cost11 σ t p (!b) := by
    apply Int.le_of_not_gt
    intro hn
    obtain ⟨m,hm,fee,_⟩ := h.projection (d := !b) (by omega)
    have := h.cut.rank (!b)
    unfold cost11 at hn
    have := h.limit hm (by omega) (by omega)
    unfold bill at this
    omega
  have := cost_avg11 h.grant.inst t h.cut.pivot b
  have := cost_even11 σ t p b
  have := cost_even11 σ t p (!b)
  have eq : cost11 σ t p b + cost11 σ t p (!b) = 12 ∨
      cost11 σ t p b + cost11 σ t p (!b) ≤ 10 := by omega
  rcases eq with eq | eq
  · omega
  have can := cost_pair11 h.grant.inst t h.cut.pivot b
  dsimp only at can
  omega

#print axioms prices

end PrivateFace
end KnuthNet
