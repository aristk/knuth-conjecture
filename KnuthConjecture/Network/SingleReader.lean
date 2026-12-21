import KnuthConjecture.Network.SingleSource

set_option autoImplicit false

/-! # Recover the private reader before a single transmission -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace SingleMark
variable (h : SingleMark D s n m q f)
include h

theorem through (diff : ∀ g ∈ n.G, g.a ≠ g.b) (hi : i ∈ m.X) (hd : m.d i = 1)
    (hg : g ∈ m.G) (gi : g.reads i) (ha : A ∈ n.G) (ne : A ≠ g)
    (ae : A.reads e) (ei : f e = some i) (old : g ∈ n.G) :
    f A.dst = some i ∧ A.reads q := by
  obtain ⟨_,route⟩ := h.routes h.before.chain diff h.zero
  have hit : A.receives f i := ae.elim (fun h => .inl (h ▸ ei)) (fun h => .inr (h ▸ ei))
  rcases route.carry _ ha _ hit (by simp) with ⟨B,hb,im⟩ | ⟨eq,_⟩
  · have eq := (Net.private_reader hi hd hg gi).2.only _ hb (Box.reads.push im ae ei)
    exact (ne (h.before.chain.same_box ha old ((Box.of_image im).2.2.1.trans
      (congrArg Box.dst eq)))).elim
  refine ⟨eq,h.gate ha ?_⟩
  intro same
  exact h.before.chain.sep (List.mem_append_left _ (h.marked_off hi).1)
    (mem_ids.mpr ⟨_,ha,Option.some.inj (same.symm.trans eq)⟩)

theorem reader (diff : ∀ g ∈ n.G, g.a ≠ g.b) (hi : i ∈ m.X) (hj : j ∈ m.X) (ne : i ≠ j)
    (hd : m.d i = 1) (hg : g ∈ m.G) (gi : g.reads i) (gj : g.reads j) (old : g ∈ n.G) :
    (refs n.G n.o).count i = 1 ∧ ∀ e ∈ refs n.G n.o, f e = some i → e = i := by
  have out : f n.o ≠ some i := fun e => (Net.private_reader hi hd hg gi).2.out
    (Option.some.inj (e.symm.trans h.output))
  have direct (e) (hr : e ∈ refs n.G n.o) (ei : f e = some i) : e = i := by
    rcases of_ref hr with rfl | ⟨A,ha,ae⟩
    · exact (out ei).elim
    by_cases eq : A = g
    · subst A
      exact (gi.pair gj ne ae).resolve_right (by
        intro eq
        rw [eq,h.identity _ hj] at ei
        exact ne (Option.some.inj ei.symm))
    exact h.simple hi ha (h.through diff hi hd hg gi ha eq ae ei old).2 ae ei
  have sole : Sole n.G n.o i g := by
    refine ⟨fun e => out (e ▸ h.identity _ hi),?_⟩
    intro A ha ai
    apply Classical.byContradiction
    intro eq
    have same := direct _ (h.live _ ha) (h.through diff hi hd hg gi ha eq ai (h.identity _ hi) old).1
    exact h.before.chain.no_loop ha (same.symm ▸ ai)
  have := sole.bound h.before.chain old (diff _ old)
  have := List.count_pos_iff.mpr (gi.refs old n.o)
  exact ⟨by omega,direct⟩

theorem short (no : i ∉ m.R.flatten) (hr : r ∈ n.R) (he : e ∈ r)
    (ei : f e = some i) : r.length = 3 ∧ q ∈ r := by
  have fee := h.once
  rw [n.degree (List.mem_append_left _ h.input),(List.perm_cons_erase hr).flatten.count_eq,
    List.flatten_cons,List.count_append] at fee
  have eq := length_omit [q] r (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at eq
  have := h.before.wide _ hr
  apply h.width hr
  by_cases hw : 3 ≤ (omitNames [q] r).length
  · obtain ⟨v,red,act⟩ := h.reduction
    have ne : e ∉ [q] := fun he => by rw [List.mem_singleton.mp he,h.marked] at ei;contradiction
    rw [act e (h.before.lin.rows e (List.mem_flatten.mpr ⟨_,hr,he⟩)) ne] at ei
    exact (no (List.mem_flatten.mpr ⟨_,red.shape.mem_iff.mpr (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨List.mem_map_of_mem hr,decide_eq_true hw⟩)),
      List.mem_map.mpr ⟨_,mem_omit.mpr ⟨he,ne⟩,Option.some.inj ei⟩⟩)).elim
  omega

theorem recover (diff : ∀ g ∈ n.G, g.a ≠ g.b) (hi : i ∈ m.X) (hj : j ∈ m.X) (ne : i ≠ j)
    (hd : m.d i = 1) (hg : g ∈ m.G) (gi : g.reads i) (gj : g.reads j) (old : g ∈ n.G)
    (used : ∀ r ∈ n.R, ∀ e ∈ n.Y, e ∈ r → e ∉ (n.R.erase r).flatten → e ∈ n.P) :
    n.d i = 1 := by
  obtain ⟨degree,direct⟩ := h.reader diff hi hj ne hd hg gi gj old
  obtain ⟨ix,ni⟩ := h.marked_off hi
  rw [n.degree (List.mem_append_left _ ix),degree]
  suffices i ∉ n.R.flatten by rw [List.count_eq_zero.mpr this]
  intro hm
  obtain ⟨r,hr,ir⟩ := List.mem_flatten.mp hm
  have no := (Net.private_reader hi hd hg gi).1
  obtain ⟨len,qr⟩ := h.short no hr ir (h.identity _ hi)
  obtain ⟨e,ey,er,_⟩ := (h.before.lin.square.perm (List.perm_cons_erase hr)).pick
  have nd : [q,e,i].Nodup := by
    simp [h.before.lin.sep h.input ey,(h.before.lin.sep ix ey).symm,
      show q ≠ i by intro e;exact ni (by simp [e])]
  have perm := (perm_of_nodup_subset145 _ r nd (by simp [qr,er,ir]) (by simp [len])).symm
  have ei := h.on_pair_of_nodup h.before.lin (perm.nodup_iff.mpr nd) hr perm hi
  have outside : e ∉ (n.R.erase r).flatten := by
    intro he
    obtain ⟨s,hs,es⟩ := List.mem_flatten.mp he
    obtain ⟨sn,hs⟩ := h.before.lin.square.rows.mem_erase_iff.mp hs
    exact sn (h.one_row hs (h.short no hs es ei).2 hr qr)
  exact h.before.lin.out ey (by rw [direct e (mem_ports.mp (used _ hr e ey er outside)).1 ei];exact ix)

end SingleMark
end KnuthNet
