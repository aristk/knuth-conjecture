import KnuthConjecture.Network.TwoInterior

set_option autoImplicit false

/-! # The single branching wire -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {J : Program} {u v m w g k b : Box} {i j : Nat}
  {σ : State145} {n : Net} {a : Nat → Nat}

def pin (n : Net) (g : Box) := if g.a ∈ n.X then g.a else g.b
def prev (n : Net) (g : Box) := if g.a ∈ n.X then g.b else g.a

namespace TwoInterior

variable (h : TwoInterior σ n a u v m w J)
include h

theorem mem : u ∈ n.G ∧ v ∈ n.G ∧ m ∈ n.G ∧ w ∈ n.G := by simp [h.shape]

theorem sub (hg : g ∈ J) : g ∈ n.G := by simp [h.shape,hg]

theorem length : J.length + 2 = σ.Fp.length := by
  have hh := h.dimensions.2.1
  simp [h.shape] at hh
  omega

theorem names : (ids J).Nodup ∧ m.dst ∉ ids J ∧ w.dst ∉ ids J ∧ m.dst ≠ w.dst := by
  have hn := h.chain.nd
  rw [h.shape] at hn
  have ht := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
  obtain ⟨ha,hb⟩ := List.nodup_cons.mp ht
  change m.dst ∉ ids (J ++ [w]) at ha
  change (List.map Box.dst (J ++ [w])).Nodup at hb
  simp only [ids,List.map_append,List.map_singleton] at ha hb
  obtain ⟨hc,_,hd⟩ := List.nodup_append.mp hb
  exact ⟨hc,fun e => ha (List.mem_append_left _ e),fun e => hd _ e _ List.mem_cons_self rfl,
    fun e => ha (List.mem_append_right _ (List.mem_singleton.mpr e))⟩

theorem innerGate : m.conj = true := h.counts.2.2.2.2 _ h.mem.2.2.1 h.inner

theorem outputGate : w.conj = true := h.counts.2.2.2.2 _ h.mem.2.2.2 h.outer

theorem signal (hg : g ∈ J) : pin n g ∈ n.X ∧ prev n g ∉ n.X ∧ g.reads (prev n g) ∧
    Op σ.Dom g.conj (n.port (pin n g)) (n.port (prev n g)) (n.port g.dst) := by
  obtain ⟨ht,hb⟩ := h.middle _ hg
  have ht := touches_iff.mp ht
  have hb := mt bottom_iff.mpr (Bool.eq_false_iff.mp hb)
  have hc := h.fit.run.sound _ (h.sub hg)
  unfold pin prev
  split
  · rename_i hx
    exact ⟨hx,fun e => hb ⟨hx,e⟩,.inr rfl,hc⟩
  rename_i hx
  exact ⟨ht.resolve_left hx,hx,.inl rfl,Op.swap hc⟩

theorem foreign (hg : g ∈ n.G) : g.dst ∉ n.X :=
  fun e => h.chain.sep e (mem_ids.mpr ⟨_,hg,rfl⟩)

theorem wire (hg : g ∈ J) (hi : i ∉ n.X) (hr : g.reads i) : i = prev n g := by
  have ht := touches_iff.mp (h.middle _ hg).1
  unfold prev
  split
  · rename_i ha
    exact hr.resolve_left (fun e => hi (e.symm ▸ ha))
  rename_i ha
  exact hr.resolve_right (fun e => hi (e.symm ▸ (ht.resolve_left ha)))

theorem reads_u : m.reads u.dst :=
  h.combine.imp (fun e => e.1.symm) (fun e => e.2.symm)

theorem reads_v : m.reads v.dst :=
  h.combine.symm.imp (fun e => e.1.symm) (fun e => e.2.symm)

theorem notM (hg : g ∈ J) : g ≠ m :=
  fun e => h.names.2.1 (mem_ids.mpr ⟨g,hg,congrArg Box.dst e⟩)

theorem notW (hg : g ∈ J) : g ≠ w :=
  fun e => h.names.2.2.1 (mem_ids.mpr ⟨g,hg,congrArg Box.dst e⟩)

theorem source (hg : g ∈ J) : prev n g = m.dst ∨ ∃ k ∈ J, prev n g = k.dst := by
  obtain ⟨_,hn,hr,_⟩ := h.signal hg
  have hm := (List.mem_append.mp (h.chain.cover _ (hr.ref (h.sub hg) n.o))).resolve_left hn
  obtain ⟨k,hk,he⟩ := mem_ids.mp hm
  rw [← he] at hr
  rw [h.shape] at hk
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | hk | rfl
  · exact (h.notM hg ((sole_of_count h.mem.2.2.1 h.reads_u h.soleU).only _ (h.sub hg) hr)).elim
  · exact (h.notM hg ((sole_of_count h.mem.2.2.1 h.reads_v h.soleV).only _ (h.sub hg) hr)).elim
  · exact .inl he.symm
  · exact .inr ⟨_,hk,he.symm⟩
  exact (h.lastUse _ (h.sub hg) hr).elim

theorem receiver (hg : g ∈ J) (hk : k ∈ n.G) (hr : k.reads g.dst) :
    k ∈ J ∧ g.dst = prev n k ∨ k = w := by
  have hf := h.foreign (h.sub hg)
  have notBot (s : Box) (ht : bottom n.X s = true) : ¬s.reads g.dst := by
    obtain ⟨ha,hb⟩ := bottom_iff.mp ht
    exact fun e => hf (e.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb))
  rw [h.shape] at hk
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | hk | rfl
  · exact (notBot _ h.firstPair hr).elim
  · exact (notBot _ h.nextPair hr).elim
  · have hn := h.chain.nd
    rw [h.shape] at hn
    obtain ⟨hu,hn⟩ := List.nodup_cons.mp hn
    have hv := (List.nodup_cons.mp hn).1
    have hx : g.dst ∈ ids (k :: (J ++ [w])) :=
      mem_ids.mpr ⟨g,List.mem_cons_of_mem _ (List.mem_append_left _ hg),rfl⟩
    have h1 : g.dst ≠ u.dst := fun e => hu (List.mem_cons_of_mem _ (e ▸ hx))
    have h2 : g.dst ≠ v.dst := fun e => hv (e ▸ hx)
    rcases h.combine with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [Box.reads,ha,hb,h1,h2] at hr
  · exact .inl ⟨hk,h.wire hk hf hr⟩
  exact .inr rfl

theorem direct : ∃ g ∈ J, g.conj = true := by
  apply Classical.byContradiction
  intro hn
  have hc : CoversAnd n.G [m.a,m.b,w.a,w.b] := by
    intro g hg he
    rw [h.shape] at hg
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | hg | rfl
    · exact (Bool.false_ne_true ((h.bottom_xor h.mem.1 h.firstPair).symm.trans he)).elim
    · exact (Bool.false_ne_true ((h.bottom_xor h.mem.2.1 h.nextPair).symm.trans he)).elim
    · simp
    · exact (hn ⟨_,hg,he⟩).elim
    simp
  obtain ⟨_,_,_,hh⟩ := h.reads.and_masks h.fit.run h.ordinary hc
  have := (hh h.anti).rank h.inst (by have := h.index; omega) (.inl h.unbalanced)
  simp at this
  have := h.six
  omega

theorem branch (hg : g ∈ J) (hc : g.conj = true) : prev n g ∈ branches n.G n.o := by
  have hp := h.partner _ (h.sub hg) hc
  have ht := touches_iff.mp (h.middle _ hg).1
  unfold prev
  split
  · exact hp.1 (by assumption)
  exact hp.2 (ht.resolve_left (by assumption))

#print axioms receiver
#print axioms direct

end TwoInterior
end KnuthNet
