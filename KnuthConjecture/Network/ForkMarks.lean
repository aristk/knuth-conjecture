import KnuthConjecture.Network.BottomFork
import KnuthConjecture.Network.MarkSet

set_option autoImplicit false

/-! # Fixing a bottom pair and its sum at once -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {U : List Nat} {G : Program} {o i j : Nat} {D : Domain} {v : Values} {k : Box}

theorem Chain.shorten_copy (h : Chain U G o) (hs : Sound D v G) (ho : ¬Fixed D (wire v o))
    (hk : k ∈ G) (hi : i ∈ U) (he : Same D (wire v k.dst) (wire v i)) :
    ∃ H r, Chain U H r ∧ Sound D v H ∧ Same D (wire v o) (wire v r) ∧ H.length < G.length := by
  induction G generalizing U with
  | nil => contradiction
  | cons g G ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨H,r,hc,hs',hr,hl⟩ := h.bypass hs ho (.inr ⟨_,hi,he⟩)
      exact ⟨_,_,hc,hs',hr,Nat.lt_succ_of_le hl⟩
    obtain ⟨H,r,hc,hs',hr,hl⟩ := ih h.2.2.2 hs.tail hk (List.mem_cons_of_mem _ hi)
    refine ⟨g :: H,_,⟨h.1,h.2.1,h.2.2.1,hc⟩,?_,hr,Nat.succ_lt_succ hl⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hs.head
    exact hs' b hb

namespace Fork

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {g : Box} {p : Nat}

abbrev remaining (n : Net) (g : Box) := (n.X.erase g.b).erase g.a

abbrev marked (g : Box) := [g.dst,g.a,g.b]

theorem member (h : Fork σ n a g G p) (hk : k ∈ G) : k ∈ n.G :=
  h.head.symm ▸ List.mem_cons_of_mem g hk

theorem suffix (h : Fork σ n a g G p) : Sound σ.Dom n.v G :=
  (show Sound σ.Dom n.v (g :: G) from h.head ▸ h.opt.run.sound).tail

theorem no_copy (h : Fork σ n a g G p) (hk : k ∈ G) (hi : i ∈ g.dst :: n.X) :
    ¬Same σ.Dom (n.port k.dst) (n.port i) := by
  intro he
  obtain ⟨H,r,hc,hs,hr,hl⟩ := h.tail.shorten_copy h.suffix
    (fun e => h.varies (h.opt.run.result.fixed e)) hk hi he
  apply h.opt.no_drop
  have hh : Sound σ.Dom n.v (g :: H) := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.opt.run.sound _ (by rw [h.head]; exact List.mem_cons_self)
    exact hs _ hb
  refine ⟨_,plain (G := g :: H) (o := r) h.opt.run.lin.inputs ⟨h.left,h.right,h.shape.2.2.1,hc⟩ hh
    (h.opt.run.result.trans hr),rfl,rfl,?_⟩
  simp only [Net.gates,h.rows,h.head,List.length_cons]
  omega

theorem counts (h : Fork σ n a g G p) :
    (refs G n.o).count g.a + 1 = n.d g.a ∧ (refs G n.o).count g.b + 1 = n.d g.b ∧
    1 ≤ (refs G n.o).count g.a + (refs G n.o).count g.b := by
  have ha := h.count h.left
  have hb := h.count h.right
  have hr := h.opt.front_repeat h.basic h.inst h.reads h.lowerIH h.big (by have := h.price; omega)
    h.head h.lin h.left h.right
  simp only [h.head,refs,List.count_cons,beq_self_eq_true,ite_true,beq_iff_eq,
    h.ne,h.ne.symm,ite_false] at ha hb
  omega

theorem uses_linear (h : Fork σ n a g G p) (hk : k ∈ G)
    (hu : k.a = g.a ∨ k.b = g.a ∨ k.a = g.b ∨ k.b = g.b) : k.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨hl,hr⟩ := box_refs hk n.o
  obtain ⟨ha,hb,_⟩ := h.counts
  rcases hu with e | e | e | e
  · have := h.and_once (h.member hk) hc h.left (.inl e.symm)
    have := List.count_pos_iff.mpr (e ▸ hl : g.a ∈ refs G n.o)
    omega
  · have := h.and_once (h.member hk) hc h.left (.inr e.symm)
    have := List.count_pos_iff.mpr (e ▸ hr : g.a ∈ refs G n.o)
    omega
  · have := h.and_once (h.member hk) hc h.right (.inl e.symm)
    have := List.count_pos_iff.mpr (e ▸ hl : g.b ∈ refs G n.o)
    omega
  have := h.and_once (h.member hk) hc h.right (.inr e.symm)
  have := List.count_pos_iff.mpr (e ▸ hr : g.b ∈ refs G n.o)
  omega

theorem apart (h : Fork σ n a g G p) : Apart (marked g) G := by
  intro k hk ha hb
  have ne := h.opt.different h.varies k (h.member hk)
  simp only [marked,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  have hc := h.uses_linear hk (by grind)
  have hg := h.opt.run.sound g (by rw [h.head]; exact List.mem_cons_self)
  have hh := h.suffix _ hk
  unfold Box.ok at hg hh
  rw [h.lin] at hg
  rw [hc] at hh
  obtain ⟨e,he⟩ := Same.phase hg
  obtain ⟨d,hd⟩ := Same.phase hh
  have hm (i) (hi : i ∈ g.dst :: n.X)
      (hs : ∀ x, σ.Dom x → xor (n.port k.a x) (n.port k.b x) = xor e (n.port i x)) : False := by
    apply h.no_copy hk hi
    apply Same.of_phase (b := xor d e)
    intro x hx
    rw [Bool.xor_assoc d e]
    exact (hd x hx).trans (congrArg (xor d) (hs x hx))
  have left (a b c : Bool) : xor (xor c (xor a b)) a = xor c b := by simp [Bool.xor_comm,Bool.xor_left_comm]
  have right (a b c : Bool) : xor (xor c (xor a b)) b = xor c a := by simp
  have back (a b c : Bool) : xor a b = xor c (xor c (xor a b)) := by simp
  have hl := List.mem_cons_of_mem g.dst h.left
  have hr := List.mem_cons_of_mem g.dst h.right
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · exact ne (ha.trans hb.symm)
  · exact hm _ hr fun x hx => by rw [ha,hb]; exact (congrArg (xor · _) (he x hx)).trans (left _ _ _)
  · exact hm _ hl fun x hx => by rw [ha,hb]; exact (congrArg (xor · _) (he x hx)).trans (right _ _ _)
  · exact hm _ hr fun x hx => by rw [ha,hb,Bool.xor_comm]; exact (congrArg (xor · _) (he x hx)).trans (left _ _ _)
  · exact ne (ha.trans hb.symm)
  · exact hm g.dst List.mem_cons_self fun x hx => by
      rw [ha,hb,show n.port g.dst x = _ from he x hx]; exact back _ _ _
  · exact hm _ hl fun x hx => by rw [ha,hb,Bool.xor_comm]; exact (congrArg (xor · _) (he x hx)).trans (right _ _ _)
  · exact hm g.dst List.mem_cons_self fun x hx => by
      rw [ha,hb,Bool.xor_comm,show n.port g.dst x = _ from he x hx]; exact back _ _ _
  exact ne (ha.trans hb.symm)

#print axioms apart

theorem remain (h : Fork σ n a g G p) :
    ∀ i, i ∈ remaining n g ↔ i ∈ g.dst :: n.X ∧ i ∉ marked g := by
  intro i
  have hn := h.opt.run.lin.inputs
  rw [remaining,(hn.erase _).mem_erase_iff,hn.mem_erase_iff]
  have := h.shape.2.2.1
  simp only [marked,List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem size (h : Fork σ n a g G p) : (remaining n g).length + 2 = n.X.length := by
  have ha := (List.mem_erase_of_ne h.ne).mpr h.left
  have := List.length_pos_of_mem ha
  unfold remaining
  rw [List.length_erase_of_mem ha, List.length_erase_of_mem h.right]
  rw [List.length_erase_of_mem h.right] at this
  omega

theorem charge (h : Fork σ n a g G p) :
    3 ≤ ((marked g).map (refs G n.o).count).sum := by
  have := h.branch
  have := h.counts.2.2
  simp only [marked,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

/-- Two names and the initial XOR disappear in addition to the fee
    for marked positions in the suffix. -/
theorem simultaneous (h : Fork σ n a g G p) {L : List Nat} (hi : Inst11 τ) (hp : 10 < phi11 τ)
    (hs : Sound τ.Dom v G) (ht : Same τ.Dom (target τ) (wire v n.o))
    (ha : Atoms τ v (remaining n g)) (hl : L ⊆ [g.a,g.b])
    (hf : ∀ i ∈ marked g, i ∉ L → Fixed τ.Dom (wire v i))
    (hc : ∀ k ∈ G, k.a ∈ L ∨ k.b ∈ L → Fixed τ.Dom (wire v k.dst)) :
    ∃ m, Fit τ m ∧ m.X = remaining n g ∧ m.v = v ∧ m.Y = [] ∧
      m.price + 3 + ((marked g).map (refs G n.o).count).sum ≤ n.price ∧
      ((∃ i ∈ L, i ∈ refs G n.o) → m.price + 7 ≤ n.price) := by
  have hm : marked g ⊆ g.dst :: n.X := by
    intro i hi
    simp only [marked,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [h.left,h.right]
  have hd : (marked g).Nodup := by
    have := h.shape.2.2.1
    have := h.left
    have := h.right
    have := h.ne
    simp [marked]
    grind
  have ho : n.o ∉ L := by
    intro he
    apply h.reads.no_output h.opt.run h.inst (by have := h.big; omega)
    rcases List.mem_cons.mp (hl he) with e | e
    · exact e.symm ▸ h.left
    exact (List.mem_singleton.mp e).symm ▸ h.right
  obtain ⟨H,r,hch,hs',hr,hc',hmore⟩ := h.tail.mark_many h.live hs
    (fun e => varies_large hi hp (ht.fixed e)) hm hd h.remain
    (fun _ e => List.mem_cons_of_mem _ (hl e)) ho hf hc
  let m : Net := ⟨remaining n g,[],[],H,r,v⟩
  have hu : Fit τ m := ⟨hi,plain ((h.opt.run.lin.inputs.erase _).erase _) hch hs' (ht.trans hr),ha⟩
  have eq : n.price = G.length + 1 + n.X.length := by simp [Net.price,Net.gates,h.rows,h.head]
  have eq' : m.price = H.length + (remaining n g).length := by simp [Net.price,Net.gates,m]
  have := h.size
  exact ⟨m,hu,rfl,rfl,rfl,by omega,fun he => by have := hmore h.apart he; have := h.charge; omega⟩

theorem fix_pair (h : Fork σ n a g G p) {b : Bool} (hs : Sub (side σ a g p b) τ)
    (hq : 10 < phi11 τ) (hf : Fixed τ.Dom (n.port g.a)) :
    ∃ m, Fit τ m ∧ m.X = remaining n g ∧ m.v = n.v ∧ m.Y = [] ∧ m.price + 6 ≤ n.price ∧
      (m.price + 6 = n.price → (refs G n.o).count g.a + (refs G n.o).count g.b = 1) := by
  have he := (h.fit.sub (h.sub b)).sub hs
  have snd := ((h.clash b).symm.restrict hs.dom).fixed hf
  have hd := (h.fixed b).restrict hs.dom
  have fixed (i) (hi : i ∈ marked g) (_ : i ∉ ([] : List Nat)) : Fixed τ.Dom (wire n.v i) := by
    simp only [marked,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact hd
    · exact hf
    exact snd
  obtain ⟨m,hm,hx,hv,hy,hl,_⟩ := h.simultaneous he.inst hq
    (h.tail_sound (h.sub b) |>.restrict hs.dom) he.run.result
    (he.atoms.subset (fun _ hi => List.mem_of_mem_erase (List.mem_of_mem_erase hi)))
    (by simp : ([] : List Nat) ⊆ [g.a,g.b]) fixed (by simp)
  have := h.branch
  have := h.counts.2.2
  simp only [marked,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hl
  exact ⟨_,hm,hx,hv,hy,by omega,fun _ => by omega⟩

#print axioms fix_pair

end Fork
end KnuthNet
