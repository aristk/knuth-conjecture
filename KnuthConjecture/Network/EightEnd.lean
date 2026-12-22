import KnuthConjecture.Network.EightPair
import KnuthConjecture.Network.SoloPartner

set_option autoImplicit false

/-! # A shared partner cannot block either of two majority inputs -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

namespace Bad

variable {σ : State145} {n : Net} {a : Nat → Nat} {w : Bits} {L R : List Nat}
  {b : Nat → Sig} {i j : Nat} {g : Box} (h : Bad σ n a w L R)

include h

theorem pivot {x : Bits} {k : Nat} (hx : σ.Dom x)
    (pm : (n.X.filter (stays w)).Perm [i,j,k]) :
    ∃ y z, σ.Dom y ∧ σ.Dom z ∧
      (∀ l ∈ n.X, l ≠ j → n.v x l = n.v y l) ∧
      (∀ l ∈ n.X, l ≠ i → n.v y l = n.v z l) ∧ n.v y n.o ≠ n.v z n.o := by
  obtain ⟨row,valid,eq,p,ans⟩ := h.sample x pm
  let c := signBit σ x (a k)
  let d := signBit σ x (a i)
  let f (r : Bool) := row (r,!c,c)
  have vf (r) : slice σ n a w x (f r) := valid _
  have s (r) : signBit σ (f r) (a i) = r ∧ signBit σ (f r) (a j) = !c ∧
      signBit σ (f r) (a k) = c := eq (r,!c,c)
  have first (l) (hl : l ∈ n.X) (u : l ≠ j) : n.v x l = n.v (f d) l := by
    rcases (Bool.eq_false_or_eq_true (w l)).symm with he|he
    · obtain ⟨r,v⟩ := h.read hl
      rw [v _ hx,v _ (vf _).1]
      have m := pm.mem_iff.mp (List.mem_filter.mpr ⟨hl,by simp [stays,he]⟩)
      simp only [List.mem_cons,List.not_mem_nil,u,false_or,or_false] at m
      rcases m with rfl|rfl
      · rw [(s _).1]
      rw [(s _).2.2]
    exact (h.same (List.mem_filter.mpr ⟨hl,he⟩) hx (vf _)).symm
  have next (l) (hl : l ∈ n.X) (u : l ≠ i) : n.v (f d) l = n.v (f (!d)) l := by
    rcases (Bool.eq_false_or_eq_true (w l)).symm with he|he
    · obtain ⟨r,v⟩ := h.read hl
      rw [v _ (vf _).1,v _ (vf _).1]
      have m := pm.mem_iff.mp (List.mem_filter.mpr ⟨hl,by simp [stays,he]⟩)
      simp only [List.mem_cons,List.not_mem_nil,u,false_or,or_false] at m
      rcases m with rfl|rfl
      · rw [(s _).2.1,(s _).2.1]
      rw [(s _).2.2,(s _).2.2]
    have same := fun r => h.same (List.mem_filter.mpr ⟨hl,he⟩) hx (vf r)
    exact (same _).trans (same _).symm
  refine ⟨f d,f (!d),(vf _).1,(vf _).1,first,next,?_⟩
  have goal (r) : target σ (f r) = xor p r := by
    rw [show f r = row (r,!c,c) from rfl,ans]
    change xor p (major r (!c) c) = _
    cases c <;> simp [major]
  intro e
  have m := h.fit.run.result.agree (vf _).1 (vf _).1 e
  rw [goal,goal] at m
  simp at m

theorem impossible : False := by
  obtain ⟨i,j,k,q,g,t,pm,mq,hg,c,gi,r,ht,tj,read⟩ := h.pair
  obtain ⟨a,b,op⟩ := show ∃ a b, Same σ.Dom (n.port g.dst)
      (fun x => xor a (n.port g.a x) && xor b (n.port g.b x)) from by
    have := h.fit.run.sound g hg
    rwa [Box.ok,Op,ite_eq_left c] at this
  have hit : g.reads q := r.symm.imp And.right And.right
  let s := if q = g.a then a else b
  have stops (y : Bits) (hy : σ.Dom y) (e : n.v y q = s) :
      (xor a (n.port g.a y) && xor b (n.port g.b y)) = false := by
    by_cases ne : q = g.a
    · have hq : n.port g.a y = a := by rw [← ne];simpa [s,ne,Net.port,wire] using e
      simp [hq]
    have hq : n.port g.b y = b := by rw [← hit.resolve_left ne];simpa [s,ne,Net.port,wire] using e
    simp [hq]
  obtain ⟨x,hx,block⟩ : ∃ x, σ.Dom x ∧ n.v x q = s := by
    obtain ⟨r,hr,he⟩ := mem_ids.mp mq
    apply Classical.byContradiction
    intro no
    apply h.opt.essential h.varies hr
    refine .inl ⟨!s,?_⟩
    intro x hx
    rw [he]
    exact Bool.eq_not_of_ne (show n.v x q ≠ s from fun e => no ⟨x,hx,e⟩)
  obtain ⟨y,z,hy,hz,xy,yz,ne⟩ := h.pivot hx pm
  have off (l) (m : l ∈ [i,j,k]) : q ≠ l := fun e => h.chain.sep
    (List.mem_filter.mp (pm.mem_iff.mpr m)).1 (e ▸ mq)
  have sound := h.fit.run.sound
  have by' := (tj.before h.chain sound hx hy xy ht read (off j (by simp))).symm.trans block
  have bz := (gi.before h.chain sound hy hz yz hg hit (off i (by simp))).symm.trans by'
  apply gi.change gi h.chain sound hy hz _ ne
  · exact op.agree hy hz ((stops y hy by').trans (stops z hz bz).symm)
  exact fun l m changed => .inl (Classical.byContradiction fun d => changed (yz _ m d))

end Bad

end KnuthNet.Eight
