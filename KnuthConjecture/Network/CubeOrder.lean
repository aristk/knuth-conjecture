import KnuthConjecture.Network.EarlyXor
import KnuthConjecture.Network.VariationRules

set_option autoImplicit false

/-! # Ordering the gates with two primary operands

Start with those gates, working backwards from the rest of the
program. Every nonempty set of bottom pairs has a primary used outside
the set. Otherwise flipping just their primaries would give a symmetry.
-/

namespace KnuthNet.TableSearch.Variation

open KnuthMatrix KnuthChart

variable {X U : List Nat} {n : Net} {G B H : Program} {o : Nat} {g : Box}
  {a : Nat → Nat} {σ : State145} {front : Bool}

def bottom (X : List Nat) (g : Box) := X.contains g.a && X.contains g.b

def Ordered (X : List Nat) (o : Nat) : Bool → Program → Prop
  | _, [] => True
  | b, g :: G =>
    (bottom X g = true → b = true ∧ (g.a ∈ refs G o ∨ g.b ∈ refs G o)) ∧
    Ordered X o (bottom X g) G

theorem bottom_iff : bottom X g = true ↔ g.a ∈ X ∧ g.b ∈ X := by simp [bottom]

private theorem boundary (ha : Spans σ n a) (hd : n.X.length = σ.Fp.length)
    (hc : Chain n.X n.G n.o) (empty : n.R = []) (hn : ¬Symmetry σ n a)
    (lin : ∀ g ∈ n.G, bottom n.X g = true → g.conj = false)
    (perm : n.G.Perm (B ++ H)) (lo : ∀ g ∈ B, bottom n.X g = true) (ne : B ≠ []) :
    ∃ g ∈ B, g.a ∈ refs H n.o ∨ g.b ∈ refs H n.o := by
  apply Classical.byContradiction
  intro no
  let w i := (B.map Box.a).contains i || (B.map Box.b).contains i
  have act (r) (hr : r ∈ B) : w r.a = true ∧ w r.b = true := by
    exact ⟨Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr
      (List.mem_map.mpr ⟨_,hr,rfl⟩))),Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr
      (List.mem_map.mpr ⟨_,hr,rfl⟩)))⟩
  have pre (i) (hi : w i = true) : i ∈ n.X ∧ i ∉ refs H n.o := by
    rcases Bool.or_eq_true_iff.mp hi with h | h <;>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    · exact ⟨(bottom_iff.mp (lo r hr)).1,fun e => no ⟨r,hr,.inl e⟩⟩
    exact ⟨(bottom_iff.mp (lo r hr)).2,fun e => no ⟨r,hr,.inr e⟩⟩
  obtain ⟨x,hx,ex⟩ := ha.realize hd (fun _ => false)
  obtain ⟨y,hy,ey⟩ := ha.realize hd w
  have eq (i) (hi : i ∈ n.X) : w i = xorDir x y (a i) := by simp [xorDir,ex _ hi,ey _ hi]
  apply hn
  refine ⟨_,difference_direction hx hy,?_,w,⟨by simp [empty],?_⟩,eq⟩
  · intro he
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
    have := eq r.a (bottom_iff.mp (lo _ hr)).1
    rw [he,(act _ hr).1] at this
    contradiction
  intro r hr
  have hz : w r.dst = false := Bool.eq_false_iff.mpr fun e =>
    hc.sep (pre _ e).1 (mem_ids.mpr ⟨_,hr,rfl⟩)
  rcases List.mem_append.mp (perm.mem_iff.mp hr) with hm | hm
  · simp [hz,(act _ hm).1,(act _ hm).2,lin _ hr (lo _ hm)]
  obtain ⟨pa,pb⟩ := box_refs hm n.o
  have rest (i) (hi : i ∈ refs H n.o) : w i = false :=
    Bool.eq_false_iff.mpr fun e => (pre _ e).2 hi
  simp [hz,rest _ pa,rest _ pb]

private theorem order_pairs {B H : Program} (ha : Spans σ n a) (hd : n.X.length = σ.Fp.length)
    (hc : Chain n.X n.G n.o) (empty : n.R = []) (hn : ¬Symmetry σ n a)
    (lin : ∀ g ∈ n.G, bottom n.X g = true → g.conj = false)
    (perm : n.G.Perm (B ++ H)) (lo : ∀ g ∈ B, bottom n.X g = true) :
    ∃ J, B.Perm J ∧ ∀ K, H.Perm K → Ordered n.X n.o true K →
      Ordered n.X n.o true (J ++ K) := by
  by_cases ne : B = []
  · subst B
    exact ⟨[],.refl _,fun _ _ h => h⟩
  obtain ⟨g,hg,hout⟩ := boundary ha hd hc empty hn lin perm lo ne
  have hp := (List.perm_cons_erase hg).trans
    (List.perm_append_comm (l₁ := [g]) (l₂ := B.erase g))
  have p' : n.G.Perm (B.erase g ++ g :: H) := by
    simpa using perm.trans (hp.append_right H)
  obtain ⟨J,hj,hk⟩ := order_pairs ha hd hc empty hn lin p'
    (fun _ h => lo _ (List.mem_of_mem_erase h))
  refine ⟨J ++ [g],hp.trans (hj.append_right _),?_⟩
  intro K hK ho
  rw [List.append_assoc]
  apply hk _ (hK.cons g)
  rw [Ordered,lo _ hg]
  exact ⟨fun _ => ⟨rfl,hout.imp (refs_perm hK _).mem_iff.mp (refs_perm hK _).mem_iff.mp⟩,ho⟩
termination_by B.length
decreasing_by
  rw [List.length_erase_of_mem hg]
  have := List.length_pos_of_mem hg
  omega

private theorem to_front (hc : Chain U G o) (perm : G.Perm (B ++ H))
    (ok : ∀ g ∈ B, g.a ∈ U ∧ g.b ∈ U) :
    ∃ K, H.Perm K ∧ Chain U (B ++ K) o := by
  induction B generalizing G U with
  | nil => exact ⟨G,perm.symm,hc⟩
  | cons g B ih =>
    obtain ⟨pa,pb⟩ := ok g List.mem_cons_self
    obtain ⟨G',pp,hg,_⟩ := hc.early (perm.mem_iff.mpr (by simp)) pa pb
    obtain ⟨K,hk,hc⟩ := ih hg.2.2.2 (pp.symm.trans perm).cons_inv (by
      intro r hr
      have := ok _ (List.mem_cons_of_mem _ hr)
      exact ⟨List.mem_cons_of_mem _ this.1,List.mem_cons_of_mem _ this.2⟩)
    exact ⟨K,hk,pa,pb,hg.2.2.1,hc⟩

private theorem no_pairs (hn : ∀ g ∈ H, bottom X g = false) :
    Ordered X o front H := by
  induction H generalizing front with
  | nil => trivial
  | cons g H ih =>
    rw [Ordered,hn _ List.mem_cons_self]
    exact ⟨by simp,ih (fun _ h => hn _ (List.mem_cons_of_mem _ h))⟩

theorem ordered_program (ha : Spans σ n a) (hd : n.X.length = σ.Fp.length)
    (hc : Active σ.Dom (target σ) n.X n.G n.v n.o) (empty : n.R = [])
    (hn : ¬Symmetry σ n a) (lin : ∀ g ∈ n.G, bottom n.X g = true → g.conj = false) :
    ∃ G, n.G.Perm G ∧ Active σ.Dom (target σ) n.X G n.v n.o ∧ Ordered n.X n.o true G := by
  have hp := (List.filter_append_perm (bottom n.X) n.G).symm
  obtain ⟨J,hj,hk⟩ := order_pairs ha hd hc.chain empty hn lin hp
    (fun _ h => (List.mem_filter.mp h).2)
  have he := hp.trans (hj.append_right _)
  obtain ⟨K,pk,hc'⟩ := to_front hc.chain he
    (fun _ h => bottom_iff.mp (List.mem_filter.mp (hj.mem_iff.mpr h)).2)
  have p := he.trans (pk.append_left J)
  refine ⟨_,p,⟨hc',fun _ h => hc.sound _ (p.mem_iff.mpr h),hc.result,
    fun _ h => (refs_perm p _).mem_iff.mp (hc.live _ (p.mem_iff.mpr h)),
    fun _ h => (refs_perm p _).mem_iff.mp (hc.used _ h),hc.nd,
    fun _ h => hc.different _ (p.mem_iff.mpr h)⟩,hk K pk (no_pairs ?_)⟩
  intro r hr
  simpa using (List.mem_filter.mp (pk.mem_iff.mpr hr)).2

#print axioms ordered_program

end KnuthNet.TableSearch.Variation
