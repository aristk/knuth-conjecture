import KnuthConjecture.Network.ComplementLabels
import KnuthConjecture.Network.SixVariation

set_option autoImplicit false

/-! # Global complement in the dependent six-sign case -/

namespace KnuthChart

open KnuthMatrix

theorem Relates.full_of_no_solo {σ : State145} {q : Nat} {A B : List Nat}
    (hr : Relates σ (q :: A)) (hi : Inst37 σ)
    (hp : σ.Re.Perm (q :: B)) (hl : B.length = σ.Fp.length)
    (hn : ¬∃ t v, Solo σ t v) : B.length ≤ A.length := by
  apply nodup_length_le145 _ _ (List.nodup_cons.mp (hp.nodup_iff.mp hi.normal.Renodup)).2
  intro t ht
  apply Classical.byContradiction
  intro ht'
  obtain ⟨z,hz,he⟩ := (hr.basis hi hp hl).unit t
  refine hn ⟨t,z,hp.mem_iff.mpr (List.mem_cons_of_mem _ ht),hz,
    by simp [he _ ht,unitDir],?_⟩
  intro j hj ne
  rcases List.mem_cons.mp (hp.mem_iff.mp hj) with rfl | hj'
  · have eq : xor (z j) (parityOver A z) = false := hr.direction hz
    have hh : parityOver A z = false := par_zero fun i hi' => by
      have neq : i ≠ t := fun e => ht' (e ▸ hi')
      simp [he _ (hr.sub hp i hi'),unitDir,neq]
    simpa [hh] using eq
  simp [he _ hj',unitDir,ne]

end KnuthChart

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality TableSearch TableSearch.Variation

namespace Six

theorem first_failed {D : Domain} {s : Sig} {U B R : List Nat} {g : Box} {G : Program}
    {v : Values} {o t m i j : Nat} {f : Nat → Nat} {e : Samples D s t}
    (h : Active D s U (g :: G) v o) (he : Displays e v U f) (hm : G.length ≤ m)
    (err : Failed e v (g :: G)) (hand : (i = g.a ∧ j = g.b) ∨ (i = g.b ∧ j = g.a))
    (hu : U.Perm (i :: j :: B)) (hr : R.Perm (B.map f)) :
    firstChange t m (f i) (f j) R = true := by
  have eq : R.length + 2 = U.length := by
    rw [hr.length_eq,List.length_map,hu.length_eq]; rfl
  rw [firstChange,eq]
  apply advance_ok h he hm (M := fun _ => 0) (b := false) (fun _ => by decide)
    unrestricted (.inl err) (fun ha hd hp => scan_ok ha hd hm hp) hand hu
  rw [show painted (fun _ => 0) f = pack 0 ∘ f from rfl,← List.map_map]
  exact hr.map _

end Six
open Six
variable {σ : State145} {n : Net} {a : Nat → Nat}

theorem Equality.six_complement (heq : Equality σ n a) (hd : σ.Fp.length = 5)
    (hm : σ.Re.length = 6) (hb : Balanced σ) (hs : ¬∃ t v, Solo σ t v)
    (hy : n.Y = []) : LA n := by
  apply Classical.byContradiction
  intro no
  obtain ⟨act,_,hg⟩ := heq.ordinary hy
  have hi := heq.inst
  have ht := nonconstant hi (by have := heq.large; omega)
  have ha := heq.reads
  have hl := heq.span.length
  have pe : phi11 σ = 18 := by rw [phi11,hi.noAux,hd,hm]; decide
  have price := heq.price
  unfold Net.price at price
  obtain ⟨g,G,eg⟩ : ∃ g G, n.G = g :: G := by
    have := heq.read_count
    cases e : n.G with
    | nil => rw [e,List.length_nil] at hg; omega
    | cons g G => exact ⟨_,_,rfl⟩
  rw [eg] at act hg
  have h := act
  have hn := h.different g List.mem_cons_self
  have real (i) (hi' : i ∈ n.X) := real_of_mem hi (ha i hi').1
  have hne : a g.a ≠ a g.b := fun eq => hn (ha.injective heq.opt ht h.chain.1 h.chain.2.1 eq)
  obtain ⟨u,v,q,R,k,d,hand,hp,hk,hd',hr,hu⟩ := arrange hi hd hm heq.span h.chain.1
    h.chain.2.1 (real _ h.chain.1) (real _ h.chain.2.1) hne
  have nd := ha.nd heq.opt ht
  obtain ⟨read,hx,hf⟩ := columns hi hm hp ha nd (by omega) hu
  have len := hp.length_eq
  simp only [List.length_cons] at len hg
  have low := hr.full_of_no_solo hi hp (by simp; omega) hs
  simp only [List.length_cons,List.length_append,List.length_take,List.length_nil] at low
  obtain rfl : k = 2 := by omega
  obtain rfl : d = 3 := by omega
  obtain ⟨p,f,e,eq,eu,ev,er,ht'⟩ := Six.table hi hd hm hp hr
    (show Oriented σ false false from hb.1)
  have he : Displays e n.v n.X (f ∘ a) := fun i hi' =>
    (ht' _ (real _ hi')).same (ha _ hi').2
  have huv : u ∈ n.X ∧ v ∈ n.X ∧ u ≠ v := by
    rcases hand with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h.chain.1, h.chain.2.1, hn⟩
    exact ⟨h.chain.2.1, h.chain.1, hn.symm⟩
  let B := (n.X.erase u).erase v
  have hU : n.X.Perm (u :: v :: B) := (List.perm_cons_erase huv.1).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne huv.2.2.symm).mpr huv.2.1)).cons _)
  let V := [2,3,4].map column
  have hB : (if read then last 2 3 p :: V else V).Perm (B.map (f ∘ a)) := by
    have perm := ((hU.map a).symm.trans hf).cons_inv.cons_inv
    have h' := (perm.map f).symm
    rw [List.map_map] at h'
    cases read <;> simpa only [V, ite_true, Bool.false_eq_true, ite_false, List.map_cons, eq, er] using h'
  have perm := ((hB.cons ((f ∘ a) v)).cons ((f ∘ a) u)).trans (hU.map (f ∘ a)).symm
  have err := heq.failed_flip hb no he perm (by
    simp only [Function.comp_apply,eu,ev]
    unfold V
    cases read <;> cases p <;> decide +kernel)
  rw [eg] at err
  have ok := first_failed act he (m := if read then 5 else 6)
    (by cases read <;> simp at hx ⊢ <;> omega) err hand hU hB
  simp only [Function.comp_apply,eu,ev] at ok
  have deny := checked_change p read
  unfold allSix at deny
  exact Bool.false_ne_true (deny.symm.trans ok)

end KnuthNet
