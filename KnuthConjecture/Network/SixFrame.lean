import KnuthConjecture.Network.SixGrid
import KnuthConjecture.Network.FiveBalance

set_option autoImplicit false

/-! # A basis of five read signs

Choose the dependent sign to be the missing one whenever there
is a missing one. List the other signs in the relation first. -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}

structure Frame (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat)
    (A V : List Nat) : Prop where
  inst : Inst37 σ
  dim : σ.Fp.length = 5
  card : A.length + V.length = 5
  perm : σ.Re.Perm (q :: (A ++ V))
  rel : Relates σ (q :: A)
  ports : (n.X.map a).Perm (A ++ V) ∨ (n.X.map a).Perm (q :: (A ++ V))

private theorem omitted {L : List Nat} (hr : Relates σ L) (hne : L ≠ [])
    (hs : Spans σ n a) (hd : σ.Fp.length = 5) :
    ∃ q ∈ L, n.X.length = 5 → q ∉ n.X.map a := by
  by_cases he : n.X.length = 5
  · obtain ⟨q, hq, hu⟩ : ∃ q ∈ L, q ∉ n.X.map a := by
      apply Classical.byContradiction
      intro hno
      have sub (j) (hj : j ∈ L) : j ∈ n.X.map a :=
        Classical.byContradiction fun ht => hno ⟨j, hj, ht⟩
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hne
      obtain ⟨x, hx, hx'⟩ := hs.realize (he.trans hd.symm) (fun _ => false)
      obtain ⟨y, hy, hy'⟩ := hs.realize (he.trans hd.symm) (fun u => unitDir t (a u))
      have eq := hr.fixed.eq hx hy
      have h0 : parityOver L x = false := by
        apply par_zero
        intro j hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (sub j hj)
        exact hx' u hu
      have h1 : parityOver L y = parityOver L (unitDir t) := by
        apply par_congr
        intro j hj
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (sub j hj)
        exact hy' u hu
      rw [h0, h1, count_unit, count_once hr.nd ht] at eq
      contradiction
    exact ⟨q,hq,fun _ => hu⟩
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨q,hq,fun e => (he e).elim⟩

theorem frame (hi : Inst37 σ) (hd : σ.Fp.length = 5) (hm : σ.Re.length = 6)
    (ha : Reads σ n a) (hs : Spans σ n a) (nd : (n.X.map a).Nodup) :
    ∃ q A V, Frame σ n a q A V := by
  obtain ⟨L,hr,ne⟩ := real_dependency hi (by omega)
  obtain ⟨q,hq,miss⟩ := omitted hr ne hs hd
  obtain ⟨V,hv⟩ := split_subset hi.normal.Renodup hr.nd (fun _ m => hr.real _ m)
  let A := L.erase q
  have pm : σ.Re.Perm (q :: (A ++ V)) := hv.trans ((List.perm_cons_erase hq).append_right V)
  have size := pm.length_eq
  rw [List.length_cons,List.length_append] at size
  refine ⟨q,A,V,hi,hd,by omega,pm,hr.perm (List.perm_cons_erase hq),?_⟩
  have sub (j) (m : j ∈ n.X.map a) : j ∈ σ.Re := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
    exact real_of_mem hi (ha _ hk).1
  by_cases e : n.X.length = 5
  · left
    refine perm_of_nodup_subset145 _ _ nd ?_ (by rw [List.length_append,List.length_map];omega)
    intro j m
    exact (List.mem_cons.mp (pm.mem_iff.mp (sub j m))).resolve_left (fun k => miss e (k ▸ m))
  have := hs.length
  exact .inr ((perm_of_nodup_subset145 _ _ nd sub (by rw [List.length_map];omega)).trans pm)

def Read (σ : State145) (n : Net) (a : Nat → Nat) (v : Values) : Prop :=
  ∀ i ∈ n.X, a i ∈ σ.Re ∧ Same σ.Dom (wire v i) (coord (a i))

theorem read (hi : Inst37 σ) (ha : Reads σ n a) (hv : ∀ i ∈ n.X, wire v i = n.port i) :
    Read σ n a v := by
  intro i m
  rw [hv _ m]
  exact ⟨real_of_mem hi (ha _ m).1,(ha _ m).2⟩

theorem Frame.display (h : Frame σ n a q A V) (r : Read σ n a v) (orient : Oriented σ b c)
    {α : Type} (L : List (α → Bool)) (len : L.length = 5) :
    ∃ p, let z := product p (L.take A.length)
         Nonempty (Model σ.Dom (target σ) v n.X (sumTest c (z :: L)) L) ∨
         Nonempty (Model σ.Dom (target σ) v n.X (sumTest c (z :: L)) (z :: L)) := by
  have lb : (A ++ V).length = σ.Fp.length := by rw [List.length_append,h.card,h.dim]
  obtain ⟨l,hl,e,hs⟩ := dependent (L := L) h.inst h.perm h.rel lb ⟨_,rfl⟩
    (lb.trans (h.dim.trans len.symm)) b
  let p := parityOver (q :: A) (oriented σ b σ.x0)
  let z := product p (L.take A.length)
  have th : (q :: (A ++ V)).map l = z :: L := by rw [List.map_cons,e,hl]
  have pm : (z :: L).Perm (σ.Re.map l) := th ▸ (h.perm.map l).symm
  refine ⟨p,?_⟩
  have form := inst11_of_inst37 h.inst
  rcases h.ports with t|t
  · exact .inl (signed form orient l pm (by rw [← hl];exact (t.map l).symm) r hs)
  exact .inr (signed form orient l pm (by rw [← th];exact (t.map l).symm) r hs)

theorem Frame.full (h : Frame σ n a q A V) (r : Read σ n a v) (orient : Oriented σ b c)
    (len : A.length = 5) :
    ∃ p, Nonempty (Model σ.Dom (target σ) v n.X (checkSix p c) quint) ∨
      Nonempty (Model σ.Dom (target σ) v n.X (checkSix p c) (six p)) := by
  obtain ⟨p,m⟩ := h.display r orient quint rfl
  dsimp only at m
  rw [len,show quint.take 5 = quint from rfl] at m
  exact ⟨p,m⟩

end KnuthNet.Six
