import KnuthConjecture.Network.HeavyBasis

set_option autoImplicit false

/-! # The ordinary program on the expensive side of a linked triangle -/

namespace KnuthNet.TableSearch

open KnuthMatrix

private theorem reorder {A B C : List Nat} (h : A.Perm B) (s : C.Sublist A) :
    ∃ D : List Nat, D.Sublist B ∧ D.Perm C := by
  induction h generalizing C with
  | nil => exact ⟨C,s,.refl _⟩
  | cons x _ ih =>
    cases s with
    | cons _ s =>
      obtain ⟨D,hd,hp⟩ := ih s
      exact ⟨D,.cons _ hd,hp⟩
    | cons_cons _ s =>
      obtain ⟨D,hd,hp⟩ := ih s
      exact ⟨x::D,.cons_cons _ hd,hp.cons _⟩
  | swap x y L =>
    cases s with
    | cons _ s =>
      cases s with
      | cons _ s => exact ⟨_,.cons _ (.cons _ s),.refl _⟩
      | cons_cons _ s => exact ⟨_,.cons_cons _ (.cons _ s),.refl _⟩
    | cons_cons _ s =>
      cases s with
      | cons _ s => exact ⟨_,.cons _ (.cons_cons _ s),.refl _⟩
      | cons_cons _ s => exact ⟨_,.cons_cons _ (.cons_cons _ s),.swap _ _ _⟩
  | trans _ _ ih ih' =>
    obtain ⟨_,s,hp⟩ := ih s
    obtain ⟨_,s,hq⟩ := ih' s
    exact ⟨_,s,hq.trans hp⟩

theorem selection {D : Domain} {s : Sig} {U L : List Nat} {G : Program}
    {v : Values} {o t d : Nat} {e : Samples D s t} {f : Nat → Nat} (hc : Chain U G o)
    (hs : Sound D v G) (hr : Same D s (wire v o)) (ht : ¬Fixed D s)
    (hn : U.Nodup) (hg : G.length ≤ d) (he : Displays e v U f) (hp : (U.map f).Perm L) :
    ∃ R : List Nat, R.Sublist L ∧ allows t d R = true := by
  obtain ⟨_,_,_,act,sub,le⟩ := hc.active_subset hs hr ht hn
  obtain ⟨R,hs,hp⟩ := reorder hp (sub.map f)
  have he' : Displays e v _ f := fun i hi => he i (sub.subset hi)
  exact ⟨R,hs,Bool.and_eq_true_iff.mpr ⟨act.cover he' hp,adequate e d act he'
    (Nat.le_trans le hg) hp⟩⟩

end KnuthNet.TableSearch

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {σ τ ρ : State145} {n : Net} {a : Nat → Nat} {W T : List Nat}
  {u q s d : Nat} {v : Values}

theorem Outside.display (h : Outside σ ρ W u (a q) (a s))
    (hs : Merged σ τ W u (a q) (a s)) (hb : Balanced τ)
    (hd : ρ.Fp.length = 5) (hl : W.length = 5)
    (hp : W.Perm T) (hr : Relates τ (a s :: T.take d)) :
    ∃ (e : Samples ρ.Dom (target ρ) (goal true Seven.five)) (f : Nat → Nat),
      T.map f = Seven.five ∧ (∀ t ∈ W, Shows e (coord t) (f t)) ∧
        Shows e (coord (a s)) (codeXor (Seven.five.take d)) := by
  have perm : ρ.Re.Perm T := h.real.symm ▸ hp
  have len : T.length = 5 := hp.length_eq.symm.trans hl
  obtain ⟨b,c,hc⟩ := orientation ρ
  have one : c = true := by
    cases c
    · exact (h.not_balanced hs hb (independent_balanced h.clean
        (by rw [h.real,hl,hd]) hc.zero)).elim
    rfl
  subst c
  obtain ⟨f,hf⟩ := Restriction.index_list (V := Seven.five) (perm.nodup_iff.mp h.clean.normal.Renodup)
    (by rw [len]; rfl)
  have free := FreeOn.of_span (W := ρ.Re) h.clean (by rw [h.real,hl,hd])
    (fun _ hz => hz.zero_of_real h.clean)
  obtain ⟨e,he⟩ := hc.table (inst11_of_inst37 h.clean) f
    (hf ▸ (perm.map f).symm : Seven.five.Perm _) (by
      intro i _
      obtain ⟨x,hx,eq⟩ := free.oriented b (fun j => (f j).testBit i)
      exact ⟨_,hx,eq⟩)
  refine ⟨e,f,hf,fun _ ht => he _ (h.real.symm ▸ ht),?_⟩
  let v : Values := fun x => x
  have ht : Displays e v (T.take d) f := fun _ hm => he _
    (perm.mem_iff.mpr (List.mem_of_mem_take hm))
  have par := ht.parity
  rw [List.map_take,hf] at par
  apply par.same
  apply Same.of_diff
  intro x hx y hy
  have hz := hs.cut.shift.mpr (h.cut.shift.mp (difference_direction hx hy))
  change xor (x (a s)) (y (a s)) = xor (parityOver (T.take d) x) (parityOver (T.take d) y)
  rw [← parityOver_xor]
  exact bxor_false145 (hr.direction hz)

theorem ReadTriangle.cube_table (h : ReadTriangle σ n a W u q s)
    (hp : phi11 σ = 20) (hd : σ.Fp.length = 6) (hn : ¬HasDirect σ)
    (ib : Below BalanceStep σ) (ip : Below PortStep σ) :
    ∃ d, (d = 3 ∨ d = 5) ∧ ∃ R : List Nat,
      let extra := codeXor (Seven.five.take d)
      (R.Sublist (extra :: Seven.five) ∧ allows (goal true Seven.five) 6 R = true) ∨
      (R.Sublist (extra :: Seven.five.tail) ∧ allows (goal true Seven.five) 7 R = true) := by
  obtain ⟨τ,hs⟩ := h.merge
  obtain ⟨η,ht⟩ := h.swap.merge
  have ha := h.balanced_after hs ib ip hn
  have pair := hs.pair ht ha (h.swap.balanced_after ht ib ip hn)
  obtain ⟨ρ,he⟩ := hs.outside (by omega) hn pair
  have hl : W.length = 5 := by
    have := h.perm.length_eq
    rw [phi11,h.inst.noAux] at hp
    simp only [List.length_cons] at *
    omega
  obtain ⟨L,hr,sub,either⟩ := hs.parity hn pair ha hl (by have := hs.rank; omega)
  obtain ⟨T,hw,hl',order⟩ := h.order hs hr sub (by omega)
  obtain ⟨e,f,hf,hw',ha'⟩ := Outside.display he hs ha (by have := he.rank; omega)
    hl hw (hr.perm (hl'.cons _))
  have cost := h.price
  have span := h.span.length
  obtain ⟨G,v,o,H⟩ := h.unfolded (by unfold Net.surplus; unfold Net.price at cost; omega)
  have hc := H.active
  have result := (Same.of_eq he.answer).trans (hc.result.restrict he.cut.sub)
  have nc := nonconstant he.clean (by rw [he.price,hp]; decide)
  have fixed : Fixed ρ.Dom (wire v q) := by
    apply ((H.value q h.left).restrict he.cut.sub).fixed
    refine ⟨ρ.x0 (a q),fun x hx => (signBit_eq σ (a q)).mp ?_⟩
    exact ((he.cut _).mp hx).2.trans ((he.cut _).mp (base ρ)).2.symm
  obtain ⟨J,r,hj,sound,result',len,_⟩ := hc.chain.mark_many hc.live
    (hc.sound.restrict he.cut.sub) (fun e => nc (result.fixed e)) (M := [q]) (V := n.X.erase q)
    (L := []) (by simp [h.left]) (by simp) (by
      intro i; simp [hc.nd.mem_erase_iff,and_comm]) (by simp) (by simp) (by simpa)
      (by simp)
  have lt : J.length + n.X.length + 1 ≤ n.price := by
    rw [List.map_singleton,List.sum_singleton,H.degree q h.left,h.once,H.length] at len
    unfold Net.price
    omega
  let c := codeXor (Seven.five.take L.length)
  let F (i) := if i = s then c else f (a i)
  have showF : Displays e v (n.X.erase q) F := by
    intro i hi
    obtain ⟨ne,hi⟩ := hc.nd.mem_erase_iff.mp hi
    apply Shows.same _ ((H.value _ hi).restrict he.cut.sub)
    unfold F
    split
    · subst i; exact ha'
    exact hw' _ (h.outside_mem _ hi ne (by assumption))
  have right := (List.mem_erase_of_ne h.ne).mpr h.right
  let B := (n.X.erase q).erase s
  have eq : (n.X.erase q).map F |>.Perm (c :: (B.map a).map f) := by
    have perm := (List.perm_cons_erase right).map F
    rw [List.map_cons,show F s = c from ite_eq_left rfl] at perm
    rw [List.map_map]
    apply perm.trans
    apply List.Perm.cons
    exact List.Perm.of_eq (List.map_congr_left (fun i hi => show F i = f (a i) from ite_eq_right
      (((hc.nd.erase q).mem_erase_iff.mp hi).1)))
  have use {d : Nat} {K : List Nat} (perm : (B.map a).Perm K) (le : J.length ≤ d) :=
    selection hj sound (result.trans result') nc (hc.nd.erase _) le showF
      (eq.trans ((perm.map f).cons _))
  refine ⟨_,either,?_⟩
  have count : (B.map a).length + 2 = n.X.length := by
    simp only [B,List.length_map,List.length_erase_of_mem right,List.length_erase_of_mem h.left]
    omega
  have nt : T.length = 5 := hw.length_eq.symm.trans hl
  change (B.map a).Perm T ∨ (B.map a).Perm T.tail at order
  rcases order with ord | ord
  · have := ord.length_eq
    obtain ⟨R,sub,yes⟩ := use ord (d := 6) (by omega)
    rw [hf] at sub
    exact ⟨R,.inl ⟨sub,yes⟩⟩
  have := ord.length_eq
  rw [List.length_tail] at this
  obtain ⟨R,sub,yes⟩ := use ord (d := 7) (by omega)
  rw [List.map_tail,hf] at sub
  exact ⟨R,.inr ⟨sub,yes⟩⟩

#print axioms ReadTriangle.cube_table

end KnuthNet
