import KnuthConjecture.Network.PhasePlan

set_option autoImplicit false

/-! # An assignment with one discounted pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {A X Y P U T Z Q B L W : List Nat} {S : Rows} {v w : Values} {c : Int}

def PairRate (σ τ : State145) (v : Values) (p q : Nat) : Prop :=
  (Toll σ τ 4 ∧ Same τ.Dom (wire v p) (wire v q)) ∨
    (Toll σ τ 7 ∧ Fixed τ.Dom (wire v p) ∧ Fixed τ.Dom (wire v q))

theorem plan_pair (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) (nd : A.Nodup)
    (rate : PairRate σ τ v p q) (tail : Plan τ ρ v ((A.erase p).erase q) c) :
    Plan σ ρ v A (1+c) := by
  intro X Y R P w h hv hx hw
  let L := (A.erase p).erase q
  have perm : A.Perm (p :: q :: L) := (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hq)).cons p)
  obtain ⟨np, nd'⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  obtain ⟨nq, nl⟩ := List.nodup_cons.mp nd'
  have sub (j) (hj : j ∈ L) := perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  obtain ⟨T,S,Q,hs,_,hj⟩ := h.price_pair_at hv (hx _ hp) (hx _ hq) ne
    (by rw [hw _ hp,hw _ hq];exact rate)
  have keep (i) (hi : i ∈ L) : i ∈ T ∧ (R.flatten ++ P).count i = (S.flatten ++ Q).count i :=
    hj i (hx _ (sub i hi)) (fun e => np (List.mem_cons_of_mem _ (e ▸ hi))) (fun e => nq (e ▸ hi))
  obtain ⟨_,_,_,ht⟩ := tail hs.move.lin hs.move.holds (fun i hi => (keep i hi).1)
    (fun _ e => hw _ (sub _ e))
  refine ⟨_,_,_,(hs.trans ht).mono ?_⟩
  rw [fees_perm perm, fees_head np (L := R.flatten ++ P) (fun _ _ => rfl),
    fees_head nq (fun i hi => (keep i hi).2)]
  unfold L
  split <;> split <;> omega

/-- Either assign every primary, or leave two positions in one
equation with a prescribed XOR. -/
def Assigned (D : Domain) (v : Values) (A : List Nat) (I : Rows) : Prop :=
  (∀ i ∈ A, Fixed D (wire v i)) ∨
    (A.Nodup ∧ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ (∃ r ∈ I, p ∈ r ∧ q ∈ r) ∧
      Same D (wire v p) (wire v q) ∧ ∀ i ∈ A, i ≠ p → i ≠ q → Fixed D (wire v i))

theorem Assigned.fixed {D : Domain} (h : Assigned D v A I) : Fixed D (par v A) := by
  rcases h with hf | ⟨nd,p,hp,q,hq,ne,_,he,hf⟩
  · exact Fixed.parity hf
  let L := (A.erase p).erase q
  have perm : A.Perm (p :: q :: L) := (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr hq)).cons p)
  obtain ⟨np, nt⟩ := List.nodup_cons.mp (perm.nodup_iff.mp nd)
  have nq := (List.nodup_cons.mp nt).1
  have fix : Fixed D (par v L) := by
    apply Fixed.parity
    intro i hi
    have hm := List.mem_cons_of_mem q hi
    exact hf _ (perm.mem_iff.mpr (List.mem_cons_of_mem p hm))
      (fun e => np (e ▸ hm)) (fun e => nq (e ▸ hi))
  have eq : par v A = fun x => xor (xor (wire v p x) (wire v q x)) (par v L x) := by
    funext x
    rw [par,par_perm perm,Bool.xor_assoc]
    rfl
  rw [eq]
  exact Fixed.xor he fix

theorem Assigned.holds {D : Domain} (h : Assigned τ.Dom v (places X I) I)
    (g : Guess Y U J v w) (hl : Lin X Y (I ++ J) P)
    (hm : Minor Y I J U Z) (hd : ∀ x, D x → τ.Dom x)
    (hb : ∀ i ∈ boundary Z I, Fixed D (wire w i)) : Holds D w I := by
  have split (i) (hi : i ∈ I.flatten) (hu : i ∉ U) :
      i ∈ places X I ∨ i ∈ boundary Z I := by
    have hc := hl.rows i (by rw [List.flatten_append]; exact List.mem_append_left _ hi)
    rcases List.mem_append.mp hc with hi' | hi'
    · exact .inl (places.mem.mpr ⟨hi, hi'⟩)
    exact .inr (boundary.mem.mpr ⟨(List.mem_append.mp (hm.1.mem_iff.mp hi')).resolve_left hu, hi⟩)
  have eq (i) (hi : i ∈ places X I) : wire w i = wire v i :=
    funext (g.off _ (hl.avoid (places.mem.mp hi).2))
  rcases h with hf | ⟨nd,p,hp,q,hq,ne,hr,he,hf⟩
  · apply g.temp_holds
    intro i hi hu
    rcases split i hi hu with e | e
    · rw [eq i e]; exact (hf i e).restrict hd
    exact hb _ e
  apply g.pair_holds nd (places.mem.mp hp).2 (places.mem.mp hq).2 ne hr _
    (by rw [eq _ hp,eq _ hq];exact he.restrict hd)
  intro i hi hu hip hiq
  rcases split i hi hu with e | e
  · rw [eq i e]; exact (hf i e hip hiq).restrict hd
  exact hb _ e

#print axioms Assigned.holds

end KnuthNet
