import KnuthConjecture.Network.ParallelPrice
import KnuthConjecture.Network.SmallSums

set_option autoImplicit false

/-! # Every fixed sign must be cancelled by a matching character -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {w : Bits} {l : Sig} {G : Domain} {M k : Int} {L : List Mode}

def Changes (σ τ : State145) (l : Sig) (z : Bits) : Prop :=
  Shift σ z ∧ l z = false ∧ Coherent σ τ z

theorem Changes.zero (hl : BoolLinearForm l) : Changes σ τ l (fun _ => false) :=
  ⟨Shift.origin σ,hl.zero,fun _ _ _ _ _ => rfl⟩

theorem Changes.add (hl : BoolLinearForm l) (h : Changes σ τ l z) (g : Changes σ τ l v) :
    Changes σ τ l (xorDir z v) := by
  refine ⟨h.1.add g.1,by rw [hl.map_xor,h.2.1,g.2.1];rfl,?_⟩
  intro i hi j hj he
  simp [xorDir,h.2.2 i hi j hj he,g.2.2 i hi j hj he]

def DistinctOn (G : Domain) (W : List Nat) : Prop :=
  (∀ i ∈ W, ∃ z, G z ∧ z i = true) ∧
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∃ z, G z ∧ z i ≠ z j

theorem spectrum_match (hm : M = 3 ∨ M = 9)
    (hz : G (fun _ => false)) (ha : ∀ x, G x → ∀ u, G u → G (xorDir x u))
    (hf : ∀ x, G x → spectrumAt ((k,[i]) :: L) x % M = 0)
    (hk : k % M ≠ 0) : ∃ m ∈ L, ∀ u, G u → u i = parityOver m.2 u := by
  classical
  let R (m : Mode) := ∀ u, G u → u i = parityOver m.2 u
  let w (m : Mode) : Int := if R m then 1 else 0
  have act (m : Mode) (x y : Bits) :
      rootSign m (xorDir x y) = signZ (parityOver m.2 y) * rootSign m x := by
    rw [rootSign,rootSign,(parityOver_boolLinear _).map_xor,signZ_xor]
    simp only [Int.mul_comm,Int.mul_left_comm]
  have hw : Consistent G ((k,[i]) :: L) (fun m => parityOver m.2) w := by
    intro m _ n _ he
    have eq : R m ↔ R n :=
      ⟨fun h z hz => (h z hz).trans (he z hz),fun h z hz => (h z hz).trans (he z hz).symm⟩
    simp [w,eq]
  have h := total.weighted hm ha (fun i _ x _ y _ => act i x y) hf hw _ hz
  apply Classical.byContradiction
  intro no
  have rest : (L.map fun m => w m * rootSign m (fun _ => false)).sum = 0 := by
    have van (B : List Mode) (hs : B ⊆ L) :
        (B.map fun m => w m * rootSign m (fun _ => false)).sum = 0 := by
      induction B with
      | nil => rfl
      | cons m B ih =>
        rw [List.map_cons,List.sum_cons,ih (fun _ e => hs (List.mem_cons_of_mem _ e))]
        simp [w,show ¬R m from fun hr => no ⟨m,hs List.mem_cons_self,hr⟩]
    exact van L (fun _ e => e)
  have one : w (k,[i]) = 1 := ite_eq_left (by simp [R,parityOver])
  simp only [total,List.map_cons,List.sum_cons,one,rest,Int.add_zero,Int.one_mul] at h
  exact hk (by simpa [rootSign,parityOver,signZ] using h)

theorem match_sign (hm : M = 3 ∨ M = 9) (hk : k % M ≠ 0)
    (hz : G (fun _ => false)) (ha : ∀ x, G x → ∀ u, G u → G (xorDir x u))
    (hn : W.Nodup) (hd : DistinctOn G W) (hi : i ∈ W) (s v : Bits) (c : Int)
    (hf : ∀ x, G x →
      (k * (c + (W.map (fun j => signZ (xor (s j) (xor (v j) (x j))))).sum) +
        spectrumAt L x) % M = 0) :
    ∃ m ∈ L, ∀ u, G u → u i = parityOver m.2 u := by
  let entry (j : Nat) : Mode := (k * signZ (xor (s j) (v j)),[j])
  let A := (W.erase i).map entry
  have h (x) (hx : G x) :
      spectrumAt (entry i :: ((k*c,[]) :: (A ++ L))) x % M = 0 := by
    have es (j : Nat) : rootSign (entry j) x = k * signZ (xor (s j) (xor (v j) (x j))) := by
      simp [rootSign,entry,parityOver,signZ_xor,Int.mul_assoc]
    have he := hf x hx
    rw [sum_map_perm_int145 _ (List.perm_cons_erase hi),Int.mul_add,← sum_map_mul_left_int] at he
    simp only [spectrumAt,total,A,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,es] at he ⊢
    rw [show rootSign (k*c,[]) x = k*c by simp [rootSign,signZ,parityOver]]
    rcases hm with rfl | rfl <;> omega
  have ne : k * signZ (xor (s i) (v i)) % M ≠ 0 := by
    cases xor (s i) (v i) <;> simp [signZ] <;> rcases hm with rfl | rfl <;> omega
  obtain ⟨m,e,he⟩ := spectrum_match (i := i) hm hz ha h ne
  rcases List.mem_cons.mp e with rfl | e
  · obtain ⟨z,hz,ho⟩ := hd.1 i hi
    exact (Bool.false_ne_true ((he z hz).symm.trans ho)).elim
  rcases List.mem_append.mp e with e | e
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp e
    obtain ⟨hne,hj⟩ := (List.Nodup.mem_erase_iff hn).mp hj
    obtain ⟨z,hz,ho⟩ := hd.2 i hi j hj hne.symm
    exact (ho (by simpa [entry,parityOver] using he z hz)).elim
  exact ⟨m,e,he⟩

end KnuthChart
