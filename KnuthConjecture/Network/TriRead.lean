import KnuthConjecture.Network.ThreeMatching
import KnuthConjecture.Network.TriMeet

set_option autoImplicit false

/-! # Lifting an assignment of independent signs to the wires -/

namespace KnuthNet.Three

open KnuthMatrix KnuthChart Restriction Restriction.Three

variable {σ : State145} {n : Net} {a f : Nat → Nat} {G : Program}
    {o i j r s d t u v w : Nat} {V : Values} {T : List Nat}

theorem inverse_on (nd : (n.X.map a).Nodup) :
    ∃ f : Nat → Nat, ∀ i ∈ n.X, f (a i) = i := by
  obtain ⟨f,hf⟩ := index_list nd (V := n.X) (List.length_map _)
  rw [List.map_map] at hf
  exact ⟨f,List.map_inj_left.mp (hf.trans (List.map_id' _).symm)⟩

theorem inverse_perm (inv : ∀ i ∈ n.X, f (a i) = i)
    (pm : (n.X.map a).Perm T) : n.X.Perm (T.map f) := by
  have eq : (n.X.map a).map f = n.X := by
    rw [List.map_map]
    exact (List.map_congr_left inv).trans (List.map_id' _)
  exact eq ▸ pm.map f

theorem inverse_name (inv : ∀ i ∈ n.X, f (a i) = i)
    (hi : i ∈ n.X.map a) : f i ∈ n.X ∧ a (f i) = i := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  rw [inv x hx]
  exact ⟨hx,rfl⟩

theorem Reading.row (h : Reading σ n a G V o)
    (pm : (n.X.map a).Perm T) (nd : (n.X.map a).Nodup)
    (bits : List (Word → Bool)) (len : T.length = bits.length) :
    ∃ row : Word → Bits, (∀ t, σ.Dom (row t)) ∧
      T.map (fun i t => signBit σ (row t) i) = bits := by
  obtain ⟨l,hl⟩ := index_list (pm.nodup_iff.mp nd) len
  have ex (t : Word) : ∃ x, σ.Dom x ∧ ∀ i ∈ T, signBit σ x i = l i t := by
    obtain ⟨x,hx,e⟩ := h.free.oriented false (fun i => l i t)
    exact ⟨x,hx,fun i hi => by simpa [oriented] using e _ (pm.symm.subset hi)⟩
  let row t := (ex t).choose
  refine ⟨row,fun t => (ex t).choose_spec.1,?_⟩
  rw [← hl]
  exact List.map_congr_left (fun i hi => funext (fun t => (ex t).choose_spec.2 i hi))

theorem Reading.input (h : Reading σ n a G V o)
    (inv : ∀ i ∈ n.X, f (a i) = i) (hi : i ∈ n.X.map a)
    {row : Word → Bits} {x : Word → Bool} {p : Bool} (dom : ∀ t, σ.Dom (row t))
    (eq : (fun t => signBit σ (row t) i) = fun t => xor p (x t)) :
    Restriction.Three.Input V row (f i) x := by
  obtain ⟨m,e⟩ := inverse_name inv hi
  obtain ⟨q,hq⟩ := (h.value _ m).phase
  refine ⟨xor q (xor (σ.sign i) p),fun t => ?_⟩
  have r := congrFun eq t
  change xor (σ.sign i) (row t i) = xor p (x t) at r
  have l := hq (row t) (dom t)
  change V (row t) (f i) = xor q (row t (a (f i))) at l
  rw [l,e,Bool.xor_assoc,Bool.xor_assoc,← r]
  simp

theorem together (inv : ∀ i ∈ n.X, f (a i) = i) (p : Siblings G o (f i) (f j)) :
    Together n.X a G o i j := by
  rintro x hx y hy rfl rfl
  simpa [inv x hx,inv y hy] using p

end KnuthNet.Three
