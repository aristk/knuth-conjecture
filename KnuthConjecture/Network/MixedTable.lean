import KnuthConjecture.Network.ComparatorErase

set_option autoImplicit false

/-! # The residual tests on a five-term relation -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

namespace Five

open TableSearch

/-- Try either at most three available coordinates, ignoring all gate costs,
or all four coordinates with the specified gate budget. -/
def admits (t d : Nat) :=
  anyChoice (fun L => Nat.beq (Nat.land (separation L) t) t) 3 four [] ||
    anyChoice (allows t d) (d+1) four []

def both (p c : Bool) :=
  let v := neg p (codeXor four) :: four
  admits (goal c v) 3 && (sums four).any (fun u => admits (goal c (u::v)) 4)

set_option maxHeartbeats 30000000 in
theorem incompatible (p c : Bool) : both p c = false := by cases p <;> cases c <;> decide +kernel

variable {U : List Nat} {s : Sig} {d mask : Nat}

theorem passes (e : Samples τ.Dom s mask) (hu : U.length = 4) (hd : d ≤ 4)
    (hf : ∀ i ∈ U, ∃ t ∈ four, Shows e (coord (a i)) t)
    (hs : ¬Fixed τ.Dom s → Implements τ s U a d) : admits mask d = true := by
  rw [admits,Bool.or_eq_true]
  by_cases fixed : Fixed τ.Dom s
  · left
    have hh : Displays e (fun _ _ => false) [] id := by intro i hi; contradiction
    apply anyChoice.sound (U := []) (by decide) (by simp)
    intro L hl
    exact hh.cover hl (fun _ hx _ hy _ => fixed.eq hx hy)
  obtain ⟨m,run,hx,fee,reads⟩ := hs fixed
  let A (s) := ∃ y ∈ four, Shows e s y
  have src : Sources τ.Dom A m := by
    constructor
    intro i hi
    rw [hx] at hi
    exact ⟨_,hf _ hi,reads _ hi⟩
  obtain ⟨n,opt⟩ := best_exists run src
  have hl := opt.low m run src
  have price : n.gates + n.X.length ≤ d + 4 := by
    unfold Net.price at hl
    rw [hx,hu] at hl
    omega
  have each (i) (hi : i ∈ n.X) : ∃ t ∈ four, Shows e (n.port i) t := by
    obtain ⟨_,⟨t,hm,hf⟩,he⟩ := opt.src.input _ hi
    exact ⟨_,hm,hf.same he⟩
  by_cases len : n.X.length ≤ 3
  · left
    classical
    let f i := if hi : i ∈ n.X then Classical.choose (each i hi) else 0
    have col (i) (hi : i ∈ n.X) : f i ∈ four ∧ Shows e (n.port i) (f i) := by
      simp only [f,dif_pos hi]; exact Classical.choose_spec (each i hi)
    apply anyChoice.sound (U := n.X.map f) (by rw [List.length_map];exact len)
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact (col _ hi).1
    intro L hp
    rw [List.append_nil] at hp
    have disp : Displays e n.v n.X f := fun i hi => (col _ hi).2
    exact disp.cover hp (fun _ hx _ hy eq => opt.run.agree hx hy eq)
  right
  obtain ⟨_,_,_,_,act,lg,val⟩ := opt.toOpt.active (opt.basic fixed) fixed
    (by unfold Net.surplus;omega) (by omega)
  apply act.pool (by omega)
  intro i hi
  rw [val _ hi]
  exact each i hi

#print axioms incompatible
#print axioms passes
end Five
end KnuthNet
