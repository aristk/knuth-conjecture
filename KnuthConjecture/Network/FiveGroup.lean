import KnuthConjecture.Network.ControlFull
import KnuthConjecture.Network.SixCenter

set_option autoImplicit false

/-! # Five related signs and one independent sign -/

namespace KnuthNet.Restriction.Pentad

open KnuthMatrix KnuthChart

def R : Quint → Quad := Prod.snd
def D (p : Bool) := product p quad ∘ R
def E := W ∘ R
def F := A ∘ R
def H := B ∘ R
def J := C ∘ R
def data := [E,F,H,J]
def all (p : Bool) := D p :: data
def task (p c : Bool) := sumTest c (Q :: all p)

theorem free_symm (p c : Bool) : SymmetricData (task p c) Q data := by
  apply SymmetricData.of_perm
  intro T hp
  obtain ⟨t,ht⟩ := quint_read (T := Q :: T) (by rw [List.length_cons,← hp.length_eq];rfl)
  have he : Q ∘ t = Q ∧ pull t data = T := List.cons.inj ht
  have dep : D p ∘ t = D p := by
    change product p data ∘ t = product p data
    rw [product.pull,he.2,← product.perm hp]
  refine ⟨t,he.2,he.1,?_⟩
  rw [task,sumTest.pull]
  change sumTest c (Q ∘ t :: D p ∘ t :: pull t data) = _
  rw [he.1,dep,he.2]
  exact sumTest.perm ((hp.symm.cons _).cons _) _

theorem all_symm (p c : Bool) : SymmetricData (task p c) Q (all p) := by
  apply SymmetricData.of_perm
  intro T hp
  cases T with
  | nil => have := hp.length_eq; contradiction
  | cons a L =>
    obtain ⟨t,ht⟩ := quint_read (T := Q :: L) hp.length_eq.symm
    have he : Q ∘ t = Q ∧ pull t data = L := List.cons.inj ht
    have dep : D p ∘ t = a := by
      change product p data ∘ t = _
      rw [product.pull,he.2,product.first (L := data) (p := p) hp]
    have same : pull t (all p) = a :: L := by
      change D p ∘ t :: pull t data = _
      rw [dep,he.2]
    refine ⟨t,same,he.1,?_⟩
    rw [task,sumTest.pull]
    change sumTest c (Q ∘ t :: pull t (all p)) = _
    rw [he.1,same]
    exact sumTest.perm (hp.symm.cons _) _

theorem dep_neg (p) : pull (panel true (!p)) (all p) =
    if p then signedFive true else negList (signedFive true) := by
  change D p ∘ panel true (!p) :: pull (panel true (!p)) (pull (@Prod.snd Bool Quad) quad) = _
  have f : D p ∘ panel true (!p) = xor (!p) ∘ product true quad := by
    funext x
    cases p <;> simp [D,panel,R,opposite,product,quad,W,A,B,C,X,Y,Z]
  rw [f,panel.free]
  cases p <;> simp [signedFive,negList,Function.comp_def]

theorem outside (p c : Bool) (orient : c = true ∨ p = false) :
    task p c ∘ panel true (!p) = five 4 true (!c) := by
  rw [task,sumTest.pull,← as_five]
  change sumTest c (Q ∘ panel true (!p) :: pull (panel true (!p)) (all p)) = _
  rw [dep_neg]
  funext x
  rw [Bool.eq_iff_iff,sumTest,sumTest,decide_eq_true_iff,decide_eq_true_iff,
    List.map_cons,List.sum_cons,show (Q ∘ panel true (!p)) x = true from rfl]
  cases p
  · rw [ite_eq_right Bool.false_ne_true,negList.sum]
    cases c <;> simp [signZ] <;> omega
  obtain rfl := orient.resolve_right (by decide)
  simp [signZ];omega

theorem outside_changes (p c : Bool) (orient : c = true ∨ p = false) :
    ¬Determines (task p c) (all p) := by
  intro det
  let b := c && !p
  have h := det (false,b,b,b,b) (true,b,b,b,b) (by simp [all,D,data,E,F,H,J,R])
  cases p <;> cases c <;> first | contradiction | simp at orient

theorem outside_data (p c : Bool) (orient : c = true ∨ p = false) :
    Hard Quad (task p c) Q data (if c then 7 else 6) := by
  refine ⟨panel true (!p),⟨true,fun _ => rfl⟩,?_⟩
  have high : Lower (five 4 true (!c)) quad (if c then 7 else 6) := by
    cases c
    · exact odd_four true
    exact Odd.seven
  change Lower _ (pull _ (pull (@Prod.snd Bool Quad) quad)) _
  rw [outside _ _ orient,panel.free]
  cases p
  · exact high.all_neg
  exact high

theorem outside_all (p c : Bool) (orient : c = true ∨ p = false) :
    Hard Quad (task p c) Q (all p) (if c then 6 else 5) := by
  refine ⟨panel true (!p),⟨true,fun _ => rfl⟩,?_⟩
  have high : Lower (five 4 true (!c)) (signedFive true) (if c then 6 else 5) := by
    cases c
    · exact odd_five true
    exact Odd.six
  rw [outside _ _ orient,dep_neg]
  cases p
  · exact high.all_neg
  exact high

theorem biased_free (p) : Lower (task p true) quint 8 := by
  obtain ⟨t,fix,low⟩ := outside_data p true (.inl rfl)
  apply Lower.fix (a := Q) (R := data) _ .rfl t fix low
  exact fun det => outside_changes p true (.inl rfl)
    (fun x y eq => det x y (fun _ m => eq _ (List.mem_cons_of_mem _ m)))

theorem biased_all (p) : Lower (task p true) (Q :: all p) 7 := by
  obtain ⟨t,fix,low⟩ := outside_all p true (.inl rfl)
  exact Lower.fix (outside_changes p true (.inl rfl)) .rfl t fix low

end KnuthNet.Restriction.Pentad
