import KnuthConjecture.LowerBound.Class9
import KnuthConjecture.LowerBound.Price9

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ τ : State145} {m d e i j : Nat} {a b c : Bool}

theorem Fork.noRepeat9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j))
    (pi : 2 ≤ ports145 σ.c (.inp i)) {r : Nat} (hr : r < σ.c.length) (rd : r ≠ d)
    (ri : Reads σ.c[r] (.inp i)) (rj : Reads σ.c[r] (.inp j)) : False := by
  have ne := pd.ne (h.operands f.dl).2
  have pr : Pair9 σ.c[r] (.inp i) (.inp j) := by
    rcases ri with l|l <;> rcases rj with t|t
    · exact (ne (l.symm.trans t)).elim
    · exact .inl ⟨l,t⟩
    · exact .inr ⟨l,t⟩
    · exact (ne (l.symm.trans t)).elim
  obtain ⟨s,ds⟩ := f.first d f.dl f.dm
  cases fn : σ.c[r].fn with
  | andLike x y z => exact h.case3 hr x y z fn ri pi
  | xorLike t =>
    by_cases lt : r < d
    · apply h.separate f.dl (.gate r) lt (by simp) (xor t s)
      intro v _
      change gv11 σ.c d v = xor (gv11 σ.c r v) (xor t s)
      rw [pd.value h.inst.pre.wf ds,pr.value h.inst.pre.wf fn]
      simp
    · apply h.separate hr (.gate d) (show d < r by omega) (by simp) (xor s t)
      intro v _
      change gv11 σ.c r v = xor (gv11 σ.c d v) (xor s t)
      rw [pd.value h.inst.pre.wf ds,pr.value h.inst.pre.wf fn]
      simp

private theorem Fork.extra9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (ni : ¬ Reads (σ.c[e]'f.swap.dl) (.inp i)) (pi : 2 ≤ ports145 σ.c (.inp i)) :
    ∃ r, ∃ hr : r < σ.c.length, r ≠ d ∧ r ≠ e ∧ r ≠ m ∧ Reads σ.c[r] (.inp i) := by
  obtain ⟨r,hr,rd,ri⟩ := other h f.dl pi
  refine ⟨r,hr,rd,?_,?_,ri⟩
  · rintro rfl
    exact ni ri
  · rintro rfl
    rcases f.pair with ⟨l,t⟩ | ⟨l,t⟩ <;> simp [Reads,l,t] at ri

theorem Fork.vars9 (f : Fork σ m d e a b c) (h : Min11 σ) (base : Base9 σ d a)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j))
    (ni : ¬ Reads (σ.c[e]'f.swap.dl) (.inp i)) (nj : ¬ Reads (σ.c[e]'f.swap.dl) (.inp j))
    (enough : (2 ≤ ports145 σ.c (.inp i) ∧ 2 ≤ ports145 σ.c (.inp j)) ∨
      ((2 ≤ ports145 σ.c (.inp i) ∨ 2 ≤ ports145 σ.c (.inp j)) ∧
        ∃ k, Reads (σ.c[e]'f.swap.dl) (.inp k) ∧ ports145 σ.c (.inp k) = 1)) : False := by
  obtain ⟨τ,sub,dim,ph,cost,fi,fj⟩ := f.fixed9 h base i j pd
  have high := f.high h
  have s : Slice σ τ := ⟨sub.inst,dim,sub.target,by omega⟩
  have ij : i ≠ j := fun eq => pd.ne (h.operands f.dl).2 (congrArg Wire.inp eq)
  have ri := f.ref pd.read
  have rj := f.ref pd.swap.read
  rcases enough with ⟨pi,pj⟩ | ⟨one,k,rk,pk⟩
  · obtain ⟨r,hr,rd,re,rm,ir⟩ := f.extra9 h ni pi
    obtain ⟨t,ht,td,te,tm,jt⟩ := f.extra9 h nj pj
    have ne : r ≠ t := by rintro rfl; exact f.noRepeat9 h pd pi hr rd ir jt
    let H (w : Wire) := w = .gate e
    have inp : Inputs σ τ H [i,j].length := by
      refine omitInputs h _ (by simp [ij]) ?_ (fun n hn _ => subAtoms h sub n hn) ?_
      · simpa using And.intro ri rj
      · intro n hn _
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
        rcases hn with rfl | rfl
        · exact .inl fi
        · exact .inl fj
    have cheap (n) (hn : n ∈ [r,t]) : Cheap σ τ n := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨hr,i,fi,ir⟩
      · exact ⟨ht,j,fj,jt⟩
    refine f.spend h s ph [r,t] H inp (by simp [ne]) ?_ ?_ (by simp [H]) ?_
      (fun n hn _ => .inr (cheap n hn)) (by simpa using cost)
    · intro n hn
      refine ⟨?_,?_,?_,.inr (cheap n hn)⟩ <;> simp at hn <;> omega
    · intro n hn
      simp [H] at hn
      exact hn.symm ▸ f.em
    · rintro n hn w rw (rfl : w = .gate e)
      exact .inr (.inl (f.swap.sole hn rw))
  · have ik : i ≠ k := by rintro rfl; exact ni rk
    have jk : j ≠ k := by rintro rfl; exact nj rk
    obtain ⟨r,rd,re,rm,cheap⟩ : ∃ r, r ≠ d ∧ r ≠ e ∧ r ≠ m ∧ Cheap σ τ r := by
      rcases one with pi | pj
      · obtain ⟨r,hr,rd,re,rm,ir⟩ := f.extra9 h ni pi
        exact ⟨r,rd,re,rm,hr,i,fi,ir⟩
      · obtain ⟨r,hr,rd,re,rm,jr⟩ := f.extra9 h nj pj
        exact ⟨r,rd,re,rm,hr,j,fj,jr⟩
    let H (w : Wire) := w = .gate e ∨ w = .inp k
    have inp : Inputs σ τ H [i,j,k].length := by
      refine omitInputs h _ (by simp [ij,ik,jk]) ?_ (fun n hn _ => subAtoms h sub n hn) ?_
      · simpa using And.intro ri (And.intro rj (f.swap.ref rk))
      · intro n hn nh
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact .inl fi
        · exact .inl fj
        · exact (nh (.inr rfl)).elim
    refine f.spend h s ph [r] H inp (by simp) ?_ ?_ (by simp [H]) ?_ ?_ (by simpa using cost)
    · simpa using And.intro rd (And.intro re (And.intro rm (Or.inr cheap : r < m ∨ _)))
    · intro n hn
      simp [H] at hn
      exact hn.symm ▸ f.em
    · intro n hn w rw hw
      rcases hw with rfl | rfl
      · exact .inr (.inl (f.swap.sole hn rw))
      · exact .inr (.inr (.inr ⟨only f.swap.dl hn rk pk rw,rfl⟩))
    · intro n hn _
      rw [List.mem_singleton.mp hn]
      exact .inr cheap

end C9
