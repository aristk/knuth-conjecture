import KnuthConjecture.Network.LiftCore

set_option autoImplicit false

/-! # A row cannot collapse when the two lifted primaries are removed -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

theorem short_after_two (hn : r.Nodup) (hw : 3 ≤ r.length) (ne : e ≠ c)
    (hs : (omitNames [e,c] r).length < 2) : ∃ q, r.Perm [q,e,c] := by
  have he := length_omit [e,c] r (by simp [ne])
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,hn.count] at he
  have eq : r.length = 3 ∧ e ∈ r ∧ c ∈ r := by split at he <;> split at he <;> grind
  obtain ⟨q,hq⟩ := three_perm eq.1 eq.2.1 eq.2.2 ne
  exact ⟨q,hq.trans (by grind)⟩

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

theorem no_sum (hq : q ∈ n.U) (he : Same σ.Dom (n.port q)
    (fun z => xor (n.v z i) (n.v z j))) : False := by
  have crossed {w : Bits} {i j : Nat} (hz : Shift σ w)
      (hi : n.v σ.x0 i ≠ n.v (xorDir σ.x0 w) i)
      (hj : n.v σ.x0 j = n.v (xorDir σ.x0 w) j)
      (hs : Same σ.Dom (n.port q) (fun z => xor (n.v z i) (n.v z j))) :
      n.v σ.x0 q ≠ n.v (xorDir σ.x0 w) q := by
    intro eq
    have hh := hs.symm.agree (base σ) (dom_translate (base σ) hz) eq
    rw [hj] at hh
    exact hi (Bool.xor_left_inj.mp hh)
  have ex := crossed h.first.shift (h.changed (base σ)) (h.stays (base σ) h.swap.input h.ne.symm) he
  have ey := crossed h.second.shift (h.swap.changed (base σ)) (h.swap.stays (base σ) h.input h.ne)
    (he.trans (Same.of_eq (fun _ _ => Bool.xor_comm _ _)))
  have np : q ∉ n.P := by
    intro hp
    have ei := h.one.start q hp (fun e => ex (e _ (base σ)))
    have ej := h.two.start q hp (fun e => ey (e _ (base σ)))
    exact h.ne (Option.some.inj (ei.symm.trans ej))
  rcases List.mem_append.mp hq with hx | hy
  · by_cases eq : q = i
    · exact ey (h.swap.stays (base σ) hx (eq ▸ h.ne))
    exact ex (h.stays (base σ) hx eq)
  have cnt := h.basic.normal.paid q hy
  rw [List.count_append,List.count_eq_zero.mpr np,Nat.add_zero] at cnt
  exact h.no_pair_sum hy (h.basic.normal.branch _ hy cnt) h.input h.swap.input h.ne he

theorem new_width {e c : Nat} (hq : q ∉ n.R.flatten) (ne : e ≠ c)
    (he : Same σ.Dom (fun z => xor (n.v z e) (n.v z c)) (fun z => xor (n.v z i) (n.v z j)))
    (hr : r ∈ n.R) : 2 ≤ (omitNames [q,e,c] r).length := by
  have hm : omitNames [q,e,c] r = omitNames [e,c] r := by
    apply List.filter_congr
    intro l hl
    simp [show l ≠ q from fun eq => hq (List.mem_flatten.mpr ⟨_,hr,eq ▸ hl⟩)]
  rw [hm]
  apply Nat.le_of_not_gt
  intro hs
  obtain ⟨l,hl⟩ := short_after_two (h.basic.normal.distinct _ hr) (h.fit.run.wide _ hr) ne hs
  have hu := h.fit.run.lin.rows l (List.mem_flatten.mpr ⟨_,hr,hl.mem_iff.mpr (by simp)⟩)
  exact h.no_sum hu ((h.fit.run.row_xor hr hl).trans he)

theorem fresh : g.dst ∉ n.U :=
  fun e => h.fit.run.chain.sep e (mem_ids.mpr ⟨_,h.gate,rfl⟩)

theorem outside : g.dst ∉ n.R.flatten := fun e => h.fresh (h.fit.run.lin.rows _ e)

theorem degree : n.d i = n.R.flatten.count i + (arguments L).count i := by
  rw [n.degree (List.mem_append_left _ h.input)]
  obtain ⟨ha,hb⟩ := not_or.mp h.direct
  simp [(refs_perm h.perm _).count_eq,refs,arguments_refs,Ne.symm ha,Ne.symm hb,
    List.count_append,List.count_eq_zero.mpr h.gone]

theorem exclusive (ha : A ∈ L) (hi : A.reads i) (hj : A.reads j) : False :=
  h.ne (Option.some.inj ((h.send ha hi).symm.trans (h.swap.send ha hj)))

theorem lost_le {K : Program} (sub : K ⊆ L) :
    (arguments K).count i + (arguments K).count j ≤ K.length := by
  induction K with
  | nil => simp [arguments]
  | cons A K ih =>
    have ha := sub (List.mem_cons_self (a := A))
    have ea := h.opt.different h.nonzero A (h.old (List.mem_append_left _ ha)).1
    have no := h.exclusive ha
    have ne := h.ne
    have few : [A.a,A.b].count i + [A.a,A.b].count j ≤ 1 := by
      unfold Box.reads at no
      simp [List.count_cons]
      grind
    have := ih (fun _ e => sub (List.mem_cons_of_mem _ e))
    rw [show arguments (A::K) = [A.a,A.b] ++ arguments K from rfl,
      List.count_append,List.count_append,List.length_cons]
    omega

end LiftCore
end KnuthNet
