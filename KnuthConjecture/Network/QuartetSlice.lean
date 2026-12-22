import KnuthConjecture.Network.QuartetDouble

set_option autoImplicit false

/-! # Even with one data wire gated by equality of the controls, six gates are necessary -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

theorem Model.touched {α : Type} {D : Domain} {s : Sig} {v : Values} {U : List Nat}
    {L : List (α → Bool)} {f a : α → Bool} {G : Program} {o : Nat}
    (m : Model D s v U f L) (ch : Chain U G o) (snd : Sound D v G) (ans : Same D s (wire v o))
    (x y) (ne : f x ≠ f y) (only : ∀ l ∈ L, l x ≠ l y → l = a) :
    ∃ i ∈ U, m.label i = a ∧ 0 < (refs G o).count i := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply m.inputs (V := U.filter (refs G o).contains) (ch.change
    (fun i used hu => List.mem_filter.mpr ⟨hu,List.contains_iff_mem.mpr used⟩)
    (fun _ h => ch.sep (List.mem_filter.mp h).1)) snd ans (fun _ h => (List.mem_filter.mp h).1)
  intro l hl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hu,used⟩ := List.mem_filter.mp hi
  exact Classical.byContradiction (fun h => no ⟨i,hu,
    only _ (m.perm.mem_iff.mpr (List.mem_map_of_mem hu)) h,
    List.count_pos_iff.mpr (List.contains_iff_mem.mp used)⟩)

namespace Block

def gated (b : Bool) (t : Quint) : Quint :=
  (Q t,V t,if Q t = V t then F t else b,H t,J t)

theorem gated_cost (b : Bool) : Lower (neg false ∘ gated b) (pull (gated b) quint) 6 := by
  let z : Quint := (!b,!b,b,b,b)
  let x : Quint := (b,!b,b,b,b)
  let y : Quint := (!b,b,b,b,b)
  have ex : (neg false ∘ gated b) z ≠ (neg false ∘ gated b) x := by cases b <;> intro e <;> contradiction
  have ey : (neg false ∘ gated b) z ≠ (neg false ∘ gated b) y := by cases b <;> intro e <;> contradiction
  have chg : Changes (neg false ∘ gated b) := ⟨z,x,ex⟩
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  obtain ⟨P,r,c,sound,res,live,_,le⟩ := ch.trim_live snd ans (m.varies chg)
  have ok {u v} : gated b (u,v,b,b,b) = (u,v,b,b,b) := by
    by_cases h : u = v <;> simp [gated,Q,V,F,H,J,A,B,C,W,X,Y,Z,h]
  obtain ⟨i,hi,ei,ci⟩ := m.touched c sound res z x ex (a := Q ∘ gated b) (by
    intro l mem ne
    change l ∈ [Q ∘ gated b,V ∘ gated b,F ∘ gated b,H ∘ gated b,J ∘ gated b] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · rfl
    all_goals exact (ne (by simp only [z,x,Function.comp_apply,ok]; rfl)).elim)
  obtain ⟨j,hj,ej,cj⟩ := m.touched c sound res z y ey (a := V ∘ gated b) (by
    intro l mem ne
    change l ∈ [Q ∘ gated b,V ∘ gated b,F ∘ gated b,H ∘ gated b,J ∘ gated b] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · rfl
    all_goals exact (ne (by simp only [z,y,Function.comp_apply,ok]; rfl)).elim)
  have diff : i ≠ j := by
    rintro rfl
    have := congrFun (ei.symm.trans ej) (true,false,b,b,b)
    contradiction
  let t (r : Trio) : Quint := (false,false,r)
  have low : Lower ((neg false ∘ gated b) ∘ t) (pull t (pull (gated b) data)) 4 := by
    have e : (neg false ∘ gated b) ∘ t = apply3 major := by
      funext a
      change neg false (false,false,X a,Y a,Z a) = _
      rw [diagonal,Bool.false_xor]; rfl
    rw [e]
    exact majority
  have := (low.two_marks m c nd sound res live hi hj diff (by rw [ei,ej];exact .rfl)
    ⟨false,by rw [ei];intros;rfl⟩ ⟨false,by rw [ej];intros;rfl⟩).1
  omega

end Block

end KnuthNet.Restriction
