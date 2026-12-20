import KnuthConjecture.LowerBound.Replace9
import KnuthConjecture.LowerBound.Reverse9

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ : State145} {m d e u i j k : Nat} {a b c : Bool} {w : Wire}

def OutsideReader9 (σ : State145) (i : Nat) (D : List Nat) : Prop :=
  ∃ (k : Nat) (hk : k < σ.c.length), k ∉ D ∧ Reads σ.c[k] (.inp i)

theorem indexRemove9 {α : Type} {x : α} : ∀ (l : List α) (j : Nat),
    x ∈ removeAt j l → ∃ (k : Nat) (hk : k < l.length), k ≠ j ∧ l[k] = x
  | [], _, h => by simp [removeAt] at h
  | _ :: l, 0, h => by
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem (show x ∈ l from h)
    exact ⟨k+1,by simpa using hk,by omega,by simp⟩
  | a :: l, j+1, h => by
    rcases List.mem_cons.mp (show x ∈ a :: removeAt j l from h) with rfl | h
    · exact ⟨0,by simp,by omega,rfl⟩
    obtain ⟨k,hk,ne,rfl⟩ := indexRemove9 l j h
    exact ⟨k+1,by simpa using hk,by omega,by simp⟩

theorem second9 (h : Min11 σ) (hk : k < σ.c.length) (pi : 2 ≤ ports145 σ.c (.inp i)) :
    OutsideReader9 σ i [k] := by
  have bal := ports_removeAt_eq145 (.inp i) σ.c k hk
  have ne := (h.operands hk).2
  have pos : 1 ≤ ports145 (removeAt k σ.c) (.inp i) := by
    split at bal <;> split at bal <;> first | omega | grind
  obtain ⟨g,hg,r⟩ := reader_of_ports11 _ _ pos
  obtain ⟨l,hl,n,rfl⟩ := indexRemove9 _ _ hg
  exact ⟨l,hl,by simp [n],r⟩

theorem singleWays9 (h : Min11 σ) (el : e < σ.c.length)
    (pe : Pair9 σ.c[e] (.gate u) w) (pu : ports145 σ.c (.gate u) = 1) :
    paths11 σ.c u σ.c.length e = 1 := by
  have wf := h.inst.pre.wf
  have ue : u < e := pe.ok wf
  have zero (j : Nat) (je : j < e) (ne : j ≠ u) : paths11 σ.c u σ.c.length j = 0 := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have hj := Nat.lt_trans je el
      have z (v : Wire) (hv : v ∈ preds11 σ.c j) : ways σ.c u σ.c.length v = 0 := by
        cases v with
        | gate k =>
          have lt := predLower wf hv
          apply ih k lt (by omega)
          rintro rfl
          apply Nat.ne_of_lt je
          apply only el hj pe.read pu
          simpa [preds11,List.getElem?_eq_getElem hj,Reads,eq_comm] using hv
        | _ => rfl
      rw [waysPred wf hj ne,z _ (by simp [preds11,List.getElem?_eq_getElem hj]),
        z _ (by simp [preds11,List.getElem?_eq_getElem hj])]
  have nw := pe.swap.ne (h.operands el).2
  have zw : ways σ.c u σ.c.length w = 0 := by
    have ok := pe.swap.ok wf
    cases w with
    | gate j => exact zero j ok (fun e => nw (congrArg Wire.gate e))
    | _ => rfl
  rw [waysPred wf el (by omega : e ≠ u)]
  have self : ways σ.c u σ.c.length (.gate u) = 1 := paths_self11 _ _
  rcases pe with ⟨l,r⟩ | ⟨r,l⟩ <;> rw [l,r,zw,self]

theorem fresh9 (h : Min11 σ) (el : e < σ.c.length)
    (pe : Pair9 σ.c[e] (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (ul : u < σ.c.length) : ¬ Reads σ.c[u] w := by
  have ue : u < e := pe.ok h.inst.pre.wf
  obtain ⟨g,hg,v,p,nl,nr⟩ := h.fresh (j := u) (by omega)
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hg
  have ke := only el hk pe.read pu (show Pair9 _ _ _ from p).read
  subst k
  have ne := pe.ne (h.operands el).2
  have eq : w = v := by
    unfold Pair9 at pe
    grind
  subst v
  exact fun r => r.elim (Ne.symm nl) (Ne.symm nr)

theorem Fork.leaf9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (hi : referencesInput σ.c i = true) : OutsideReader9 σ i [e,u] := by
  have el := f.swap.dl
  have ue : u < e := pe.ok h.inst.pre.wf
  have ul := Nat.lt_trans ue el
  have miss := fresh9 h el pe pu ul
  have conflict (re : Reads σ.c[e] (.inp i)) (ru : Reads σ.c[u] (.inp i)) : False := by
    have eq : w = .inp i := by
      unfold Pair9 at pe
      unfold Reads at re
      grind
    exact miss (eq.symm ▸ ru)
  apply Classical.byContradiction
  intro no
  have either9 (k) (hk : k < σ.c.length) (r : Reads σ.c[k] (.inp i)) : k = e ∨ k = u := by
    by_cases q : k = e ∨ k = u
    · exact q
    exact (no ⟨_,hk,by simpa using q,r⟩).elim
  have one : ports145 σ.c (.inp i) = 1 := by
    have pos := (Rotate9.ref_iff _ _).mp hi
    apply Nat.le_antisymm _ pos
    apply Nat.le_of_not_gt
    intro two
    obtain ⟨k,hk,ne,r⟩ := second9 h el two
    have ku := (either9 k hk r).resolve_left (by simpa using ne)
    subst k
    obtain ⟨k,hk,ne,re⟩ := second9 h ul two
    have ke := (either9 k hk re).resolve_right (by simpa using ne)
    subst k
    exact conflict re r
  obtain ⟨g,hg,r⟩ := (referencesInput_iff145 _ _).mp hi
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hg
  apply f.swap.noReversal9 h
  rcases either9 k hk r with rfl | rfl
  · right
    rcases pe with ⟨l,r'⟩ | ⟨r',l⟩ <;> grind
  · left
    refine ⟨_,ue,singleWays9 h el pe pu,.inp i,?_,one⟩
    simpa [preds11,List.getElem?_eq_getElem hk,eq_comm] using r

theorem earlier9 (h : Min11 σ) (dk : d < k) (kl : k < σ.c.length)
    (pd : Pair9 σ.c[d] (.inp i) (.inp j)) (pk : Pair9 σ.c[k] (.inp i) (.inp j))
    (p q : Bool) (fd : σ.c[d].fn = .xorLike p) (fk : σ.c[k].fn = .xorLike q) : False := by
  apply h.separate kl (.gate d) dk (by simp) (xor p q)
  intro x _
  change gv11 σ.c k x = xor (gv11 σ.c d x) (xor p q)
  rw [pd.value h.inst.pre.wf fd,pk.value h.inst.pre.wf fk,Bool.xor_assoc _ p (xor p q),
    ← Bool.xor_assoc p p,Bool.xor_self,Bool.false_xor]

theorem Fork.pairLeaf9 (f : Fork σ m d e a b c) (h : Min11 σ)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (pd : Pair9 (σ.c[d]'f.dl) (.inp i) (.inp j)) (pi : 2 ≤ ports145 σ.c (.inp i))
    (pj : 2 ≤ ports145 σ.c (.inp j)) :
    OutsideReader9 σ i [d,e,u] ∨ OutsideReader9 σ j [d,e,u] := by
  have el := f.swap.dl
  have dl := f.dl
  have ue : u < e := pe.ok h.inst.pre.wf
  have ul := Nat.lt_trans ue el
  have ne := pd.ne (h.operands dl).2
  have du : d ≠ u := by
    intro eq
    subst u
    exact Nat.ne_of_lt f.em (f.sole el pe.read)
  apply Classical.byContradiction
  intro no
  have either9 (l : Nat) (p : 2 ≤ ports145 σ.c (.inp l)) (out : ¬ OutsideReader9 σ l [d,e,u]) :
      w = .inp l ∨ Reads σ.c[u] (.inp l) := by
    obtain ⟨k,hk,nd,r⟩ := second9 h dl p
    have mem : k ∈ [d,e,u] := Classical.byContradiction fun n => out ⟨k,hk,n,r⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem.resolve_left (by simpa using nd) with rfl | rfl
    · left; unfold Pair9 at pe; unfold Reads at r; grind
    · exact .inr r
  have pair (l : Nat) (r : Reads σ.c[u] (.inp l)) :
      ∃ T, Pair9 σ.c[u] (.inp l) T := by
    rcases r with r | r
    · exact ⟨_,.inl ⟨r,rfl⟩⟩
    · exact ⟨_,.inr ⟨r,rfl⟩⟩
  rcases either9 i pi (fun e => no (.inl e)) with ri | ri <;>
    rcases either9 j pj (fun e => no (.inr e)) with rj | rj
  · exact ne (ri.symm.trans rj)
  · subst w
    obtain ⟨T,pt⟩ := pair j rj
    exact f.noReuse9 h pd.swap pe pu ul pt
  · subst w
    obtain ⟨T,pt⟩ := pair i ri
    exact f.noReuse9 h pd pe pu ul pt
  · have p : Pair9 σ.c[u] (.inp i) (.inp j) := by
      unfold Pair9; unfold Reads at ri rj; grind
    obtain ⟨s,fd⟩ := f.first d dl f.dm
    obtain ⟨t,fu⟩ := f.first u ul (Nat.lt_trans ue f.em)
    rcases Nat.lt_or_gt_of_ne du with lt | lt
    · exact earlier9 h lt ul pd p s t fd fu
    · exact earlier9 h lt dl p pd t s fu fd

end C9
