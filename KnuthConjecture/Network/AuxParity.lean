import KnuthConjecture.Network.AfterAux
import KnuthConjecture.Network.CycleSignals

set_option autoImplicit false

/-! # Four signs and the parity of all five as inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch

/-- An ordinary program may lose gates or ports after a restriction.
    Minimize just the gate list before invoking the finite search. -/
theorem Chain.active_subset {D : Domain} {s : Sig} {U : List Nat} {G : Program}
    {v : Values} {o : Nat} (hc : Chain U G o)
    (hs : Sound D v G) (hr : Same D s (wire v o)) (ht : ¬Fixed D s)
    (hn : U.Nodup) :
    ∃ V H r, Active D s V H v r ∧ V.Sublist U ∧ H.length ≤ G.length := by
  let P (H : Program) := ∃ r, Chain U H r ∧ Sound D v H ∧ Same D s (wire v r)
  have ex : P G := ⟨o,hc,hs,hr⟩
  obtain ⟨H,⟨r,hc',hs',hr'⟩,hm⟩ := minimize P List.length G ex
  have hl : Live H r := by
    apply Classical.byContradiction
    intro he
    obtain ⟨J,hj,he',hc''⟩ := hc'.dead he
    have := hm J ⟨_,hc'',fun _ h => hs' _ (hj.subset h),hr'⟩
    omega
  have hd (g) (hg : g ∈ H) (he : g.a = g.b) : False := by
    obtain ⟨J,u,hj,hs'',hr'',hlt⟩ := hc'.no_duplicate hs'
      (fun hf => ht (hr'.fixed hf)) hg (by rw [he]; exact Same.refl _ _)
    exact Nat.not_lt_of_ge (hm J ⟨_,hj,hs'',hr'.trans hr''⟩) hlt
  let V := U.filter (refs H r).contains
  have act : Active D s V H v r := by
    refine ⟨hc'.narrow List.filter_sublist ?_,hs',hr',hl,
      fun i hi => List.contains_iff_mem.mp (List.mem_filter.mp hi).2,hn.filter _,hd⟩
    exact fun i hi => List.mem_filter.mpr ⟨(mem_ports.mp hi).2,
      List.contains_iff_mem.mpr (mem_ports.mp hi).1⟩
  exact ⟨_,_,_,act,List.filter_sublist,hm G ex⟩

theorem Chain.pool {D : Domain} {s : Sig} {U L : List Nat} {G : Program}
    {v : Values} {o t d : Nat} {e : Samples D s t} (hc : Chain U G o)
    (hs : Sound D v G) (hr : Same D s (wire v o)) (ht : ¬Fixed D s)
    (hn : U.Nodup) (hg : G.length ≤ d)
    (h : ∀ q ∈ U, ∃ y ∈ L, Shows e (wire v q) y) :
    anyChoice (allows t d) (d+1) L [] = true := by
  obtain ⟨_,_,_,act,sub,le⟩ := hc.active_subset hs hr ht hn
  exact act.pool (Nat.le_trans le hg) (fun _ hi => h _ (sub.subset hi))

namespace Narrow

def parityPool := codeXor Seven.five :: Seven.five.tail

set_option maxHeartbeats 6000000 in
theorem pool_check (c : Bool) : anyChoice (allows (goal c Seven.five) 5) 6 parityPool [] = false := by
  cases c <;> decide +kernel

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q u : Nat}

theorem no_parity (h : Narrow σ τ n a) (hq : q ∈ n.X)
    (hd : τ.Fp.length = 5) (hg : n.G.length ≤ 5)
    (hp : τ.Re.Perm (u :: (n.X.erase q).map a))
    (he : ∀ z, Shift τ z → z (a q) = parityOver τ.Re z) : False := by
  let B := (n.X.erase q).map a
  have ht (i) (hi : i ∈ n.X.erase q) : a i ∈ B := List.mem_map.mpr ⟨_,hi,rfl⟩
  have hm (i) (hi : i ∈ n.X.erase q) : a i ∈ τ.Re :=
    hp.mem_iff.mpr (List.mem_cons_of_mem _ (ht i hi))
  have hl : B.length = 4 := by
    have := h.size
    simp only [B,List.length_map,List.length_erase_of_mem hq]
    omega
  have free : FreeOn τ (u :: B) := by
    apply freeOn_of_ann _ (by simp [hd,hl])
    intro v hv hz
    let z := spanShift (chartDirs τ.Fp τ.dir) v
    have hs : Shift τ z := ⟨v, by funext i; simp [z]⟩
    have zero (i) (hi : i ∈ τ.Re) : z i = false :=
      (spanShift_chart37 _ _ _ _).trans (hz _ (List.mem_map.mpr ⟨i,hp.mem_iff.mp hi,rfl⟩))
    apply h.span v hv
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    rw [← spanShift_chart37]
    by_cases e : i = q
    · subst i; exact (he z hs).trans (par_zero zero)
    exact zero _ (hm _ ((List.mem_erase_of_ne e).mpr hi))
  obtain ⟨f,hf⟩ := Six.label_list (V := Seven.five) (hp.nodup_iff.mp h.fit.inst.pre.Renodup)
    (show (u :: B).length = Seven.five.length by rw [List.length_cons,hl]; rfl)
  obtain ⟨b,c,hc⟩ := orientation τ
  have hp' : Seven.five.Perm (τ.Re.map f) := hf ▸ (hp.symm.map f)
  obtain ⟨e,hs⟩ := hc.table h.fit.inst f hp' (by
    intro i _
    obtain ⟨x,hx,hx'⟩ := free.oriented b (fun j => (f j).testBit i)
    exact ⟨x,hx,fun _ hj => hx' _ (hp.mem_iff.mp hj)⟩)
  have tail : B.map f = Seven.five.tail := congrArg List.tail hf
  let v : Values := fun x => x
  have hv : Displays e v (u :: B) f := fun j hj => hs j (hp.mem_iff.mpr hj)
  have aux : Shows e (n.port q) (codeXor Seven.five) := by
    have hh := hv.parity
    rw [hf] at hh
    apply hh.same
    apply (h.reads _ hq).2.trans
    apply Same.of_diff
    intro x hx y hy
    change xor (x (a q)) (y (a q)) = xor (parityOver (u :: B) x) (parityOver (u :: B) y)
    rw [← parityOver_xor]
    exact (he _ (difference_direction hx hy)).trans (par_perm hp _)
  apply Bool.false_ne_true
  rw [← pool_check c]
  apply h.chain.pool (e := e) h.fit.run.sound h.fit.run.result
    (varies_large h.fit.inst (by have := h.large; omega)) h.fit.run.lin.inputs hg
  intro i hi
  by_cases h' : i = q
  · subst i; exact ⟨_,List.mem_cons_self,aux⟩
  have hi' := (List.mem_erase_of_ne h').mpr hi
  exact ⟨f (a i),List.mem_cons_of_mem _ (tail ▸ List.mem_map.mpr ⟨_,ht _ hi',rfl⟩),
    (hs _ (hm _ hi')).same (h.reads _ hi).2⟩

#print axioms no_parity

#print axioms pool_check

end Narrow
end KnuthNet
