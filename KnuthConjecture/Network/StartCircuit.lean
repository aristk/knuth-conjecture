import KnuthConjecture.Network.Restrictions
import KnuthConjecture.Network.Independent

set_option autoImplicit false

/-! # Charging for the gates that supply the initial signals -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

open KnuthMenu

variable {α : Type} {L : List (α → Bool)} {f : α → Bool}

def Prepared (P : Circuit) (h : Sig) :=
  ∃ w : Wire, wireRefOk P.length w ∧ Same (fun _ => True) (loaded P w) h

theorem Prepared.phase {P : Circuit} {h : Sig} (d : Prepared P h) (p : Bool) :
    Prepared P (fun x => xor p (h x)) := by
  obtain ⟨w,ok,same⟩ := d
  exact ⟨w,ok,same.trans (Same.of_phase (b := p) (by intro x _;simp))⟩

theorem Lower.prepared {n r : Nat} (h : KLower n) {P : Circuit}
    (wfP : WFFrom 0 P) (large : P.length + 1 < knuthK n r)
    (t : Bits → α) (direct : ∀ a ∈ L, Prepared P (a ∘ t))
    (eq : ∀ x, f (t x) = MOD 3 r n x) (chg : Changes f) : Lower f L (knuthK n r - P.length) := by
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  let e := m.row ∘ t
  have sub (x) : D (e x) := m.valid _
  obtain ⟨p,hp⟩ := m.out
  let target (x : Bits) := xor p (s x)
  have he (x) : target (e x) = MOD 3 r n x := by simp [target,e,hp,eq]
  have result : Same D target (wire v o) :=
    (Same.of_phase (b := p) (g := s) (fun _ _ => rfl)).trans ans
  have start (i) (hi : i ∈ U) : Prepared P (wire v i ∘ e) := by
    obtain ⟨q,hq⟩ := m.read i hi
    have d := direct _ (m.perm.mem_iff.mpr (List.mem_map_of_mem hi))
    have same : wire v i ∘ e = fun x => xor q ((m.label i ∘ t) x) := funext fun _ => hq _
    rw [same]
    exact d.phase q
  obtain ⟨H,j,c,ok,res,live,_,le⟩ := ch.trim_live snd result (fun h =>
    m.varies chg ((Same.of_phase (b := p) (f := target) (g := s)
      (fun _ _ => rfl)).symm.fixed h))
  by_cases nil : H = []
  · subst H
    obtain ⟨w,hw,sw⟩ := start j c
    obtain ⟨b,hb⟩ := ((res.pull sub).trans sw.symm).phase
    let g : GateDef := ⟨.xorLike b,w,.const false⟩
    let d := P ++ [g]
    have wf : WFFrom 0 d := WFFrom_append_singleton _ _ _ wfP (by simpa using hw) trivial
    have small := h r d wf (fun x => by
      rw [← he,show target (e x) = _ from hb x trivial]
      rw [(loaded.last P g x).1]
      change xor (xor (loaded P w x) false) b = _
      rw [Bool.xor_false,Bool.xor_comm])
    simp only [d,List.length_append,List.length_cons,List.length_nil] at small
    omega
  obtain ⟨d,wf,len,out⟩ := c.compile live nil ok res sub wfP start
  have low := h r d wf (fun x => (out x).trans (he x))
  rw [len] at low
  omega

#print axioms Lower.prepared

end KnuthNet.Restriction
