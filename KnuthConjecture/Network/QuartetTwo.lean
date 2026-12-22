import KnuthConjecture.Network.QuartetSlice

set_option autoImplicit false

/-! # At most one data input can be read by an AND -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

open TableSearch Restriction.Block

variable {σ : State145} {n : Net} {a : Nat → Nat} {i j : Nat} {g t : Box} {G : Program}
    {p : Bool} (h : Ordinary σ n a)
include h

theorem Ordinary.two_data (ha : AndPorts n)
    (m : Model σ.Dom (target σ) n.v n.X (Block.neg false) quint)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (ei : m.label i ∈ data) (ej : m.label j ∈ data)
    (ne : i ≠ j) (hg : g ∈ n.G) (hand : g.conj = true) (ri : g.reads i)
    (ht : t ∈ n.G) (tand : t.conj = true) (rj : t.reads j)
    (early : Before n.G g t) : 8 ≤ n.G.length := by
  obtain ⟨r,fi,hj'⟩ := (symm true false).choose m ei ej (fun e => ne (m.injective distinct hi hj e))
  obtain ⟨ci,k,hk,rk,ik⟩ := h.direct ha hi hg hand ri
  have kj : k ≠ j := fun e => h.run.chain.sep hj (e ▸ hk)
  have cj := (h.direct ha hj ht tand rj).1
  obtain ⟨d,b,c,phase⟩ := Box.and_phases (h.run.sound _ hg) hand ri rk ik
  have off : Fixed (fun x => σ.Dom x ∧ n.v x k = b) (wire n.v g.dst) := by
    refine ⟨c,fun x hx => ?_⟩
    rw [wire,phase x hx.1,hx.2]
    simp
  have pass := open_gate r h.run.toActive hi hj fi hj' hg ri rj ci cj early rk ik.symm kj off
  have lone := private_factor h.opt r h.run.toActive hg rk hk pass
  obtain ⟨p,hp⟩ := r.read _ hi
  let e := gated (xor p d)
  let E : Domain := fun x => ∃ y, x = r.row (e y)
  have sub (x) (hx : E x) : σ.Dom x := by obtain ⟨_,rfl⟩ := hx;exact r.valid _
  have same : Same E (wire n.v g.dst) (wire n.v i) := by
    apply Same.of_phase (b := xor c d)
    rintro _ ⟨⟨u,v,x,y,z⟩,rfl⟩
    rw [wire,wire,phase _ (r.valid _),Bool.xor_assoc]
    by_cases eq : u = v
    · subst v
      have val : e (u,u,x,y,z) = (u,u,x,y,z) := by
        simp [e,gated,Q,Block.V,F,Block.H,J,W,A,B,C,X,Y,Z]
      rw [val,pass]
      simp
    rw [hp,fi]
    have val : F (e (u,v,x,y,z)) = xor p d := by
      change (if u = v then x else xor p d) = _
      rw [ite_eq_right eq]
    simp [val]
  obtain ⟨H,o,ch,snd,res,len⟩ := h.run.chain.pass_lone (h.run.sound.restrict sub) hg
    hi same hk rk lone
  have subm : Model E (target σ) n.v n.X (Block.neg false ∘ e) (pull e quint) := by
    refine ⟨r.row ∘ e,fun x => ⟨x,rfl⟩,fun i => r.label i ∘ e,?_,?_,?_⟩
    · have pm : quint.Perm (n.X.map r.label) := r.perm
      simpa only [pull,List.map_map,Function.comp_def] using pm.map (fun a => a ∘ e)
    · intro l hl
      obtain ⟨f,ef⟩ := r.read _ hl
      exact ⟨f,fun _ => ef _⟩
    obtain ⟨f,ef⟩ := r.out
    exact ⟨f,fun _ => ef _⟩
  have := (gated_cost _).cost ch snd ((h.run.result.restrict sub).trans res) h.run.nd subm
  omega

#print axioms Ordinary.two_data

end KnuthNet.Six
