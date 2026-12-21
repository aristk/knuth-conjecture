import KnuthConjecture.Network.FreeReachDrop

set_option autoImplicit false

/-! # Lifting the ordinary three-gate saving back to a network -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


theorem Runs.free_reach_port (h : Runs D s n) (hl : Live n.G n.o) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hd : n.d q = 2) (hr : q ∉ n.R.flatten)
    (linear : ∀ g ∈ n.G, g.reads q → g.conj = false)
    (hf : FreeAt D s n.v (n.X.erase q) q) (hit : ReachesAnd D n.v n.X n.G q) :
    Drops D s n q 3 := by
  let X := n.X.erase q
  let V := X ++ n.Y
  have hp : n.U.Perm (q :: V) := (List.perm_cons_erase hq).append_right n.Y
  have hn := List.nodup_cons.mp (hp.nodup_iff.mp h.lin.names)
  have hv (i) : i ∈ V ↔ i ∈ n.U ∧ i ≠ q := by
    by_cases e : i = q <;> simp [hp.mem_iff,e,hn.1]
  have sub (i) (hi : i ∈ n.R.flatten) :=
    (hv i).mpr ⟨h.lin.rows _ hi,fun e => hr (e ▸ hi)⟩
  have lin : Lin X n.Y n.R [] := ⟨hn.2,sub,by simp,h.lin.square⟩
  have free : FreeAt D (wire n.v n.o) n.v V q := by
    intro x hx
    obtain ⟨y,hy,he,hh,hq⟩ := hf x hx
    exact ⟨y,hy,h.result.symm.agree hx hy he,lin.unique hh
      (fun r hr => (h.holds _ hr).eq hx hy),hq⟩
  have reach : ReachesAnd D n.v n.U n.G q := by
    obtain ⟨x,y,hx,hy,eq,hit⟩ := hit
    exact ⟨x,y,hx,hy,h.other_wires hq hr hx hy eq,hit⟩
  rw [n.degree (List.mem_append_left _ hq),List.count_eq_zero.mpr hr,Nat.zero_add] at hd
  obtain ⟨E,H,r,w,he,rep,keep,hc,hs,hh,hlen⟩ := h.chain.two_xors h.sound hl
    (fun e => ho (h.result.fixed e)) (List.mem_append_left _ hq) hv free hd linear reach
  let t := {n with X := X,G := H,o := r,v := w}
  have run : Runs E s t := ⟨lin.program_ports _ _,(h.holds.restrict he).congr
    (fun i hi => by rw [keep _ (sub i hi)];exact Same.refl _ _),h.wide,hc,hs,
    (h.result.restrict he).trans hh⟩
  have eq (i) (hi : i ∈ X) := keep _ (List.mem_append_left _ hi)
  have hx : Represents D E s w X := by
    intro x hx
    obtain ⟨y,hy,es,hv⟩ := rep x hx
    refine ⟨y,hy,h.result.agree hx (he _ hy) es,?_⟩
    intro i hi
    change wire w i x = wire w i y
    rw [eq _ hi];exact hv _ (List.mem_append_left _ hi)
  obtain ⟨m,hm,hmx,hmv,hg⟩ := hx.lift run rfl rfl
  refine ⟨m,hm,hmx,fun i hi x hx => (hmv _ hi _ hx).trans
    (congrFun (eq i (hmx ▸ hi)) x),?_⟩
  simp only [Net.gates,t] at hg ⊢
  omega

end KnuthNet
