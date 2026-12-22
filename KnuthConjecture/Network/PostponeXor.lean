import KnuthConjecture.Network.NarrowPartner

set_option autoImplicit false

/-! # Moving a private XOR up to its unique reader -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


def waitCost (q : Nat) : Program → Nat
  | [] => 0
  | g :: G => waitCost q G + (if g.a = q then G.length + 1 else 0) +
      (if g.b = q then G.length + 1 else 0)

def sees (G : Program) (v : Values) (x y : Bits) : Prop :=
  ∃ A ∈ G, A.conj = true ∧ ∃ e, A.reads e ∧ v x e ≠ v y e

structure Later (D : Domain) (v w : Values) (U : List Nat) (G H : Program)
    (o q c : Nat) : Prop where
  chain : Chain U H o
  sound : Sound D w H
  unchanged : ∀ i, i ≠ c → wire w i = wire v i
  size : H.length = G.length
  names : (ids H).Perm (ids G)
  uses : (refs H o).Perm (refs G o)
  gates : H.filter Box.conj = G.filter Box.conj
  earlier : waitCost q H < waitCost q G

theorem Box.reads.operand_perm (hq : g.reads q) (hi : g.reads i) (ne : q ≠ i) :
    [g.a,g.b].Perm [q,i] := by
  rcases Box.inputs hq hi ne with ⟨eq,ei⟩ | ⟨eq,ei⟩ <;> rw [eq,ei]
  exact .swap _ _ _

theorem Chain.adjacent_xor (h : Chain U (g :: A :: G) o) (hs : Sound D v (g :: A :: G))
    (hg : g.conj = false) (hq : g.reads q) (hi : g.reads i) (ne : q ≠ i)
    (ha : A.conj = false) (hc : A.reads g.dst) (hj : A.reads j) (nj : g.dst ≠ j)
    (jq : j ≠ q) (off : g.dst ∉ refs G o) :
    ∃ H w, Later D v w U (g :: A :: G) H o q g.dst := by
  have t := h.2.2.2
  have tail := t.2.2.2
  have adj : A.dst ≠ g.dst := fun e => t.2.2.1 (List.mem_cons.mpr (.inl e))
  have jq' := (List.mem_cons.mp (hj.mem t.1 t.2.1)).resolve_left nj.symm
  have iq := hi.mem h.1 h.2.1
  have qq := hq.mem h.1 h.2.1
  have nc (l) (hl : l ∈ U) : l ≠ g.dst := fun e => h.2.2.1 (e ▸ hl)
  let B : Box := ⟨g.dst,i,j,false⟩
  let C : Box := ⟨A.dst,q,g.dst,false⟩
  let w : Values := fun x u => if u = g.dst then xor (v x i) (v x j) else v x u
  have eq (u) (nu : u ≠ g.dst) : wire w u = wire v u :=
    funext fun _ => ite_eq_right nu
  have hC : C.ok D w := by
    change Same D (wire w A.dst) (fun x => xor (w x q) (w x g.dst))
    have step := (Box.xor_same hs.tail.head ha hc hj nj).trans
      ((Box.xor_same hs.head hg hq hi ne).xor (Same.refl D (wire v j)))
    rw [eq _ adj]
    exact step.trans (Same.of_eq (fun x _ => by simp [w,nc _ qq,wire]))
  have hB : B.ok D w := by
    change Same D (wire w g.dst) (fun x => xor (w x i) (w x j))
    exact Same.of_eq (fun x _ => by simp [w,wire,nc _ iq,nj.symm])
  refine ⟨B::C::G,w,⟨iq,jq',h.2.2.1,List.mem_cons_of_mem _ qq,List.mem_cons_self,t.2.2.1,
      tail⟩,?_,eq,rfl,.refl _,?_,by simp [B,C,ha,hg],?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hB
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hC
    have hu (e) (hr : l.reads e) : e ≠ g.dst := fun he => off (he ▸ hr.refs hl o)
    have nd : l.dst ≠ g.dst := fun e => tail.sep (List.mem_cons_of_mem _ List.mem_cons_self)
      (mem_ids.mpr ⟨_,hl,e⟩)
    exact (hs.tail.tail _ hl).change (fun _ _ => ite_eq_right (hu _ (.inl rfl)))
      (fun _ _ => ite_eq_right (hu _ (.inr rfl))) (fun _ _ => ite_eq_right nd)
  · have gp := hq.operand_perm hi ne
    have ap := hc.operand_perm hj nj
    refine List.Perm.trans ?_ ((gp.append (ap.append_right (refs G o))).symm)
    change (i::j::q::g.dst::refs G o).Perm (q::i::g.dst::j::refs G o)
    exact (List.Perm.swap _ _ _).cons _ |>.trans
      ((List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).cons _))
  have nq := (nc _ qq).symm
  rcases Box.inputs hq hi ne with ⟨u,l⟩ | ⟨u,l⟩ <;>
    rcases Box.inputs hc hj nj with ⟨e,c⟩ | ⟨e,c⟩ <;>
    simp only [waitCost,B,C,u,l,e,c,List.length_cons,ne.symm,nq,jq,ite_false,ite_true] <;> omega

end KnuthNet
