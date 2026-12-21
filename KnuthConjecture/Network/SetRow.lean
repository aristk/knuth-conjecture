import KnuthConjecture.Network.StablePorts

set_option autoImplicit false

/-! # Installing a known two-input equation at a pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {D : Domain} {s : Sig}

/-- The inverse minor makes it legal to replace a row by the
    definition of the chosen column in terms of two inputs. -/
theorem PivotRow.install_at (h : PivotRow n q r) (run : Runs D s n) (nd : r.Nodup)
    (hi : i ∈ n.X) (hj : j ∈ n.X)
    (he : Same D (n.port q) (fun v => xor (n.v v i) (n.v v j))) :
    ∃ m, Runs D s m ∧ m.X = n.X ∧ m.v = n.v ∧ m.G = n.G ∧ m.o = n.o ∧ m.U.Perm n.U ∧
      m.price + r.length = n.price + 3 ∧ q ∈ m.Y ∧ n.d q ≤ m.d q ∧ (q ∉ r → n.d q < m.d q) ∧ [q,i,j] ∈ m.R := by
  let k := n.turn q r
  have eq : k.X.erase q = n.X := List.erase_cons_head _ _
  have sub : [i,j] ⊆ k.X.erase q := by rw [eq];simp [hi,hj]
  have holds : Fixed D (fun v => parityOver [q,i,j] (k.v v)) := by
    change Fixed D (fun v => xor (n.v v q) (xor (n.v v i) (xor (n.v v j) false)))
    simp only [Bool.xor_false]
    exact he
  let m := {k with X := k.X.erase q,Y := q::k.Y,R := [q,i,j]::k.R}
  have hm : Runs D s m :=
    (h.run run).equation (t := q) List.mem_cons_self sub (by simp) holds
  have pm : m.U.Perm n.U := by
    change (k.X.erase q ++ (q :: (n.Y.erase q))).Perm (n.X ++ n.Y)
    rw [eq]
    exact (List.perm_cons_erase h.aux).symm.append_left _
  refine ⟨m,hm,eq,rfl,rfl,rfl,pm,?_,List.mem_cons_self,?_,?_,List.mem_cons_self⟩
  · have price := h.price run
    have p := hm.price
    have t : k.price + 2 * k.R.length = k.X.length + k.R.flatten.length + k.G.length := (h.run run).price
    change m.price + 2 * ([q,i,j]::k.R).length =
        (k.X.erase q).length + ([q,i,j]::k.R).flatten.length + k.G.length at p
    have len : k.X.length = n.X.length + 1 := rfl
    simp only [eq,List.length_cons,List.length_nil,List.flatten_cons,List.length_append] at p
    change k.price + r.length = n.price + 3 at price
    omega
  all_goals
    have hq : q ∈ n.U := List.mem_append_right _ h.aux
    rw [h.count hq,m.degree (pm.mem_iff.mpr hq),k.degree (h.names.mem_iff.mp hq)]
    simp only [show m.R = [q,i,j] :: k.R from rfl,show m.G = k.G from rfl,show m.o = k.o from rfl,
      List.flatten_cons,List.count_append,List.count_cons_self]
  · have en : r.count q ≤ 1 := by rw [(nd).count];split <;> decide
    omega
  intro hn
  have := List.count_eq_zero.mpr hn
  omega

theorem PivotRow.install (h : PivotRow n q r) (run : Runs D s n) (hb : Basic n)
    (hi : i ∈ n.X) (hj : j ∈ n.X)
    (he : Same D (n.port q) (fun v => xor (n.v v i) (n.v v j))) :
    ∃ m, Runs D s m ∧ m.X = n.X ∧ m.v = n.v ∧ m.G = n.G ∧ m.o = n.o ∧ m.U.Perm n.U ∧
      m.price ≤ n.price ∧ q ∈ m.Y ∧ n.d q ≤ m.d q ∧ (q ∉ r → n.d q < m.d q) ∧ [q,i,j] ∈ m.R := by
  obtain ⟨m,hm,hx,hv,hg,ho,hp,hc,rest⟩ :=
    h.install_at run (hb.normal.distinct _ h.row) hi hj he
  exact ⟨_,hm,hx,hv,hg,ho,hp,by have := hb.normal.wide _ h.row; omega,rest⟩

theorem MainCase.redesign (h : MainCase σ n a) (run : Runs σ.Dom (target σ) k)
    (hx : k.X = n.X) (hv : k.v = n.v) (hg : k.G = n.G) (he : k.o = n.o) (hp : k.price ≤ n.price) :
    ∃ m, MainCase σ m a ∧ m.v = n.v ∧ RowGlue k m := by
  have nc := nonconstant h.inst (by have := h.big; omega)
  have ho : Opt σ.Dom (target σ) (Input σ) k :=
    ⟨run,h.opt.src.inherit hv (fun _ e => hx ▸ e),fun t ht hs => Nat.le_trans hp (h.opt.low _ ht hs)⟩
  obtain ⟨m,hm,hb,pm,mv,_,gl⟩ := ho.tidy_track nc run.holds
  have val := mv.trans hv
  have inputs := gl.inputs.trans hx
  have read : Reads σ m a := by
    intro t ht
    rw [Net.port,val]
    exact h.reads _ (inputs ▸ ht)
  have eq : Equality σ m a :=
    ⟨h.inst,h.large,by rw [pm,Nat.le_antisymm hp (h.opt.low _ run ho.src)]; exact h.price,hm,hb,
      read,h.lowerIH,h.rankIH⟩
  exact ⟨m,h.matrix eq inputs val (gl.gates.trans hg) (gl.out.trans he),val,gl⟩

end KnuthNet
