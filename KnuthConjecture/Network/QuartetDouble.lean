import KnuthConjecture.Network.QuartetGuard

set_option autoImplicit false

/-! # On equal controls the earlier data gate passes its primary -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {i j o : Nat}
    {g : Box} {G : Program} {c : Bool}
variable {t : Box} {k : Nat}

theorem diagonal (u x y z) : neg false (u,u,x,y,z) = xor u (major x y z) := by
  rw [formula]
  cases u <;> simp [test,agree3]

theorem switch (u x z) : neg false (u,u,x,!z,z) = xor u x := by
  rw [diagonal]
  cases z <;> simp [major]

theorem raw (m : Model D s v U (neg false) quint) (hi : i ∈ U) (ei : m.label i = F)
    (u y z x x') (l) (hl : l ∈ U) (ne : l ≠ i) :
    v (m.row (u,u,x,y,z)) l = v (m.row (u,u,x',y,z)) l := by
  obtain ⟨p,hp⟩ := m.read l hl
  rw [hp,hp]
  have no : m.label l ≠ F := fun e => ne (m.injective distinct hl hi (e.trans ei.symm))
  have mem : m.label l ∈ [Q,V,F,H,J] := m.perm.mem_iff.mpr (List.mem_map_of_mem hl)
  simp only [List.mem_cons,List.not_mem_nil,or_false,no,false_or] at mem
  rcases mem with e|e|e|e <;> rw [e] <;> rfl

theorem passes (m : Model D s v U (neg false) quint) (h : Active D s U G v o)
    (hi : i ∈ U) (ei : m.label i = F) (hg : g ∈ G) (ri : g.reads i)
    (one : (refs G o).count i = 1) (u z) :
    v (m.row (u,u,false,!z,z)) g.dst ≠ v (m.row (u,u,true,!z,z)) g.dst := by
  have sole := sole_of_count hg ri one
  refine sole.change sole h.chain h.sound (m.valid _) (m.valid _) ?_ ?_
  · intro l hl neq
    exact .inl (Classical.byContradiction fun ne => neq (raw m hi ei _ _ _ _ _ l hl ne))
  intro e
  have eq := h.result.agree (m.valid _) (m.valid _) e
  obtain ⟨p,hp⟩ := m.out
  simp [hp,switch] at eq

theorem open_gate (m : Model D s v U (neg false) quint) (h : Active D s U G v o)
    (hi : i ∈ U) (hj : j ∈ U) (ei : m.label i = F) (ej : m.label j = H)
    (hg : g ∈ G) (ri : g.reads i) (rj : t.reads j)
    (ci : (refs G o).count i = 1) (cj : (refs G o).count j = 1)
    (early : Before G g t) (rk : g.reads k) (ki : k ≠ i) (kj : k ≠ j)
    {b : Bool} (off : Fixed (fun x => D x ∧ v x k = b) (wire v g.dst)) (u x y z) :
    v (m.row (u,u,x,y,z)) k = !b := by
  have eq (x') : v (m.row (u,u,x,y,z)) k = v (m.row (u,u,x',!z,z)) k := by
    refine h.chain.before_two h.sound (m.valid _) (m.valid _) ?_ early ri rj ci cj rk ki kj
    intro l hl li lj
    obtain ⟨p,hp⟩ := m.read _ hl
    have nf : m.label l ≠ F := fun e => li (m.injective distinct hl hi (e.trans ei.symm))
    have nh : m.label l ≠ H := fun e => lj (m.injective distinct hl hj (e.trans ej.symm))
    have mem : m.label l ∈ [Q,V,F,H,J] := m.perm.mem_iff.mpr (List.mem_map_of_mem hl)
    simp only [List.mem_cons,List.not_mem_nil,or_false,nf,nh,false_or] at mem
    rw [hp,hp]
    rcases mem with e|e|e <;> rw [e] <;> rfl
  apply Bool.eq_not_of_ne
  intro e
  exact passes m h hi ei hg ri ci u z (off.eq ⟨m.valid _,(eq _).symm.trans e⟩
    ⟨m.valid _,(eq _).symm.trans e⟩)

theorem private_factor {n : Net} {A : Sig → Prop} (opt : Opt D s A n)
    (m : Model D s n.v n.X (neg false) quint) (h : Active D s n.X n.G n.v n.o)
    (hg : g ∈ n.G) (rk : g.reads k) (ik : k ∈ ids n.G)
    {b : Bool} (onGate : ∀ u x y z, n.v (m.row (u,u,x,y,z)) k = b) :
    (refs n.G n.o).count k ≤ 1 := by
  obtain ⟨p,hp⟩ := m.out
  let f : Sig := fun x => xor p (s x)
  have he (t) : f (m.row t) = neg false t := by simp [f,hp]
  have ok : Same D f s := Same.of_phase (b := p) (fun _ _ => rfl)
  apply (opt.same_out ok).factor_once ik (b := b)
  · intro x hx yes
    obtain ⟨⟨u,v,x',y,z⟩,eq⟩ := m.fill x
    have e := (ok.trans h.result).agree hx (m.valid _) (h.chain.agree h.sound hx (m.valid _) eq)
    rw [yes,he,formula] at e
    have same : u = v := by
      have hh := Bool.and_eq_true_iff.mp e.symm
      simpa using hh.1
    subst v
    obtain ⟨L,R,rfl'⟩ := List.append_of_mem hg
    have ch := h.chain
    have snd := h.sound
    rw [rfl'] at ch snd
    have pre := Control.initial ch (Control.incoming ch rk)
    exact (pre.agree (fun _ hm => snd _ (List.mem_append_left _ hm)) hx
      (m.valid _) eq).trans (onGate _ _ _ _)
  intro fixed
  have ne := fixed.eq ⟨m.valid _,onGate false false true false⟩
    ⟨m.valid _,onGate false true true false⟩
  rw [he,he] at ne
  contradiction

#print axioms private_factor

end KnuthNet.Restriction.Block
