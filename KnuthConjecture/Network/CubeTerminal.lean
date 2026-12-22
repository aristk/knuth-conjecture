import KnuthConjecture.Network.CubeMasks
import KnuthConjecture.Network.CubeSignsSmall

set_option autoImplicit false

/-! # The output AND on four independent signs

Take a nonzero even translation fixing the two operands of the
earlier AND. The two inputs of the final AND then have constant
differences. An even translation takes some point on the enabling
side of the output to another such point. Hence both differences
are zero.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Nat → Sig} {z : Bits}
  {g : Box} {G : Program} {X : List Nat} {o : Nat}

theorem Chain.before_last (hc : Chain X (G ++ [g]) o) : Chain X G g.a ∧ Chain X G g.b := by
  induction G generalizing X with
  | nil => exact ⟨hc.1,hc.2.1⟩
  | cons u G ih =>
    obtain ⟨l,r⟩ := ih hc.2.2.2
    exact ⟨⟨hc.1,hc.2.1,hc.2.2.1,l⟩,⟨hc.1,hc.2.1,hc.2.2.1,r⟩⟩

theorem Masks.output (m : Masks n a b) (hi : Inst37 σ) (ha : Reads σ n a)
    (hd : σ.Re.length = σ.Fp.length) (hb : Balanced σ) (len : σ.Fp.length = 4)
    (run : Runs σ.Dom (target σ) n) (eq : n.G = G ++ [g]) (out : g.dst = n.o)
    (hand : g.conj = true) (hz : Shift σ z) (even : parityOver σ.Re z = false)
    (fixed : ∀ h ∈ G, h.conj = true → b h.a z = false ∧ b h.b z = false) :
    b g.a z = false ∧ b g.b z = false := by
  have sub : G ⊆ n.G := fun _ h => eq.symm ▸ List.mem_append_left _ h
  have hc := run.sound g (by rw [eq];simp)
  rw [Box.ok, Op, ite_eq_left hand,out] at hc
  obtain ⟨p,q,f⟩ := hc
  obtain ⟨c,phase⟩ := (f.symm.trans run.result.symm).phase
  obtain ⟨x,hx,h1,h2⟩ := even_overlap hi hd hb (by omega) (by omega) even (!c)
  have hy := dom_translate hx hz
  obtain ⟨l,r⟩ := (show Chain n.X (G ++ [g]) n.o from eq ▸ m.chain).before_last
  have diff (i) (ch : Chain n.X G i) : xor (n.v x i) (n.v (xorDir x z) i) = b i z :=
    ch.diff (v := n.v) (fun u hu => run.sound u (sub hu)) hx hy (fun j => b j z)
      (fun j hj => by rw [m.input j hj]; exact ha.delta hz hx j hj)
      (fun t ht => m.gate (sub ht) (fixed _ ht))
  have same (x) (hx : σ.Dom x) (yes : target σ x = !c) :
      xor p (n.v x g.a) = true ∧ xor q (n.v x g.b) = true := by
    simpa [yes,wire] using phase _ hx
  obtain ⟨lx,rx⟩ := same _ hx h1
  obtain ⟨ly,ry⟩ := same _ hy h2
  rw [← diff _ l,← diff _ r]
  simp [show n.v x g.a = n.v (xorDir x z) g.a from by simpa using lx.trans ly.symm,
    show n.v x g.b = n.v (xorDir x z) g.b from by simpa using rx.trans ry.symm]

theorem cube_ordinary (hi : Inst37 σ) (ha : Reads σ n a)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (basic : Basic n)
    (hd : σ.Re.length = σ.Fp.length) (hb : Balanced σ) (hy : n.Y = [])
    (lo : 3 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 4) (fee : (n.price : Int) + 6 ≤ phi11 σ) :
    LA n := by
  suffices hs : Symmetry σ n a from
    ((hs.classify ho.run ha hi (by omega)).resolve_left (cube_no_anti hi hd hb lo)).2
  apply Classical.byContradiction
  intro rigid
  obtain ⟨b, m⟩ := ho.run.masks hy a
  have no := fun i h => cube_no_and hi ha ho basic hd hb hy lo up fee (q := i) h
  have len : n.G.length + 6 ≤ 3 * σ.Fp.length := by
    have := (ho.fit (inst11_of_inst37 hi)).two_inputs hi
      (by rw [phi11,hi.noAux,hd]; omega)
    have := (ha.span ho.run hi (by omega) (.inl (by omega))).length
    rw [phi11,hi.noAux,hd] at fee
    unfold Net.price Net.gates at *
    omega
  obtain ⟨he,G,g,h,eq,out,last,one⟩ := m.terminal hi rigid no ho.run basic.live lo up len
  obtain ⟨z,hz,ne,zero⟩ := short_kernel hi
    (L := [parityOver σ.Re, b h.a,b h.b]) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl | rfl | rfl)
      · exact parityOver_boolLinear _
      · exact m.linear _
      exact m.linear _) (by simp [he])
  have fixed (k) (hk : k ∈ G) (hc : k.conj = true) : b k.a z = false ∧ b k.b z = false := by
    have eu : k ∈ G.filter Box.conj := List.mem_filter.mpr ⟨hk,hc⟩
    rw [one,List.mem_singleton] at eu
    rw [eu]
    exact ⟨zero _ (by simp),zero _ (by simp)⟩
  apply rigid
  apply m.symmetry hz ne
  intro k hk hc
  rw [eq,List.mem_append,List.mem_singleton] at hk
  rcases hk with hk | rfl
  · exact fixed _ hk hc
  exact m.output hi ha hd hb he ho.run eq out last hz (zero _ List.mem_cons_self) fixed

#print axioms cube_ordinary

end KnuthNet
