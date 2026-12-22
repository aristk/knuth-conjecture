import KnuthConjecture.Network.SingleContact
import KnuthConjecture.Network.FreeColumn

set_option autoImplicit false

/-! # A private linear input meeting an equal or complementary primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {n : Net} {q i : Nat} {s : Sig} {D : Domain}

private theorem cancel_row (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hi : i ∈ n.X) (ne : q ≠ i) (hd : n.d q = 1)
    (hs : Same D (n.port q) (n.port i)) {r : Row}
    (hr : r ∈ n.R) (len : r.length = 3) (qr : q ∈ r) (ir : i ∈ r) :
    ∃ k, Runs D s k ∧ k.X = n.X.erase q ∧ k.v = n.v ∧ k.price + 3 ≤ n.price := by
  let S := n.R.erase r
  have hp : n.R.Perm (r :: S) := List.perm_cons_erase hr
  obtain ⟨b,by',br,run,degree,_⟩ := h.promote hb.normal.distinct hq hd hp qr
  let m := {n with X := b :: n.X.erase q,Y := n.Y.erase b,R := S}
  change Runs D s m at run
  change n.d b = m.d b + 1 at degree
  have bn := h.lin.out by'
  have nd : [b,q,i].Nodup := by simp [ne,show b ≠ q from fun e => bn (e.symm ▸ hq),
    show b ≠ i from fun e => bn (e.symm ▸ hi)]
  have he : [b,q,i].Perm r := perm_of_nodup_subset145 _ _ nd
    (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> assumption) (by rw [len]; exact Nat.le_refl _)
  have fixed : Fixed D (m.port b) := by
    apply Fixed.of_eq
    intro x hx y hy
    have hh := h.holds.diff hx hy hr
    rw [← par_perm he] at hh
    have e : xorDir (n.v x) (n.v y) q = xorDir (n.v x) (n.v y) i := hs.diff hx hy
    apply bxor_false145
    change xorDir (n.v x) (n.v y) b = false
    simpa only [parityOver,List.foldr_cons,List.foldr_nil,e,Bool.xor_false,Bool.xor_self] using hh
  have sub (u) (hu : u ∈ m.R) : u ∈ n.R := hp.mem_iff.mpr (List.mem_cons_of_mem _ hu)
  obtain ⟨k,f,hk⟩ := run.trace_inputs hb.live ho (M := [b]) (by simp [m]) (by simp) (by simpa)
    (fun _ hu => (single_width hb b _ (sub _ hu)).1)
  have hx : k.X = n.X.erase q := by
    rw [hk.inputs]
    change omitNames [b] (b :: n.X.erase q) = _
    simp only [omitNames,List.filter_cons,show [b].contains b = true by simp,Bool.not_true,
      Bool.false_eq_true,ite_false]
    apply List.filter_eq_self.mpr
    intro i hi
    ·
      have hh : i ≠ b := fun e => bn (e ▸ List.mem_of_mem_erase hi)
      simp [hh]
  refine ⟨k,hk.run,hx,hk.val,?_⟩
  have hg : m.gates + 2 * S.length = S.flatten.length + n.G.length := run.gates
  have hg' := h.gates
  rw [hp.flatten.length_eq,hp.length_eq,List.flatten_cons,List.length_append,len,List.length_cons] at hg'
  have price := hk.price
  have : 2 ≤ n.d b := hb.normal.paid b by'
  have := List.length_pos_of_mem hq
  have equal : m.X.length = n.X.length := by simp [m,List.length_erase_of_mem hq]; omega
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
    List.length_nil,Net.price,equal] at price ⊢
  omega

theorem Contact.save (c : Contact n q i) (h : Runs D s n) (hb : Basic n) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hi : i ∈ n.X) (ne : q ≠ i) (hd : n.d q = 1)
    (hs : Same D (n.port q) (n.port i))
    (lin : ∀ g ∈ n.G, g.reads q → g.reads i → g.conj = false) :
    ∃ k, Runs D s k ∧ k.X = n.X.erase q ∧ k.v = n.v ∧ k.price + 3 ≤ n.price := by
  rcases c with ⟨r,hr,len,qr,ir⟩ | ⟨g,hg,hgq,hgi⟩
  · exact cancel_row h hb ho hq hi ne hd hs hr len qr ir
  have eg : Same D (n.port g.a) (n.port g.b) := by
    rcases hgq with rfl | rfl <;> rcases hgi with rfl | rfl
    · contradiction
    · exact hs
    · exact hs.symm
    contradiction
  have op := h.sound g hg
  rw [Box.ok,lin _ hg hgq hgi] at op
  have hf : Fixed D (n.port g.dst) := (show Same D (n.port g.dst)
    (fun x => xor (n.v x g.a) (n.v x g.b)) from op).fixed eg
  obtain ⟨G,o,hc,hw,ha,hl,drop⟩ := h.chain.drop_lone h.sound hb.live
    (fun e => ho (h.result.fixed e)) hg hf
  let m := {n with G := G,o := o}
  have run : Runs D s m :=
    ⟨h.lin.program_ports _ _,h.holds,h.wide,hc,hw,h.result.trans ha⟩
  have unused : q ∉ m.L := by
    intro e
    have hn := (Net.private_reader hq hd hg hgq).1
    rw [n.degree (List.mem_append_left _ hq)] at hd
    exact (drop _ hgq (by omega)).1 (mem_ports.mp ((List.mem_append.mp e).resolve_left hn)).1
  obtain ⟨k,hk,hx,hv,hg'⟩ := run.unused hq unused
  refine ⟨k,hk,hx,hv,?_⟩
  have := List.length_pos_of_mem hq
  rw [Net.price,hg',hx,show m.X = n.X from rfl,List.length_erase_of_mem hq]
  simp only [Net.price,Net.gates,m]
  omega

#print axioms Contact.save

end KnuthNet
