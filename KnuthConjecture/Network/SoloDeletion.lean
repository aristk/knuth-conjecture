import KnuthConjecture.Network.SoloPartner

set_option autoImplicit false

/-! # The three deletions on the opposite side -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {D : Domain} {s : Sig} {σ : State145} {n : Net} {a : Nat → Nat} {q p : Nat}
  {g : Box} {z : Bits}

theorem Box.reads.other (hr : g.reads q) (ne : g.a ≠ g.b) : ∃ p, g.reads p ∧ p ≠ q := by
  rcases hr with rfl | rfl
  · exact ⟨_,.inr rfl,ne.symm⟩
  exact ⟨_,.inl rfl,ne⟩

theorem refs_mono {J H : Program} (h : J.Sublist H) (r : Nat) :
    (refs J r).Sublist (refs H r) := by
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons _ _ ih => exact (ih.cons _).cons _
  | cons_cons _ _ ih => exact (ih.cons_cons _).cons_cons _

theorem Runs.free_partner (h : Runs D s n) (hl : Live n.G n.o) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hd : n.d q = 1) (hg : g ∈ n.G) (hr : g.reads q) (hc : g.conj = true)
    (hp : g.reads p) (hi : p ∈ ids n.G) (hp' : (refs n.G n.o).count p ≤ 1)
    (hf : FreeAt D s n.v (n.X.erase q) q) : Drops D s n q 3 := by
  obtain ⟨b,hb⟩ := Box.blocked_value (h.sound g hg) hc hr
  let E x := D x ∧ n.v x q = b
  have rep : Represents D E s n.v (n.X.erase q) := hf.select b
  have run := h.restrict (E := E) (fun _ hx => hx.1)
  obtain ⟨H,r,hw,hs,eq,hn,hu⟩ := run.chain.drop_lone run.sound hl
    (fun e => rep.varies ho (run.result.fixed e)) hg hb
  let m := {n with G := H,o := r}
  have hm : Runs E s m := ⟨run.lin.program_ports _ _,run.holds,run.wide,hw,hs,run.result.trans eq⟩
  have pos := List.count_pos_iff.mpr (hr.elim
    (fun e => e.symm ▸ (box_refs hg n.o).1) (fun e => e.symm ▸ (box_refs hg n.o).2) :
        q ∈ refs n.G n.o)
  rw [n.degree (List.mem_append_left _ hq)] at hd
  have unused : q ∉ m.L := by
    intro he
    rcases List.mem_append.mp he with he | he
    · exact List.count_eq_zero.mp (show n.R.flatten.count q = 0 by omega) he
    exact (hu q hr (by omega)).1 (mem_ports.mp he).1
  have dead : ¬Live H r := by
    intro alive
    obtain ⟨ha,hb⟩ := hu p hp hp'
    obtain ⟨t,ht,he⟩ := mem_ids.mp (hb hi)
    exact ha (he ▸ alive t ht)
  obtain ⟨J,sub,len,hj⟩ := hw.dead dead
  let t := {m with G := J}
  have ht : Runs E s t := ⟨hm.lin.program_ports _ _,hm.holds,hm.wide,hj,
    fun _ e => hs _ (sub.subset e),hm.result⟩
  have nt : q ∉ t.L := by
    intro he
    apply unused
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    obtain ⟨href,hm'⟩ := mem_ports.mp he
    exact List.mem_append_right _ (mem_ports.mpr ⟨(refs_mono sub r).subset href,hm'⟩)
  obtain ⟨k,hk,hx,hv,hk'⟩ := ht.unused hq nt
  obtain ⟨w,hs',hx'',hv'',hw'⟩ := rep.lift hk hx hv
  refine ⟨_,hs',hx'',hv'',?_⟩
  simp only [Net.gates,t,m] at hk' hw' ⊢
  omega

theorem Opt.solo_deletion (ho : Opt σ.Dom (target σ) (Input σ) n)
    (hi : Inst37 σ) (hb : Basic n) (ha : Reads σ n a) (hv : 4 < phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (h : Solo σ (a q) z)
    (hq : q ∈ n.X) (hd : n.d q = 1) (he : Runs D s n) (hs : ¬Fixed D s)
    (hf : FreeAt D s n.v (n.X.erase q) q) : Drops D s n q 3 := by
  by_cases hh : AndInput n q
  · obtain ⟨g,hg,hc,hr⟩ := hh
    obtain ⟨p,hp,hn⟩ := hr.other (ho.different (KnuthNet.nonconstant hi (by omega)) _ hg)
    obtain ⟨hp',hl⟩ := ho.solo_partner hi hb ha hv hk h hq hd hg hr hp hn hc
    exact he.free_partner hb.live hs hq hd hg hr hc hp hp' hl hf
  exact he.free_linear hb hs hq hd (fun g hg hr => Bool.eq_false_iff.mpr
    fun e => hh ⟨_,hg,e,hr⟩) hf

#print axioms Opt.solo_deletion

end KnuthNet
