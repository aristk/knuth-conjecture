import KnuthConjecture.Network.ExactPrimary

set_option autoImplicit false

/-! # Moving affine XOR gates into the equation system

This leaves every AND operand and the degrees of the primary names
unchanged. The remaining ordinary gates with two affine inputs are ANDs.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {U : List Nat} {G H : Program} {o : Nat} {g : Box} {n m : Net}
  {σ : State145} {a : Nat → Nat}

theorem Chain.early (h : Chain U G o) (hg : g ∈ G) (ha : g.a ∈ U) (hb : g.b ∈ U) :
    ∃ H, G.Perm (g :: H) ∧ Chain U (g :: H) o ∧
      (g.conj = false → H.filter Box.conj = G.filter Box.conj) := by
  induction G generalizing U with
  | nil => contradiction
  | cons r G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_,.refl _,h,by simp_all⟩
    obtain ⟨H,perm,hc,hf⟩ := ih h.2.2.2 hg (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
    have ne := not_or.mp (mt List.mem_cons.mpr hc.2.2.1)
    have swap : (g.dst :: r.dst :: U).Perm (r.dst :: g.dst :: U) := .swap _ _ _
    have hh := hc.2.2.2.change (fun _ _ => swap.mem_iff.mp) (fun _ hi =>
      hc.2.2.2.sep (swap.mem_iff.mpr hi))
    refine ⟨r::H,(perm.cons _).trans (.swap _ _ _),⟨ha,hb,ne.2,
      ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2.1,?_,hh⟩⟩,?_⟩
    · exact fun e => h.2.2.1 ((List.mem_cons.mp e).resolve_left (Ne.symm ne.1))
    intro he
    simp only [List.filter_cons,hf he]

theorem refs_perm (h : G.Perm H) (o : Nat) : (refs G o).Perm (refs H o) := by
  have eq (J : Program) : (J.map fun r => [r.a,r.b]).flatten ++ [o] = refs J o := by
    induction J <;> simp_all [refs]
  rw [← eq,← eq]
  exact ((h.map _).flatten).append_right _

def Packed (n : Net) : Prop :=
  ∀ g ∈ n.G, g.a ∈ n.U → g.b ∈ n.U → g.conj = true

theorem Runs.early_xor {D : Domain} {s : Sig} (h : Runs D s n) (hg : g ∈ n.G)
    (ha : g.a ∈ n.U) (hb : g.b ∈ n.U) (he : g.conj = false) :
    ∃ m, Runs D s m ∧ m.X = n.X ∧ m.v = n.v ∧ m.price = n.price ∧
      m.G.length + 1 = n.G.length ∧ m.G.filter Box.conj = n.G.filter Box.conj ∧
      ∀ i ∈ n.X, m.d i = n.d i := by
  obtain ⟨H,hp,hc,hf⟩ := h.chain.early hg ha hb
  let k := {n with G := g :: H}
  have run : Runs D s k := ⟨h.lin.program_ports _ _,h.holds,h.wide,hc,
    fun _ e => h.sound _ (hp.mem_iff.mpr e),h.result⟩
  obtain ⟨m,hm,hx,hv,hl,_,hG,_,hd⟩ := run.pull_xor rfl he
  refine ⟨m,hm,hx,hv,hl.trans ?_,by rw [hG,hp.length_eq]; rfl,by rw [hG,hf he],?_⟩
  · simp [k,Net.price,Net.gates,hp.length_eq]
  intro i hi
  have hu : i ∈ n.U := List.mem_append_left _ hi
  rw [hd i hi,n.degree hu,k.degree hu]
  exact congrArg (n.R.flatten.count i + ·) ((refs_perm hp n.o).count_eq i).symm

theorem MainCase.pack (h : MainCase σ n a) :
    ∃ t, MainCase σ t a ∧ Packed t ∧ t.X = n.X ∧
      (∀ i ∈ n.X, t.d i = n.d i) ∧ SameAnd n t := by
  obtain ⟨m,⟨hm,mx,md,ma⟩,hl⟩ := minimize
    (fun t => MainCase σ t a ∧ t.X = n.X ∧ (∀ i ∈ n.X, t.d i = n.d i) ∧ SameAnd n t)
    (fun t => t.G.length) n ⟨h,rfl,fun _ _ => rfl,⟨rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩⟩
  refine ⟨m,hm,?_,mx,md,ma⟩
  intro g hg ha hb
  apply Classical.byContradiction
  intro hn
  have he := Bool.eq_false_iff.mpr hn
  obtain ⟨k,run,hx,hv,hp,hg',hands,hd⟩ := hm.fit.run.early_xor hg ha hb he
  have src := hm.opt.src.inherit hv (fun _ e => hx ▸ e)
  have ho : Opt σ.Dom (target σ) (Input σ) k :=
    ⟨run,src,fun t ht hs => hp.symm ▸ hm.opt.low t ht hs⟩
  obtain ⟨t,ht,bt,pt,xt,vt,gt,ot,_,ct⟩ := ho.tidy_with
    (nonconstant hm.inst (by have := hm.big; omega)) run.holds
  have val := vt.trans hv
  have inputs := xt.trans hx
  have read : Reads σ t a := by
    intro i hi
    rw [Net.port,val]
    exact hm.reads _ (inputs ▸ hi)
  have hand : SameAnd m t := by
    refine ⟨by rw [gt,hands],fun _ _ _ => ?_⟩
    simp [Net.port,val]
  have eq : Equality σ t a := ⟨hm.inst,hm.large,by rw [pt,hp,hm.price],ht,bt,read,hm.lowerIH,hm.rankIH⟩
  have degree (i) (hi : i ∈ t.X) : t.d i = m.d i := by
    have hi' : i ∈ k.X := xt ▸ hi
    rw [← hd _ (inputs ▸ hi),k.degree (List.mem_append_left _ hi'),
      t.degree (List.mem_append_left _ hi),ct i hi',gt,ot]
  have case' : MainCase σ t a := by
    refine ⟨eq,hm.below,hm.big,hm.index,hm.free,fun sy => hm.asymmetric
      (sy.transfer hm.fit.run ht.run hm.reads read hand),?_⟩
    intro bal r hr hc i hi hri
    obtain ⟨di,alone⟩ := hm.ports bal r ((hand.mem hc).mp hr) hc i (inputs ▸ hi) hri
    exact ⟨(degree _ hi).trans di,fun j hj => alone j (inputs ▸ hj)⟩
  have := hl t ⟨case',inputs.trans mx,fun i hi =>
    (degree i ((inputs.trans mx).symm ▸ hi)).trans (md i hi),ma.trans hand⟩
  rw [gt] at this
  omega

#print axioms MainCase.pack

end KnuthNet
