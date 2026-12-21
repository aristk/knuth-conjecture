import KnuthConjecture.Network.PaidSwap

set_option autoImplicit false

/-! # Putting the paid input outside the reversible system -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n m : Net} {a : Nat → Nat} {q i j : Nat} {l : Sig}
    {g : Box}

theorem Runs.affected {D : Domain} {s : Sig} (hr : Runs D s n) (hb : Basic n)
    (hq : q ∈ n.X) (hm : q ∈ n.R.flatten) : ∃ i ∈ n.Y, Exchangeable n q i := by
  obtain ⟨z,hz,he⟩ := hr.lin.square.solve (fun r => parityOver r (unitDir q))
  obtain ⟨i,hi,hv⟩ : ∃ i ∈ n.Y, z i = true := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨r,hrr,hqr⟩ := List.mem_flatten.mp hm
    have h0 : ∀ i, z i = false := by
      intro i
      by_cases h : i ∈ n.Y
      · exact Bool.eq_false_iff.mpr (fun e => hn ⟨i,h,e⟩)
      exact hz _ h
    have := he r hrr
    rw [par_zero (fun i _ => h0 i),count_unit,count_once (hb.normal.distinct _ hrr) hqr] at this
    contradiction
  obtain ⟨I,J,hp,hs⟩ := hr.lin.square.inverse_rows hi
  refine ⟨i,hi,hr.exchangeable hq hi hs hp ?_⟩
  have eq : parityOver I.flatten (fun k => xor (z k) (unitDir q k)) = false := by
    apply par_rows_zero
    intro r hm
    rw [parityOver_xor,he _ (hp.mem_iff.mpr (List.mem_append_left _ hm)),Bool.xor_self]
  rw [parityOver_xor,hs _ hz,hv] at eq
  simpa using eq

structure FirstAnd (n : Net) (g : Box) : Prop where
  gate : g ∈ n.G
  conj : g.conj = true
  left : g.a ∈ n.U
  right : g.b ∈ n.U

structure PaidFront (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig) : Prop
    extends Extra σ n a q l where
  external : q ∉ n.R.flatten
  least : ∀ m, Grant σ m l → m.price ≤ n.price → n.gates ≤ m.gates

namespace Extra

variable (h : Extra σ n a q l)
include h

theorem first : ∃ m g, Extra σ m a q l ∧ FirstAnd m g ∧ m.X = n.X ∧ m.price = n.price := by
  obtain ⟨m,⟨hm,mx,mp⟩,low⟩ := minimize
    (fun m => Extra σ m a q l ∧ m.X = n.X ∧ m.price = n.price)
    (fun m => m.G.length) n ⟨h,rfl,rfl⟩
  obtain ⟨g,G,hg⟩ := List.exists_cons_of_ne_nil hm.program
  have hc := hm.opt.run.chain
  rw [hg] at hc
  have mem : g ∈ m.G := hg.symm ▸ List.mem_cons_self
  refine ⟨m,g,hm,⟨mem,?_,hc.1,hc.2.1⟩,mx,mp⟩
  apply Classical.byContradiction
  intro hn
  obtain ⟨k,hr,hx,hv,hp,len,_⟩ := hm.opt.run.early_xor mem hc.1 hc.2.1 (Bool.eq_false_iff.mpr hn)
  have ho : Opt σ.Dom (target σ) (Allowed σ l) k :=
    ⟨hr,hm.opt.src.inherit hv (fun _ e => hx ▸ e),fun t ht hs => hp.symm ▸ hm.opt.low t ht hs⟩
  obtain ⟨t,ht,bt,pt,xt,vt,gt,_⟩ := ho.tidy hm.varies
  have he := hm.transfer ht bt (xt.trans hx) (pt.trans hp) (by intro i _; rw [Net.port,vt,hv]; rfl)
  have := low t ⟨he,xt.trans (hx.trans mx),pt.trans (hp.trans mp)⟩
  rw [gt] at this
  omega

theorem peel (hf : FirstAnd n g) :
    ∃ m, Extra σ m a q l ∧ FirstAnd m g ∧ m.X = n.X ∧ m.price = n.price ∧ q ∉ m.R.flatten := by
  obtain ⟨m,⟨hm,hg,mx,mp⟩,low⟩ := minimize
    (fun m => Extra σ m a q l ∧ FirstAnd m g ∧ m.X = n.X ∧ m.price = n.price)
    (fun m => m.Y.length) n ⟨h,hf,rfl,rfl⟩
  refine ⟨m,hm,hg,mx,mp,?_⟩
  intro hu
  obtain ⟨i,hi,he⟩ := hm.opt.run.affected hm.basic hm.input hu
  obtain ⟨di,ha⟩ := hm.exchange_degree (List.mem_append_right _ hi) he
  have hp := hm.basic.normal.paid i hi
  have no := ha hp
  have ht := (hm.basic.normal.private hi
    (List.count_pos_iff.mpr (hm.opt.run.lin.square.det.mem hi)) di).1
  obtain ⟨k,hr,hn,_,hx,hy,hv,hport,_,hand⟩ := hm.opt.run.expose_column hm.basic.normal
    (hm.opt.no_pair hm.varies hm.basic.normal) hi ht
  have hs : Sources σ.Dom (Allowed σ l) k := by
    constructor
    intro j hj
    have hj' : j ∈ m.X := hx ▸ hj
    change ∃ t, Allowed σ l t ∧ Same σ.Dom (k.port j) t
    rw [hport j (List.mem_append_left _ hj')]
    exact hm.opt.src.input _ hj'
  have ho : Opt σ.Dom (target σ) (Allowed σ l) k :=
    ⟨hr,hs,fun t ht hs => hv.symm ▸ hm.opt.low t ht hs⟩
  have hk := hm.transfer ho ⟨hn,ho.used,ho.live⟩ hx hv
    (fun j hj => hport _ (List.mem_append_left _ hj))
  have keep (j) (hj : j ∈ m.U) (hj' : g.reads j) : j ∈ k.U := by
    have ne : j ≠ i := fun e => no ⟨_,hg.gate,hg.conj,e ▸ hj'⟩
    rw [Net.U,hx,hy,List.mem_append,List.mem_erase_of_ne ne]
    exact List.mem_append.mp hj
  have first : FirstAnd k g := ⟨(hand.mem hg.conj).mpr hg.gate,hg.conj,
    keep _ hg.left (.inl rfl),keep _ hg.right (.inr rfl)⟩
  have := low k ⟨hk,first,hx.trans mx,hv.trans mp⟩
  rw [hy,List.length_erase_of_mem hi] at this
  have := List.length_pos_of_mem hi
  omega

end Extra

theorem paid_front_of_bad (hi : Inst37 σ) (hl : Lower σ) (ih : Below Lower σ)
    (ib : Below Paid σ) (hn : ¬Paid σ) :
    ∃ m a q l g, PaidFront σ m a q l ∧ FirstAnd m g := by
  obtain ⟨n,a,q,l,h,best⟩ := extra_of_bad hi hl ih ib hn
  obtain ⟨t,g,ht,hg,xt,pt⟩ := h.first
  obtain ⟨m,hm,hg',hx,hp,he⟩ := ht.peel hg
  refine ⟨_,_,_,_,_,⟨hm,he,?_⟩,hg'⟩
  intro k hk le
  have fee := hp.trans pt
  have := best.gates k hk.run hk.sources (Nat.le_trans le (Nat.le_of_eq fee))
  rw [Net.price,Net.price,hx,xt] at fee
  omega

#print axioms paid_front_of_bad

end KnuthNet
