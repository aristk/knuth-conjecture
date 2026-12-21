import KnuthConjecture.Network.SumPartner

set_option autoImplicit false

/-! # A blocked pair alongside a private freely selectable argument -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {c : Nat} {T : Box}

theorem Runs.mark_three (h : Runs D u n) (hb : Basic n) (ho : ¬Fixed D u)
    (hi : i ∈ n.X) (hd : n.d i = 1) (hq : q ∈ n.X) (ne : q ≠ i)
    (fixed : Fixed D (n.port q)) (hc : c ∈ n.X) (dc : n.d c = 1)
    (ci : c ≠ i) (cq : c ≠ q) (fc : Fixed D (n.port c))
    (hg : g ∈ n.G) (gc : g.reads c) (gq : g.reads q)
    (ht : T ∈ n.G) (ti : T.reads i) (ft : Fixed D (n.port T.dst))
    (ap : Apart [g.dst,q,i] n.G) :
    ∃ m, Runs D u m ∧ m.X ⊆ ((n.X.erase i).erase q).erase c ∧ m.v = n.v ∧
      m.price + n.d q + 6 ≤ n.price := by
  obtain ⟨ir,sole⟩ := Net.private_reader hi hd ht ti
  obtain ⟨cr,only⟩ := Net.private_reader hc dc hg gc
  let M := [c,q,i]
  have sub : M ⊆ n.X := by simp [M,hc,hq,hi]
  have nd : M.Nodup := by simp [M,ci,cq,ne]
  have hw (r) (e : r ∈ n.R) : 2 ≤ (omitNames M r).length := by
    have eq : omitNames M r = omitNames [q] r := by
      apply List.filter_congr
      intro t ht
      simp [M,show t ≠ i from fun e' => ir (List.mem_flatten.mpr ⟨r,e,e' ▸ ht⟩),
        show t ≠ c from fun e' => cr (List.mem_flatten.mpr ⟨r,e,e' ▸ ht⟩)]
    rw [eq]
    exact (single_width hb _ _ e).1
  obtain ⟨m,f,run,hx,hv,ha,hf,hm,fee⟩ := h.marked_inputs hb.live ho sub nd (L := [i])
    (by simp [M]) (by simp [Ne.symm sole.out]) (by simpa using ir)
    (by
      intro t ht hn
      simp [M] at ht hn
      rcases ht with rfl | rfl | rfl
      · exact fc
      · exact fixed
      contradiction)
    (by
      intro t ht he
      rw [sole.only t ht (by simpa [Box.reads,eq_comm] using he)]
      exact ft) hw
  have he : bonus f n.G n.o ≠ 0 := by
    intro e
    have hi' : f i = none := (hm _ (List.mem_append_left _ hi)).mpr (by simp [M])
    have mark := hf T ht (ti.marked hi') ft
    have closed : ∀ t ∈ n.G, t.a ∈ c :: [g.dst,q,i] → t.b ∈ c :: [g.dst,q,i] →
        t.dst ∈ c :: [g.dst,q,i] := by
      intro t ht x y
      by_cases tc : t.reads c
      · rw [only.only t ht tc]
        simp
      obtain ⟨h1,h2⟩ := not_or.mp tc
      exact (ap _ ht ((List.mem_cons.mp x).resolve_left (Ne.symm h1))
        ((List.mem_cons.mp y).resolve_left (Ne.symm h2))).elim
    have marks := h.chain.closed_marks ha closed (by
      intro t ht he
      have := (hm _ ht).mp he
      simp [M] at this
      rcases this with rfl | rfl | rfl <;> simp) (fun t ht he => by have := bonus.block ht he n.o;omega)
    have mem : T.dst ∈ ids n.G := mem_ids.mpr ⟨_,ht,rfl⟩
    have neq (t) (hx : t ∈ n.X) : T.dst ≠ t := fun eq =>
      h.chain.sep (List.mem_append_left _ hx) (eq ▸ mem)
    have eq : T.dst = g.dst := by
      simpa [neq _ hc,neq _ hq,neq _ hi] using marks _ (List.mem_append_right _ mem) mark
    rw [h.chain.same_box ht hg eq] at ti
    rcases Box.inputs gc gq cq with ⟨u,v⟩ | ⟨u,v⟩ <;>
      simp [Box.reads,u,v,ci.symm,ne.symm] at ti
  simp [M,hd,dc] at fee
  refine ⟨m,run,?_,hv,by omega⟩
  intro t ht
  obtain ⟨mem,hn⟩ := mem_omit.mp (hx ▸ ht)
  simp [M] at hn
  exact (List.mem_erase_of_ne hn.1).mpr ((List.mem_erase_of_ne hn.2.1).mpr
    ((List.mem_erase_of_ne hn.2.2).mpr mem))

theorem Runs.free_third (h : Runs D u n) (hb : Basic n) (ho : ¬Fixed D u)
    (hi : i ∈ n.X) (hd : n.d i = 1) (hq : q ∈ n.X) (ne : q ≠ i)
    (fixed : Fixed D (n.port q)) (hf : FreeAt D u n.v (n.X.erase i) i)
    (hc : c ∈ n.X) (dc : n.d c = 1) (ci : c ≠ i) (cq : c ≠ q) (fc : Fixed D (n.port c))
    (hg : g ∈ n.G) (gc : g.reads c) (gq : g.reads q)
    (hn : ∀ s ∈ n.R, i ∈ s → q ∉ s) (ap : Apart [g.dst,q,i] n.G)
    (diff : ∀ g ∈ n.G, g.a ≠ g.b) :
    ∃ m, Runs D u m ∧ m.X ⊆ ((n.X.erase i).erase q).erase c ∧
      (∀ j ∈ m.X, ∀ x, D x → m.v x j = n.v x j) ∧ m.price + n.d q + 6 ≤ n.price := by
  by_cases hr : i ∈ n.R.flatten
  · obtain ⟨E,Z,S,P,sub,rep,m1,fee,cnt⟩ := h.free_row_move hb hi hd hf hr
    obtain ⟨_,_,m2,fee'⟩ := m1.lin.fix_pair m1.holds ((List.mem_erase_of_ne ne).mpr hq)
      ((List.mem_erase_of_ne ci).mpr hc) cq.symm (fixed.restrict sub) (fc.restrict sub)
    obtain ⟨m,_,tr,mx,hcost⟩ := (h.restrict sub).move hb (rep.varies ho) (m1.trans m2)
    have small : Represents D E u n.v m.X := by
      intro x hx
      obtain ⟨y,hy,eq,hw⟩ := rep _ hx
      exact ⟨y,hy,eq,fun _ e => hw _ (List.mem_of_mem_erase (List.mem_of_mem_erase (mx ▸ e)))⟩
    obtain ⟨t,rt,tx,tv,tg⟩ := small.lift tr.run rfl tr.val
    refine ⟨t,rt,by rw [tx,mx]; exact fun _ e => e,tv,?_⟩
    have := cnt _ hq hn
    have := cnt _ hc (fun _ hs _ he => (Net.private_reader hc dc hg gc).1
      (List.mem_flatten.mpr ⟨_,hs,he⟩))
    rw [Net.price,tx,tg,← Net.price]
    omega
  have no : i ≠ n.o := by
    intro e
    apply ho
    refine ⟨false,fun x hx => ?_⟩
    obtain ⟨y,hy,eq,_,bad⟩ := hf _ hx
    exact (bad (by rw [e];exact h.result.symm.agree hx hy eq)).elim
  have he : i ∈ refs n.G n.o := (mem_ports.mp ((List.mem_append.mp (hb.used _ hi)).resolve_left hr)).1
  obtain ⟨T,ht,ti⟩ := (of_ref he).resolve_left no
  obtain ⟨j,gj,nj⟩ := Box.reads.other ti (diff _ ht)
  obtain ⟨b,choose⟩ := h.select_gate hi hd ht ti gj nj
  let E x := D x ∧ n.v x T.dst = b
  have rep : Represents D E u n.v (n.X.erase i) := by
    intro x hx
    obtain ⟨y,hy,eq,ht,ne⟩ := hf x hx
    rcases choose _ _ hx hy ne (fun _ e hn => ht _ ((List.mem_erase_of_ne hn).mpr e)) with fx | fy
    · exact ⟨x,⟨hx,fx⟩,rfl,fun _ _ => rfl⟩
    exact ⟨_,⟨hy,fy⟩,eq,ht⟩
  have sub : ∀ x, E x → D x := fun _ hx => hx.1
  obtain ⟨m,run,sub',hv,fee⟩ := (h.restrict sub).mark_three hb (rep.varies ho)
    hi hd hq ne (fixed.restrict sub) hc dc ci cq (fc.restrict sub) hg gc gq ht ti ⟨b,fun _ e => e.2⟩ ap
  have small : Represents D E u n.v m.X := by
    intro x hx
    obtain ⟨y,hy,eq,hw⟩ := rep _ hx
    exact ⟨y,hy,eq,fun _ e => hw _ (List.mem_of_mem_erase (List.mem_of_mem_erase (sub' e)))⟩
  obtain ⟨t,rt,tx,tv,tg⟩ := small.lift run rfl hv
  exact ⟨t,rt,tx.symm ▸ sub',tv,by rwa [Net.price,tx,tg,← Net.price]⟩

#print axioms Runs.free_third

end KnuthNet
