import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.ActivePrice

set_option autoImplicit false

/-! # The transmitting phase of a repeated primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n k : Net} {v : Values} {y : Bits} {q i j p : Nat}
    {b : Bool} {f : Wiring} {g A C : Box} {G : Program} {o : Nat} {D : Domain} {s : Sig} {l : Net}
    {U : List Nat} {E : Domain} {χ : Bits → Bits}

theorem Box.sampled {χ : Bits → Bits} (hc : C.ok D v) (sub : ∀ x, E x → D (χ x)) :
    C.ok E (v ∘ χ) := by
  cases cc : C.conj <;> rw [Box.ok,cc] at hc ⊢
  · exact Same.sample hc sub
  obtain ⟨u,w,ph⟩ := hc
  exact ⟨u,w,ph.sample sub⟩

namespace PairLabels
variable (h : PairLabels σ τ n a q i g p b k f y)
include h

theorem xor_gate (two : n.d q = 2)
    (valid : ∀ C ∈ n.G, C ≠ g → C.valid (faceLabel τ n y)) : False := by
  obtain ⟨ρ,s,χ,ch⟩ := (h.repeated two).extension
  obtain ⟨u,hu⟩ := fresh_bound (n.U ++ ids n.G)
  have old (l) (hl : l ∈ n.U ++ ids n.G) : l ≠ u := Nat.ne_of_lt (hu _ hl)
  let v := adjust n.v (faceLabel τ n y) χ s
  let v' := extend v u s
  have keep (l) (hl : l ∈ n.U ++ ids n.G) : wire v' l = wire v l :=
    funext fun _ => ite_eq_right (old l hl)
  have input : wire v' u = s := funext fun _ => ite_eq_left rfl
  have fresh : u ∉ n.U := fun e => old _ (List.mem_append_left _ e) rfl
  have hc : Chain (u :: n.U) n.G n.o := by
    refine h.fit.run.chain.change (fun _ _ e => List.mem_cons_of_mem _ e) ?_
    intro l hl he
    rcases List.mem_cons.mp hl with rfl|e
    · exact old _ (List.mem_append_right _ he) rfl
    exact h.fit.run.chain.sep e he
  let C : Box := ⟨g.dst,u,i,false⟩
  obtain ⟨H,J,ep,eq,hc'⟩ := hc.retarget (r := C) h.gate rfl (.inl List.mem_cons_self)
    (.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h.other)))
  apply h.improve two ch fresh hc' (v := v') _ _ (Nat.le_of_eq (eq.length_eq.trans ep.length_eq.symm)) _
    (by rw [input];exact Same.refl _ _) (fun _ e => keep _ (List.mem_append_left _ e))
  · intro B hb
    rcases List.mem_cons.mp (eq.mem_iff.mp hb) with rfl|hj
    · change Same ρ.Dom (wire v' g.dst) (fun x => xor (wire v' u x) (wire v' i x))
      rw [keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,h.gate,rfl⟩)),input,
        keep _ (List.mem_append_left _ (List.mem_append_left _ h.other))]
      obtain ⟨d,e,ph⟩ := h.transmission
      apply Same.of_phase (b := xor d e)
      intro x hx
      simp [v,wire,adjust,h.zero_gate,h.flip i h.other h.ne.symm,
        ph _ (ch.point _ hx),ch.active _ hx,Bool.xor_left_comm,Bool.xor_comm]
    have hm := ep.mem_iff.mpr (List.mem_cons_of_mem _ hj)
    have ne : B ≠ g := by rintro rfl;exact (List.nodup_cons.mp
      (ep.nodup_iff.mp h.fit.run.chain.gates_nd)).1 hj
    obtain ⟨ha,hb⟩ := box_refs hm n.o
    unfold Box.ok
    rw [keep _ (h.fit.run.chain.cover _ ha),keep _ (h.fit.run.chain.cover _ hb),
      keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,hm,rfl⟩))]
    exact (valid _ hm ne).adjusted (e := id) (c := s)
      (Box.sampled (h.fit.run.sound _ hm) ch.point) (fun _ hx => hx)
  · rw [keep _ h.fit.run.chain.answer]
    have he : wire v n.o = n.port n.o ∘ χ := by funext x;simp [v,Net.port,wire,adjust,h.output]
    rw [he]
    exact (Same.of_eq ch.target_eq).trans (h.fit.run.result.sample ch.point)
  intro B hm ne _
  exact eq.mem_iff.mpr (List.mem_cons_of_mem _ ((List.mem_cons.mp (ep.mem_iff.mp hm)).resolve_left ne))

end PairLabels

/-! ## The circuit with the reader replaced by a formal input -/

theorem Chain.add_gate (hc : Chain U G o) (snd : Sound D v G) (hi : i ∈ U ++ ids G)
    (hj : j ∈ U ++ ids G) (op : Op D b (wire v i) (wire v j) s) :
    ∃ H r w, Chain U H r ∧ Sound D w H ∧ wire w r = s ∧
      (∀ l ∈ U ++ ids G, wire w l = wire v l) ∧ G.Sublist H ∧ H.length = G.length + 1 := by
  obtain ⟨r,hr⟩ := fresh_bound (U ++ ids G)
  let A : Box := ⟨r,i,j,b⟩
  let w := extend v r s
  have keep (l) (hl : l ∈ U ++ ids G) : wire w l = wire v l :=
    funext fun _ => ite_eq_right (Nat.ne_of_lt (hr l hl))
  have endv : wire w r = s := funext fun _ => ite_eq_left rfl
  refine ⟨G ++ [A],r,w,hc.snoc (g := A) hi hj (fun e => Nat.lt_irrefl _ (hr _ e)),?_,
    endv,keep,List.sublist_append_left _ _,by simp⟩
  intro B hb
  rcases List.mem_append.mp hb with hb|hb
  · obtain ⟨ha,hb'⟩ := box_refs hb o
    unfold Box.ok
    rw [keep _ (hc.cover _ ha),keep _ (hc.cover _ hb'),
      keep _ (List.mem_append_right _ (mem_ids.mpr ⟨_,hb,rfl⟩))]
    exact snd _ hb
  rw [List.mem_singleton.mp hb]
  change Op D b (wire w i) (wire w j) (wire w r)
  rw [keep _ hi,keep _ hj,endv]
  exact op

theorem Chain.masked_output (hc : Chain U G o) (snd : Sound D v G) (hi : i ∈ U ++ ids G)
    (hj : j ∈ U ++ ids G)
    (op : Op D true (wire v o) (fun x => xor (v x i) (v x j)) s) :
    ∃ H r w, Chain U H r ∧ Sound D w H ∧ wire w r = s ∧
      (∀ l ∈ U, wire w l = wire v l) ∧ G.Sublist H ∧ H.length = G.length + 2 := by
  obtain ⟨J,l,v',ch,hs,endv,keep,sub,len⟩ := hc.add_gate snd hi hj
    (b := false) (s := fun x => xor (v x i) (v x j)) (Same.refl _ _)
  have ho : o ∈ U ++ ids J := ((sub.map Box.dst).append_left U).subset hc.answer
  obtain ⟨H,r,w,ch',hs',endw,keep',sub',len'⟩ := ch.add_gate hs ho ch.answer
    (s := s) (b := true) (by rw [keep _ hc.answer,endv];exact op)
  exact ⟨_,_,_,ch',hs',endw,fun _ e => (keep' _ (List.mem_append_left _ e)).trans
    (keep _ (List.mem_append_left _ e)),sub.trans sub',by omega⟩

namespace ActiveReader
variable (h : ActiveReader σ τ n a q i g p b k f y A j)
include h

theorem core :
    ∃ H, Chain (A.dst :: n.U) H n.o ∧ H.length + 2 = n.G.length ∧
      (∀ C, C ∈ H ↔ C ∈ n.G ∧ C ≠ g ∧ C ≠ A) ∧ j ∈ (A.dst :: n.U) ++ ids H := by
  let J := n.G.erase g
  let H := J.erase A
  have ha : A ∈ J := (List.mem_erase_of_ne h.neq).mpr h.reader
  have chain : Chain (A.dst :: g.dst :: n.U) H n.o :=
    (h.fit.run.chain.cut_gate h.gate).cut_gate ha
  have mem (C) : C ∈ H ↔ C ∈ n.G ∧ C ≠ g ∧ C ≠ A := by
    simp only [H,J,List.Nodup.mem_erase_iff (h.fit.run.chain.gates_nd.erase _),
      List.Nodup.mem_erase_iff h.fit.run.chain.gates_nd]
    grind
  have unused : g.dst ∉ refs H n.o := by
    intro hr
    obtain ⟨C,hc,cg⟩ := (of_ref hr).resolve_left h.sole.out
    have hh := (mem _).mp hc
    exact hh.2.2 (h.sole.only _ hh.1 cg)
  have len : H.length + 2 = n.G.length := by
    have h₁ := (List.perm_cons_erase h.gate).length_eq
    have h₂ := (List.perm_cons_erase ha).length_eq
    change H.length + 2 = _
    simp only [H,J,List.length_cons] at h₁ h₂ ⊢
    omega
  refine ⟨H,chain.change ?_ ?_,len,mem,?_⟩
  · intro l hr hl
    simp only [List.mem_cons] at hl ⊢
    exact hl.imp_right fun e => e.resolve_left (fun eq => unused (eq ▸ hr))
  · intro l hl
    apply chain.sep
    simp only [List.mem_cons] at hl ⊢
    exact hl.imp_right Or.inr
  rcases List.mem_append.mp (h.fit.run.chain.cover _ (h.aj.refs h.reader _)) with hj|hj
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ hj)
  obtain ⟨C,hc,eq⟩ := mem_ids.mp hj
  by_cases ne : C = A
  · subst C;exact List.mem_append_left _ (List.mem_cons.mpr (.inl eq.symm))
  exact List.mem_append_right _ (mem_ids.mpr ⟨_,(mem C).mpr
    ⟨hc,fun e => h.diff (e ▸ eq),ne⟩,eq⟩)

end ActiveReader

/-! ## Forcing the reader and masking by equality of its two literals -/

namespace ActiveReader
variable (h : ActiveReader σ τ n a q i g p b k f y A j)
include h

theorem masked (ch : ActiveChart σ ρ (a q) b s χ) :
    ∃ v, (∀ l ∈ n.U, wire v l = wire (adjust n.v (faceLabel τ n y) χ s) l) ∧
      Same ρ.Dom (wire v A.dst) s ∧
      (∀ C ∈ n.G, C ≠ g → C ≠ A → C.ok ρ.Dom v) ∧
      Op ρ.Dom true (wire v n.o) (fun x => xor (v x i) (v x j)) (target ρ) := by
  obtain ⟨ε,θ,δ,_,_,ph⟩ := h.normal
  obtain ⟨u,keep,put,replay⟩ := h.fit.run.chain.replay h.fit.run.sound (· = A)
    (fun _ _ => δ) n.v
  let v := adjust u (faceLabel τ n y) χ s
  have eq (l) (hl : l ∈ n.U) (x) : u x l = n.v x l := congrFun (keep _ hl) x
  have eqj (x) (hx : σ.Dom x) : u x j = n.v x j :=
    h.fit.run.chain.agree_before (fun _ e => eq _ e x)
      (fun _ e ne => (replay _ e ne).2 _ hx) h.reader _ h.aj
  have cst (x) : u x A.dst = δ := congrFun (put _ h.reader rfl) x
  refine ⟨v,fun l hl => ?_,?_,?_,?_⟩
  · funext x;simp [wire,v,adjust,eq _ hl]
  · apply Same.of_phase (b := δ)
    intro x _
    simp [wire,v,adjust,cst,h.odd_gate]
  · intro C hc cg ca
    exact (h.rest hc cg ca).adjusted (e := id) (c := s)
      (Box.sampled (replay _ hc ca).1 ch.point) (fun _ hx => hx)
  obtain ⟨d,out⟩ := h.fit.run.result.phase
  refine ⟨d,!(xor ε θ),Same.of_eq ?_⟩
  intro x hx
  let z := χ x
  have hz : σ.Dom z := ch.point _ hx
  have hb : z (a q) = !b := ch.active x hx
  have hj : v x j = xor (n.v z j) (s x) := by
    change xor (u z j) (s x && faceLabel τ n y j) = _
    rw [eqj _ hz,h.odd,Bool.and_true]
  have hi : v x i = xor (n.v z i) (s x) := by
    change xor (u z i) (s x && faceLabel τ n y i) = _
    rw [eq _ (List.mem_append_left _ h.other),h.flip i h.other h.ne.symm,Bool.and_true]
  have gate : xor (!(xor ε θ)) (xor (v x i) (v x j)) =
      decide (xor ε (n.v z i) = xor θ (n.v z j)) := by
    rw [hi,hj]
    have pair (a b i j s : Bool) : xor (!(xor a b)) (xor (xor i s) (xor j s)) =
        decide (xor a i = xor b j) := by
      rw [xor_exchange i s,Bool.xor_self,Bool.xor_false,Bool.not_xor,xor_exchange,xor_test]
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,decide_eq_true_iff]
    exact pair _ _ _ _ _
  rw [ch.target_eq _ hx,gate]
  by_cases same : xor ε (n.v z i) = xor θ (n.v z j)
  · have matchA : u z A.dst = n.v z A.dst := by rw [cst,ph _ hz,hb,same];simp
    have result : u z n.o = n.v z n.o := by
      apply h.fit.run.chain.agree_refs (fun _ e _ => eq _ e z)
      intro C hc
      by_cases ca : C = A
      · subst C;exact fun _ _ => matchA
      exact (replay _ hc ca).2 _ hz
    have last : wire v n.o x = n.v z n.o := by
      change xor (u z n.o) (s x && faceLabel τ n y n.o) = _
      rw [result,h.output,Bool.and_false,Bool.xor_false]
    rw [last,decide_eq_true same,Bool.and_true]
    exact out _ hz
  rw [decide_eq_false same,Bool.and_false]
  exact Bool.eq_false_iff.mpr (fun hit => same (h.matched ch ph hz hb hit))

theorem impossible (two : n.d q = 2) : False := by
  obtain ⟨ρ,s,χ,ch⟩ := (h.repeated two).extension
  obtain ⟨v,val,input,snd,op⟩ := h.masked ch
  obtain ⟨H,hc,len,mem,hj⟩ := h.core
  have hs : Sound ρ.Dom v H := by
    intro C he
    obtain ⟨hc,cg,ca⟩ := (mem C).mp he
    exact snd _ hc cg ca
  have hi : i ∈ (A.dst :: n.U) ++ ids H :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ h.other))
  obtain ⟨G,r,w,hr,sound,out,keep,sub,length⟩ := hc.masked_output hs hi hj op
  have fresh : A.dst ∉ n.U :=
    fun e => h.fit.run.chain.sep e (mem_ids.mpr ⟨_,h.reader,rfl⟩)
  apply h.improve two ch fresh hr sound (by rw [out];exact Same.refl _ _) (by omega) _
    (by rw [keep _ List.mem_cons_self];exact input)
    (fun _ hl => (keep _ (List.mem_cons_of_mem _ hl)).trans (val _ hl))
  intro C hc cg cq
  exact sub.subset ((mem _).mpr ⟨hc,cg,fun eq => h.opt.no_shared h.gate h.reader h.arg
    (Nat.le_of_eq h.single) h.ag (eq ▸ cq)⟩)

end ActiveReader

theorem PairProjection.no_repeated_la (h : PairProjection σ τ n a q i g p b k f)
    (two : n.d q = 2) : ¬LA k := by
  intro la
  obtain ⟨_,hl⟩ := h.labels la
  rcases hl.split with valid|⟨_,_,hd⟩
  · exact hl.xor_gate two valid
  exact hd.impossible two

#print axioms PairProjection.no_repeated_la

end KnuthNet
