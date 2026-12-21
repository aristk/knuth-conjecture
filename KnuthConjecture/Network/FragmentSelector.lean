import KnuthConjecture.Network.Fragment

set_option autoImplicit false

/-! # A selector must meet the blocked pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n k : Net} {x : Bits} {X : List Nat} {q i j p : Nat}
    {b : Bool} {f : Wiring} {g A B : Box} {u w c e : Nat} {W : List Nat} {δ ε θ ν ξ : Bool}

def mode (σ : State145) (q i : Nat) (b δ ε : Bool) : Domain :=
  fun x => σ.Dom x ∧ x q = xor b δ ∧ x i = xor (partnerBit σ q i b) ε

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem mode_value : ∃ α, ∀ {x δ ε}, mode σ (a q) (a i) b δ ε x →
    n.v x g.dst = xor α (δ && ε) := by
  obtain ⟨δ,ε,ph'⟩ := h.transmission
  refine ⟨δ,?_⟩
  rintro x d t ⟨hx,hq,hi⟩
  rw [ph' _ hx,h.literal ph' hx,hq,hi]
  simp

theorem size : 6 ≤ τ.Re.length := by
  rcases h.obstruction'.range with ⟨big,_⟩|⟨_,e,_⟩
  · have := Nat.le_trans h.eq.span.length h.eq.read_count
    have := h.six
    have := h.cut.rank
    rw [phi11,h.cut.clean.noAux] at big
    omega
  omega

theorem variation (hp : τ.Re.Perm (u::j::w::c::a i::W)) (d : Bool) (α : Int) :
    ∃ z, τ.Dom z ∧ z (a i) = d ∧ (W.map (term σ z)).sum % 3 ≠ α % 3 := by
  have hv := h.in_section
  have clean := h.cut.clean
  obtain ⟨t,ht,ho⟩ := clean.normal.nonzero _ (clean.normal.realSub _ hv)
  have cut := (isolated_of_free h.free_after hv).primary clean hv h.obstruction'.big ht ho d
  have nd := (List.nodup_append.mp
    (show ([u,j,w,c,a i] ++ W).Nodup from hp.nodup_iff.mp clean.normal.Renodup))
  have sub : W ⊆ (cut11 τ (input11 (a i)) t d).Re := by
    intro l hl
    exact (cut.real _).mpr ⟨hp.mem_iff.mpr (by simp [hl]),
      fun eq => nd.2.2 _ (by simp : a i ∈ [u,j,w,c,a i]) _ hl eq.symm⟩
  have len : W ≠ [] := by
    intro em
    have := h.size
    rw [hp.length_eq,em] at this;contradiction
  obtain ⟨z,hz,nz⟩ := signs_vary cut.clean sub nd.2.1 len σ.sign α
  obtain ⟨hz',zi⟩ := (cut.cut _).mp hz
  exact ⟨_,hz',Bool.xor_right_inj.mp zi,nz⟩

theorem sensitive (hf : IndependentFour τ u j w c) (ex : a i ∉ [u,j,w,c])
    (δ ε θ : Bool) :
    ∃ x y, mode σ (a q) (a i) b δ ε x ∧ mode σ (a q) (a i) b δ ε y ∧
      (∀ l ∈ σ.Re, l ∉ [u,j,w,c] → x l = y l) ∧
      signBit σ x w = θ ∧ signBit σ y w = θ ∧ signBit σ x c = !θ ∧ signBit σ y c = !θ ∧
      target σ x ≠ target σ y := by
  obtain ⟨L,hl⟩ := hf.group
  let V := [u,j,w,c]
  have hv : τ.Re.Perm (V ++ L) := hl
  have iy := (List.mem_append.mp (hv.mem_iff.mp h.in_section)).resolve_left ex
  let W := L.erase (a i)
  have hp : τ.Re.Perm (V ++ a i::W) := hv.trans ((List.perm_cons_erase iy).append_left _)
  have hc : σ.Re.Perm (a q :: (V ++ a i::W)) := h.perm.trans (hp.cons _)
  have nd := (List.nodup_append.mp (hp.nodup_iff.mp h.cut.clean.normal.Renodup)).2
  let r := xor (partnerBit σ (a q) (a i) b) ε
  let α := bias σ + signZ (xor (σ.sign (a q)) (xor b δ)) + signZ (xor (σ.sign (a i)) r)
  obtain ⟨z,hz,zi,nz⟩ := h.variation hp (xor r δ) (-α)
  obtain ⟨v,hv,vq,vi,vo⟩ := h.translate.select δ
  have point (d : Bool) : ∃ x, mode σ (a q) (a i) b δ ε x ∧
      (∀ l ∈ W, x l = z l) ∧ signBit σ x w = θ ∧ signBit σ x c = !θ ∧
      (target σ x = true ↔ (α + 2 * signZ d + (W.map (term σ z)).sum) % 3 = 0) := by
    obtain ⟨y,hy,yj,yw,yc,rest⟩ := hf.choose h.cut.clean hz d θ (!θ)
    let x := xorDir y v
    have hx : σ.Dom x := dom_translate (h.face.sub.dom _ hy) hv
    have xq : x (a q) = xor b δ := by
      have yq : y (a q) = b := ((h.face.dom _).mp hy).2
      simp [x,xorDir,vq,yq]
    have xi : x (a i) = r := by simp [x,xorDir,vi,rest _ h.in_section ex,zi]
    have same (e) (he : e ∈ τ.Re) (ne : e ≠ a i) : x e = y e := by
      have hh := (h.cut.real _).mp he
      simp [x,xorDir,vo _ hh.1 hh.2 ne]
    have rt (e) (he : e ∈ W) : x e = z e := by
      have hm := hp.mem_iff.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ he))
      have ne : e ≠ a i := fun eq => (List.nodup_cons.mp nd.1).1 (eq ▸ he)
      exact (same _ hm ne).trans (rest _ hm (fun h => nd.2 _ h _ (List.mem_cons_of_mem _ he) rfl))
    have bit (e) (he : e ∈ V) : signBit σ x e = signBit τ y e := by
      have hm := hp.mem_iff.mpr (List.mem_append_left _ he)
      simp [signBit,xorDir,h.signs hm,same _ hm (fun eq => ex (eq ▸ he))]
    refine ⟨x,⟨hx,xq,xi⟩,rt,(bit _ (by simp [V])).trans yw,(bit _ (by simp [V])).trans yc,?_⟩
    have sum : (V.map (term σ x)).sum = 2 * signZ d := by
      have map : V.map (term σ x) = V.map (term τ y) :=
        List.map_congr_left (fun l he => congrArg signZ (bit l he))
      have total := hf.total hy
      have s : sides τ y j w c = d := by
        simp only [sides,yj,yw,yc];cases d <;> cases θ <;> rfl
      rw [s] at total
      rw [map];simpa [V] using total
    have rw' : W.map (term σ x) = W.map (term σ z) :=
      List.map_congr_left fun l he => by simp [term,signBit,xorDir,rt _ he]
    rw [target_iff h.fit.inst,sum_map_perm_int145 _ hc,List.map_cons,List.sum_cons,List.map_append,
      List.sum_append,sum,List.map_cons,List.sum_cons,rw']
    simp only [term,signBit,xorDir,xq,xi,α]
    omega
  obtain ⟨x,hx,rx,xw,xc,ax⟩ := point false
  obtain ⟨y,hy,ry,yw,yc,ay⟩ := point true
  refine ⟨x,y,hx,hy,?_,xw,yw,xc,yc,?_⟩
  · intro l hm ne
    rcases List.mem_cons.mp (hc.mem_iff.mp hm) with rfl|e
    · exact hx.2.1.trans hy.2.1.symm
    rcases List.mem_cons.mp ((List.mem_append.mp e).resolve_left ne) with rfl|hl
    · exact hx.2.2.trans hy.2.2.symm
    exact (rx _ hl).trans (ry _ hl).symm
  intro eq
  have e := Bool.eq_iff_iff.mp eq
  rw [ax,ay] at e
  have := separate_residues 2 (-2) α (W.map (term σ z)).sum
    (by simpa using nz) (by
      simpa [signZ,Int.add_assoc,Int.add_comm,Int.add_left_comm] using e)
  contradiction

end PairFlow

/-! ## Tracing a single primary argument through both transmissions -/

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem previous (r : Relay (n.G.erase g) f A q e j) (hj : j ∈ k.X) :
    ∃ B u, B.dst = e ∧ Relay (n.G.erase g) f B g.dst u j := by
  have ht := h.second r.gate r.mark
  rcases h.source (r.arg.refs r.gate _) r.send with ⟨hu,_⟩|⟨_,hd⟩|⟨B,_,eq,t⟩|t
  · have mem (l) (hl : A.reads l) : l ∈ n.U :=
      (r.mark.pair r.arg r.ne hl).elim (fun e => e.symm ▸ List.mem_append_left _ h.prim.input)
        (fun e => e.symm ▸ hu)
    exact (Bool.false_ne_true (ht.1.symm.trans (h.top.pack A (h.sub r.gate)
      (mem _ (.inl rfl)) (mem _ (.inr rfl))))).elim
  · exact (h.eq.opt.run.chain.sep (List.mem_append_left _ hj) hd).elim
  · obtain rfl := ht.2.2 _ t.gate t.mark
    exact (h.chain.no_loop r.gate (eq.symm ▸ r.arg)).elim
  exact t

theorem entry (r : Relay (n.G.erase g) f A g.dst e j) (hj : j ∈ k.X) :
    e = j ∨ ∃ L ∈ n.R, L.Perm [q,e,j] := by
  have hr := r.arg.refs r.gate n.o
  have unique {B t} (s : Relay (n.G.erase g) f B g.dst t j) : B = A :=
    (sole_of_count (h.sub r.gate) r.mark h.single).only _ (h.sub s.gate) s.mark
  rcases h.source hr r.send with ⟨hu,_⟩|⟨_,hd⟩|⟨B,_,rfl,t⟩|⟨B,_,rfl,t⟩
  · exact (h.inlet hu hr r.send).2.1
  · exact (h.eq.opt.run.chain.sep (List.mem_append_left _ hj) hd).elim
  · obtain ⟨C,_,eq,s⟩ := h.previous t hj
    obtain rfl := unique s
    exact (h.chain.no_cycle t.gate r.gate r.arg (eq.symm ▸ t.arg)).elim
  obtain rfl := unique t
  exact (h.chain.no_loop r.gate r.arg).elim

theorem on_zero (r : Relay (n.G.erase g) f A g.dst e j) :
    ∃ D, (∀ x δ, mode σ (a q) (a i) b δ false x → D x) ∧
      Same D (n.port A.dst) (n.port e) := by
  obtain ⟨t,mt⟩ := h.mode_value
  let D : Domain := fun x => σ.Dom x ∧ n.v x g.dst = t
  have sub (x) (hx : D x) := hx.1
  have ok (x δ) (hx : mode σ (a q) (a i) b δ false x) : D x :=
    ⟨hx.1,by simp [mt hx]⟩
  have ts (x) (hx : τ.Dom x) : D x := by
    have md : mode σ (a q) (a i) b false
        (xor (partnerBit σ (a q) (a i) b) (x (a i))) x :=
      ⟨h.face.sub.dom _ hx,by rw [Bool.xor_false];exact ((h.face.dom _).mp hx).2,by simp⟩
    exact ⟨md.1,by simp [mt md]⟩
  have op : Op D A.conj (n.port g.dst) (n.port e) (n.port A.dst) := by
    have sound := (h.fit.run.sound _ (h.sub r.gate)).restrict sub
    unfold Box.ok at sound
    rcases Box.inputs r.mark r.arg r.ne with ⟨eq,eq'⟩|⟨eq,eq'⟩ <;> rw [eq,eq'] at sound
    · exact sound
    exact sound.swap
  have same := (op.fixed_left ⟨t,fun _ e => e.2⟩).resolve_left
    (fun fixed => h.varies (h.sub r.gate) r.mark (fixed.restrict ts))
  exact ⟨D,ok,same⟩

theorem direct_xor (rr : Relay (n.G.erase g) f A g.dst j j)
    (hj : j ∈ k.X) (hu : Unforced σ (a j)) :
    Same σ.Dom (n.port A.dst) (fun x => xor (n.v x g.dst) (n.v x j)) := by
  have ac : A.conj = false := by
    apply Bool.eq_false_iff.mpr
    intro ac
    have priv : PrivateWire n g.dst := .inr ⟨mem_ids.mpr ⟨_,h.gate,rfl⟩,Nat.le_of_eq h.single⟩
    obtain ⟨_,sign,_⟩ := h.primary_block (h.old hj).1 (h.sub rr.gate) ac rr.arg
      (.inr ⟨_,rr.mark,rr.ne,.inr priv⟩)
    exact hu _ sign
  exact Box.xor_same (h.fit.run.sound _ (h.sub rr.gate)) ac rr.mark rr.arg rr.ne

theorem gained (ha : A ∈ n.G.erase g) (im : A.image f = some B) (ac : A.conj = true)
    (hj : j ∈ k.X) (hd : k.d j = 2) (hu : Unforced σ (a j)) : ¬A.reads j := by
  intro aj
  obtain ⟨off,sole⟩ := Net.private_reader (h.old hj).1 (h.private_input hj ha ac aj hu) (h.sub ha) aj
  have no {C t} (r : Relay (n.G.erase g) f C g.dst t j) : False := by
    rcases h.entry r hj with rfl|⟨L,hl,perm⟩
    · obtain rfl := sole.only _ (h.sub r.gate) r.arg
      obtain ⟨ea,eb,_⟩ := Box.of_image im
      have he := r.mark.marked h.marked
      simp [ea,eb] at he
    exact off (List.mem_flatten.mpr ⟨_,hl,perm.mem_iff.mpr (by simp)⟩)
  have only (e) (hr : e ∈ refs (n.G.erase g) n.o) (ej : f e = some j) : e = j := by
    rcases h.source hr ej with ⟨hv,_⟩|⟨eq,_⟩|⟨_,_,_,r⟩|⟨_,_,_,r⟩
    · exact (h.inlet hv hr ej).2.1.resolve_right (by
        rintro ⟨L,hl,perm⟩;exact off (List.mem_flatten.mpr ⟨_,hl,perm.mem_iff.mpr (by simp)⟩))
    · exact eq
    · obtain ⟨_,_,_,s⟩ := h.previous r hj
      exact (no s).elim
    exact (no r).elim
  have sub : Sole (n.G.erase g) n.o j A := ⟨sole.out,fun _ e => sole.only _ (h.sub e)⟩
  have le := sub.bound h.chain ha
    (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (h.sub ha))
  have low := count_rewrite h.out only
  rw [k.degree (List.mem_append_left _ hj),h.no_row hj off,(refs_perm h.gates _).count_eq] at hd
  omega

end PairFlow

/-! ## Phases on the two direct ports of an isolated selector -/

def modeMask (θ ν δ ε : Bool) : Bool := if θ then δ else ν && δ && ε

structure ModePort (σ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (b : Bool) (f : Wiring) (j e : Nat) (θ ν ξ : Bool) : Prop where
  value : ∀ {x δ ε}, mode σ (a q) (a i) b δ ε x → (θ = true → ε = false) →
    n.v x e = xor ξ (xor (modeMask θ ν δ ε) (signBit σ x (a j)))
  first : θ = true → ∃ t, StartFeed n f q j t
  second : ν = true → Continuation g (n.G.erase g) f j
  old : θ = false → ν = false → e = j

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem signed (hj : j ∈ k.X) :
    ∃ ξ, ∀ x, σ.Dom x → n.v x j = xor ξ (signBit σ x (a j)) := by
  obtain ⟨β,eq⟩ := (h.reads _ (h.old hj).1).2.phase
  exact ⟨xor β (σ.sign (a j)),fun x hx => by
    rw [show n.v x j = xor β (x (a j)) from eq x hx]
    simp [signBit,xorDir]⟩

theorem phase_input (hr : e ∈ refs (n.G.erase g) n.o) (ej : f e = some j)
    (hj : j ∈ k.X) (hu : Unforced σ (a j)) :
    ∃ θ ν ξ, ModePort σ n a q i g b f j e θ ν ξ := by
  obtain ⟨β,bit⟩ := h.signed hj
  obtain ⟨α,pq⟩ := h.prim.same.phase
  have pq' (x) (hx : σ.Dom x) : n.v x q = xor α (x (a q)) := pq x hx
  have shifted (feed : ∃ t, StartFeed n f q j t)
      (step : ∃ ρ : Bool, ∀ x δ, mode σ (a q) (a i) b δ false x →
        n.v x e = xor ρ (xor (n.v x q) (n.v x j))) :
      ∃ θ ν ξ, ModePort σ n a q i g b f j e θ ν ξ := by
    obtain ⟨ρ,ph⟩ := step
    refine ⟨true,false,xor ρ (xor α (xor b β)),?_,fun _ => feed,by simp,by simp⟩
    intro x δ ε hx fe
    obtain rfl := fe rfl
    rw [ph _ _ hx,pq' _ hx.1,hx.2.1,bit _ hx.1]
    simp [modeMask,Bool.xor_comm,Bool.xor_left_comm]
  rcases h.source hr ej with ⟨hv,_⟩|⟨_,hd⟩|⟨A,t,rfl,s⟩|⟨A,t,rfl,s⟩
  · rcases (h.inlet hv hr ej).2.1 with rfl|⟨r,hR,pe⟩
    · exact ⟨false,false,β,fun {_ _ _} hx _ => by simp [modeMask,bit _ hx.1],
        by simp,by simp,fun _ _ => rfl⟩
    obtain ⟨ρ,ph⟩ := (h.fit.run.row_xor hR (pe.trans (List.Perm.swap _ _ _))).phase
    exact shifted ⟨_,.inr ⟨_,hR,pe⟩⟩ ⟨ρ,fun _ _ hx => ph _ hx.1⟩
  · exact (h.eq.opt.run.chain.sep (List.mem_append_left _ hj) hd).elim
  · have feed : StartFeed n f q j A.dst :=
      .inl ⟨ej,A,h.sub s.gate,rfl,s.mark,
        s.arg.elim (fun e => .inl (e ▸ s.send)) (fun e => .inr (e ▸ s.send))⟩
    apply shifted ⟨_,feed⟩
    obtain ⟨C,u,rfl,r⟩ := h.previous s hj
    have second := h.second s.gate s.mark
    obtain rfl := (h.entry r hj).resolve_right (by
      rintro ⟨L,hl,el⟩;exact second.2.1 (List.mem_flatten.mpr ⟨_,hl,el.mem_iff.mpr (by simp)⟩))
    obtain ⟨D,sub,pass⟩ := h.on_zero r
    obtain ⟨l,hl⟩ := pass.phase
    obtain ⟨z,hz⟩ := (Box.xor_same (h.fit.run.sound _ (h.sub s.gate)) second.1
      s.mark s.arg s.ne).phase
    refine ⟨xor z l,fun x d hx => ?_⟩
    have := hl x (sub _ _ hx)
    simp only [Net.port,wire] at this
    simpa [wire,this,Bool.xor_left_comm,Bool.xor_comm] using hz _ hx.1
  rcases h.entry s hj with rfl|⟨L,hl,eq⟩
  · obtain ⟨z,hz⟩ := (h.direct_xor s hj hu).phase
    obtain ⟨d,hd⟩ := h.mode_value
    refine ⟨false,true,xor z (xor d β),?_,by simp,fun _ => s.reader,by simp⟩
    intro x δ ε hx _
    simpa [Net.port,wire,hd hx,bit _ hx.1,modeMask,Bool.xor_left_comm,Bool.xor_comm] using hz _ hx.1
  apply shifted ⟨_,.inr ⟨_,hl,eq⟩⟩
  obtain ⟨D,sub,pass⟩ := h.on_zero s
  obtain ⟨l,step⟩ := pass.phase
  obtain ⟨z,hz⟩ := (h.fit.run.row_xor hl (eq.trans (List.Perm.swap _ _ _))).phase
  refine ⟨xor l z,fun x d hx => ?_⟩
  have := hz x hx.1
  simp only [Net.port,wire] at this
  simpa [Net.port,wire,this] using step _ (sub _ _ hx)

end PairFlow

/-! ## Blocking both selector outputs tests the relative phase of their primaries -/

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem stop_at (ha : A ∈ k.G) (ac : A.conj = true)
    (hj : j ∈ k.X) (aj : A.reads j) (hu : Unforced σ (a j)) :
    ∃ θ ν ξ, (∃ t, ∀ {x δ ε}, mode σ (a q) (a i) b δ ε x → (θ = true → ε = false) →
      signBit σ x (a j) = xor ξ (modeMask θ ν δ ε) → n.v x A.dst = t) ∧
        (θ = true → ∃ t, StartFeed n f q j t) ∧
        (ν = true → Continuation g (n.G.erase g) f j) ∧
        (θ = false → ν = false → k.d j ≠ 2) := by
  obtain ⟨C,hc,im⟩ := h.lift ha
  obtain ⟨e,ce,ej⟩ := Box.reads.preimage im aj
  obtain ⟨t,ct,ne⟩ := h.partner_input (h.sub hc) ce
  obtain ⟨θ,ν,ξ,port⟩ := h.phase_input (ce.refs hc _) ej hj hu
  obtain ⟨_,_,dst,conj⟩ := Box.of_image im
  obtain ⟨d,r,s,ph⟩ := Box.and_phases (h.fit.run.sound _ (h.sub hc)) (conj.trans ac) ce ct ne.symm
  refine ⟨θ,ν,xor d ξ,⟨s,?_⟩,port.first,port.second,fun l r hd =>
    h.gained hc im (conj.trans ac) hj hd hu ((port.old l r) ▸ ce)⟩
  intro x δ ε hx on bit
  rw [← dst,ph _ hx.1,port.value hx on,bit]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem meet_selector (sel : ClosedSelector τ k a u j w c e A B) : a i ∈ [u,a w,a c,a j] := by
  apply Classical.byContradiction
  intro miss
  have un {l} := h.unforced (e := l) sel.group miss
  obtain ⟨t,r,d,⟨s,st⟩,ft,fr,old⟩ := h.stop_at sel.gate sel.first sel.input sel.arg (un (by simp))
  obtain ⟨t',r',d',⟨s',st'⟩,ft',fr',_⟩ := h.stop_at sel.other sel.second sel.right sel.partner
    (un (by simp))
  have same (δ ε) (on : t = true → ε = false) (on' : t' = true → ε = false) :
      xor d (modeMask t r δ ε) = xor d' (modeMask t' r' δ ε) := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,y,hx,hy,rest,xc,yc,xj,yj,diff⟩ := h.sensitive sel.group miss δ ε
      (xor d' (modeMask t' r' δ ε))
    have opp := Bool.eq_not_of_ne ne
    obtain ⟨_,ph⟩ := h.mode_value
    exact diff (h.observe sel.outputs hx.1 hy.1 rest (hx.2.1.trans hy.2.1.symm)
      ((ph hx).trans (ph hy).symm)
      ((st hx on (xj.trans opp.symm)).trans (st hy on (yj.trans opp.symm)).symm)
      ((st' hx on' xc).trans (st' hy on' yc).symm))
  have base := same false false (by simp) (by simp)
  have first := same true false (by simp) (by simp)
  have eq : d = d' := by simpa [modeMask] using base
  subst d'
  have et : t = t' := by simpa [modeMask] using first
  subst t'
  have ot : t = false := Bool.eq_false_iff.mpr fun e => by
    obtain ⟨_,hs⟩ := ft e
    obtain ⟨_,hs'⟩ := ft' e
    exact sel.qj (h.unique_start sel.input sel.right hs hs').1
  subst t
  have er : r = r' := by simpa [modeMask] using same true true (by simp) (by simp)
  subst r'
  have or' : r = false := Bool.eq_false_iff.mpr (fun e => sel.qj (h.only (fr e) (fr' e)))
  exact old rfl or' sel.twice

theorem meet (hf : Fragment τ k a X A B) : a i ∈ X := by
  cases hf with
  | four pf => exact h.meet_four pf
  | selector sel => exact h.meet_selector sel
  | pair sh ne sole _ => exact h.meet_pair sh ne sole

theorem signs_five (hf : Fragment τ k a X A B) :
    ∃ W, FiveSigns σ τ X W (a q) (a i) (!(xor (σ.sign (a q)) b)) := by
  have hit := h.meet hf
  cases hf with
  | four pf => exact h.five pf.group hit
  | selector sel => exact h.five sel.group hit
  | pair sh _ _ _ => exact h.five sh.group hit

end PairFlow

#print axioms PairFlow.signs_five

end KnuthNet
