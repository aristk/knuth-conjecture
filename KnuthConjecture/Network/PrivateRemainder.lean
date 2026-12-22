import KnuthConjecture.Network.ActiveMask

set_option autoImplicit false

/-! # Removing two private inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n k : Net} {x y z : Bits} {q i p : Nat} {b : Bool}
    {f : Wiring} {g : Box} {e : Nat} {δ ε : Bool}

def partnerBit (σ : State145) (u w : Nat) (b : Bool) : Bool := xor (σ.sign w) (xor (σ.sign u) b)

namespace PairProjection
variable (h : PairProjection σ τ n a q i g p b k f)
include h

theorem in_section : a i ∈ τ.Re :=
  (h.cut.real _).mpr ⟨h.read_real (List.mem_map_of_mem h.other),h.real_ne h.other h.ne.symm⟩

theorem swap : ∃ η p₂, ExactBlock σ η n a i p₂ (partnerBit σ (a q) (a i) b) ∧
    Fixed η.Dom (n.port g.dst) ∧ TriangleFree η := by
  obtain ⟨_,η,p',d,hd,hf,free⟩ := h.paired h.other h.prim.input h.ne.symm h.gate h.conj h.partner h.arg
  have eq : partnerBit σ (a q) (a i) b = d := by
    unfold partnerBit
    rw [h.sign_q.unique (hd.sign free)]
    simp
  rw [eq]
  exact ⟨_,_,hd,hf,free⟩

theorem translate : FlipPair σ (a q) (a i) := by
  obtain ⟨_,_,bl,_,hf⟩ := h.swap
  exact h.sign_q.pair (bl.sign hf) (h.real_ne h.other h.ne.symm).symm

theorem perm : σ.Re.Perm (a q :: τ.Re) := by
  have off : a q ∉ τ.Re := fun e => ((h.cut.real _).mp e).2 rfl
  have nd := List.nodup_cons.mpr ⟨off,h.cut.clean.normal.Renodup⟩
  apply List.perm_iff_count.mpr
  intro l
  have eq : l ∈ σ.Re ↔ l ∈ a q :: τ.Re := by
    rw [List.mem_cons,h.cut.real]
    exact ⟨fun e => Classical.or_iff_not_imp_left.mpr fun ne => ⟨e,ne⟩,
      fun hm => hm.elim (fun eq => eq.symm ▸ h.prim.real) And.left⟩
  rw [h.inst.normal.Renodup.count,nd.count]
  simp [eq]

theorem outside (hu : e ∈ τ.Re.erase (a i)) : e ∈ σ.Re ∧ e ≠ a q ∧ e ≠ a i := by
  obtain ⟨ne,he⟩ := (List.Nodup.mem_erase_iff h.cut.clean.normal.Renodup).mp hu
  exact ⟨((h.cut.real _).mp he).1,((h.cut.real _).mp he).2,ne⟩

theorem external (hl : e ∈ n.X) (nq : e ≠ q) (ni : e ≠ i) : a e ∈ τ.Re.erase (a i) :=
  (List.Nodup.mem_erase_iff h.cut.clean.normal.Renodup).mpr
    ⟨fun eq => ni (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hl h.other eq),
      (h.cut.real _).mpr ⟨h.read_real (List.mem_map_of_mem hl),h.real_ne hl nq⟩⟩

theorem turn (hx : σ.Dom x) :
    ∃ z, σ.Dom z ∧ z (a q) = !(x (a q)) ∧ z (a i) = !(x (a i)) ∧
      ∀ e ∈ τ.Re.erase (a i), z e = x e := by
  obtain ⟨u,hu,uq,ui,rest⟩ := h.translate
  refine ⟨_,dom_translate hx hu,by simp [xorDir,uq],by simp [xorDir,ui],?_⟩
  intro e he
  obtain ⟨hm,nq,ni⟩ := h.outside he
  simp [xorDir,rest _ hm nq ni]

theorem complement_on (hx : τ.Dom x) :
    ∃ z, τ.Dom z ∧ target σ x = target σ z ∧ ∀ l ∈ τ.Re, z l = !(x l) := by
  obtain ⟨z,hz,eq,flip⟩ := complement (inst11_of_inst37 h.cut.clean) h.balanced hx
  exact ⟨_,hz,(sub_target h.fit.inst h.face.sub).symm.agree hx hz eq,flip⟩

theorem choose_pair (hx : τ.Dom x) : ∃ u v, τ.Dom u ∧ u (a i) = partnerBit σ (a q) (a i) b ∧
    ∀ l ∈ τ.Re, u l = xor (x l) v := by
  by_cases e : x (a i) = partnerBit σ (a q) (a i) b
  · exact ⟨x,false,hx,e,fun _ _ => by simp⟩
  obtain ⟨z,hz,_,flip⟩ := h.complement_on hx
  exact ⟨_,true,hz,by rw [flip _ h.in_section,Bool.eq_not_of_ne e];simp,fun _ hm => by simp [flip _ hm]⟩

theorem literal (ph : ∀ x, σ.Dom x → n.v x g.dst =
    xor δ (xor b (x (a q)) && xor ε (n.v x i))) (hx : σ.Dom x) :
    xor ε (n.v x i) = xor (partnerBit σ (a q) (a i) b) (x (a i)) := by
  obtain ⟨η,_,bl,fix,hf⟩ := h.swap
  obtain ⟨z,hz,_,flip⟩ := complement (inst11_of_inst37 bl.cut.clean)
    (bl.aligned.balanced bl.cut.clean hf) (base η)
  obtain ⟨u,hu⟩ := (h.reads _ h.other).2.phase
  have act (x) (hx : σ.Dom x) : xor ε (n.v x i) = xor (xor ε u) (x (a i)) := by
    rw [show n.v x i = xor u (x (a i)) from hu x hx,Bool.xor_assoc]
  rw [act _ hx]
  congr 1
  apply bxor_false145
  apply Bool.eq_false_iff.mpr
  intro on
  have he : n.v η.x0 g.dst = n.v z g.dst := fix.eq (base _) hz
  have tx : η.x0 (a i) = partnerBit σ (a q) (a i) b := ((bl.face.dom _).mp (base η)).2
  have ty : z (a i) = partnerBit σ (a q) (a i) b := ((bl.face.dom _).mp hz).2
  have h₀ := bl.face.sub.dom _ (base η)
  have h₁ := bl.face.sub.dom _ hz
  have mem := (bl.cut.real _).mpr ⟨h.prim.real,(h.real_ne h.other h.ne.symm).symm⟩
  rw [ph _ h₀,ph _ h₁,act _ h₀,act _ h₁,tx,ty,on,Bool.and_true,Bool.and_true,flip _ mem] at he
  simp at he

end PairProjection

/-! ## Deleting a pair of private signs without further loss of rank -/

namespace PairProjection
variable (h : PairProjection σ τ n a q i g p b k f)
include h

theorem coordinates (one : n.d q = 1) : Coordinates τ (τ.Re.erase (a i)) := by
  have sub : k.X.map a ⊆ τ.Re.erase (a i) := by
    rcases h.form with ⟨two,_⟩|⟨_,_,_,_,join,pr⟩
    · omega
    intro l hl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hl
    obtain ⟨hm,ne⟩ := pr.primary he
    obtain ⟨hx,nq,ni⟩ := join.old hm ne.symm
    exact h.external hx nq ni
  have all := Coordinates.real h.cut.clean
  refine ⟨all.nd.erase _,?_,fun _ e => all.nz _ (List.mem_of_mem_erase e),
    fun _ e _ e' => all.sep _ (List.mem_of_mem_erase e) _ (List.mem_of_mem_erase e')⟩
  intro z hz ho
  have dom := dom_translate (base τ) hz
  have eq := h.eq.separates _ (base τ) _ dom (fun l hl =>
    (h.eq.reads _ hl).2.agree (base τ) dom (by
      simp [coord,xorDir,ho _ (sub (List.mem_map_of_mem hl))]))
  funext t
  exact Bool.xor_right_inj.mp ((congrFun eq.symm t).trans (Bool.xor_false _).symm)

theorem terms (x : Bits) :
    (σ.Re.map (term σ x)).sum = term σ x (a q) + term σ x (a i) +
      ((τ.Re.erase (a i)).map (term σ x)).sum := by
  rw [sum_map_perm_int145 _ (h.perm.trans ((List.perm_cons_erase h.in_section).cons _))]
  simp [Int.add_assoc]

theorem blocked_terms (hx : τ.Dom x) (hi : x (a i) = partnerBit σ (a q) (a i) b) :
    term σ x (a q) = signZ (xor (σ.sign (a q)) b) ∧
    term σ x (a i) = signZ (xor (σ.sign (a q)) b) := by
  have hq : x (a q) = b := ((h.face.dom _).mp hx).2
  simp [term,signBit,xorDir,hq,hi,partnerBit]

omit h in
theorem active_terms (hq : z (a q) = !b) (hi : z (a i) = !(partnerBit σ (a q) (a i) b)) :
    term σ z (a q) = -signZ (xor (σ.sign (a q)) b) ∧
    term σ z (a i) = -signZ (xor (σ.sign (a q)) b) := by
  have id (a d : Bool) : signZ (xor a (!d)) = -signZ (xor a d) := by
    rw [Bool.xor_not,signZ_not]
  simp only [term,signBit,xorDir,hq,hi,id]
  simp [partnerBit]

theorem activated (hq : z (a q) = !b) (hi : z (a i) = !(partnerBit σ (a q) (a i) b)) :
    target σ z = true ↔ ((τ.Re.erase (a i)).map (term σ z)).sum % 3 = 0 := by
  have ht := active_terms hq hi
  rw [target_iff h.fit.inst,h.terms,ht.1,ht.2]
  have := h.sign_q.bias_eq
  omega

theorem reduced (one : n.d q = 1) :
    ∃ ρ, Presents τ ρ (τ.Re.erase (a i)) σ.sign 0 ∧ phi11 ρ = phi11 σ - 2 := by
  obtain ⟨ρ,pr⟩ := (h.coordinates one).present (inst11_of_inst37 h.cut.clean) σ.sign 0
  refine ⟨_,pr,?_⟩
  have len := (List.perm_cons_erase h.in_section).length_eq
  simp only [List.length_cons] at len
  have fee := h.cut.price
  rw [phi11,h.cut.clean.noAux] at fee
  rw [pr.phi]
  omega

theorem sample_pair (pr : Presents τ ρ (τ.Re.erase (a i)) σ.sign 0) :
    ∃ (χ : Bits → Bits) (s : Sig), ∀ x, ρ.Dom x →
    σ.Dom (χ x) ∧ χ x (a q) = !b ∧ χ x (a i) = !(partnerBit σ (a q) (a i) b) ∧
    (∀ e ∈ τ.Re.erase (a i), χ x e = xor (x e) (s x)) ∧
    target ρ x = target σ (χ x) := by
  have ex (x : Bits) : ∃ z d, ρ.Dom x → σ.Dom z ∧ z (a q) = !b ∧
      z (a i) = !(partnerBit σ (a q) (a i) b) ∧
      (∀ e ∈ τ.Re.erase (a i), z e = xor (x e) d) ∧ target ρ x = target σ z := by
    by_cases hx : ρ.Dom x
    · obtain ⟨u,d,hu,hi,hx'⟩ := h.choose_pair ((pr.points _).mp hx)
      have qu : u (a q) = b := ((h.face.dom _).mp hu).2
      obtain ⟨z,hz,hq,he,same⟩ := h.turn (h.face.sub.dom _ hu)
      rw [qu] at hq
      rw [hi] at he
      have flip (e) (hm : e ∈ τ.Re.erase (a i)) : z e = xor (x e) d :=
        (same _ hm).trans (hx' _ (List.mem_of_mem_erase hm))
      refine ⟨_,_,fun _ => ⟨hz,hq,he,flip,?_⟩⟩
      rw [Bool.eq_iff_iff,pr.test,h.activated hq he,Int.zero_add]
      change ((τ.Re.erase (a i)).map (term σ x)).sum % 3 = 0 ↔ _
      cases d
      · have eq : (τ.Re.erase (a i)).map (term σ z) = (τ.Re.erase (a i)).map (term σ x) :=
          List.map_congr_left (fun _ hm => by simp [term,signBit,xorDir,flip _ hm])
        rw [eq]
      rw [opposite_sum (x := x) (y := z) (fun _ hm => by simp [flip _ hm])]
      omega
    exact ⟨x,false,fun e => (hx e).elim⟩
  exact ⟨fun x => Classical.choose (ex x),fun x => Classical.choose (Classical.choose_spec (ex x)),
    fun x => Classical.choose_spec (Classical.choose_spec (ex x))⟩

end PairProjection

/-! ## A fully labelled tail would compute the remainder too cheaply -/

namespace PairLabels
variable (h : PairLabels σ τ n a q i g p b k f y)
include h

theorem private_tail (one : n.d q = 1)
    (valid : ∀ C ∈ n.G, C ≠ g → C.valid (faceLabel τ n y)) : False := by
  obtain ⟨ρ,pr,fee⟩ := h.reduced one
  obtain ⟨χ,s,hs⟩ := h.sample_pair pr
  obtain ⟨m,l,r,F,run,basic,join,proj⟩ := (h.single_use one).project
  have sub (x) (hx : ρ.Dom x) := (hs x hx).1
  let v := adjust n.v (faceLabel τ n y) χ s
  let m' := {m with v := v}
  have run' : Runs ρ.Dom (target ρ) m' := by
    refine ⟨run.lin,?_,run.wide,run.chain,?_,?_⟩
    · change Holds ρ.Dom v m.R
      rw [join.rows]
      intro r hr
      obtain ⟨d,hd⟩ := h.fit.run.holds r hr
      refine ⟨d,fun x hx => ?_⟩
      have eq : parityOver r (n.v (χ x)) = d := hd _ (sub _ hx)
      unfold par v adjust
      cases s x <;> simp [parityOver_xor,h.zeros hr,eq]
    · intro C hc
      have ne : C ≠ g := by rintro rfl;exact
        (List.nodup_cons.mp (join.prog.nodup_iff.mp h.fit.run.chain.gates_nd)).1 hc
      have hm := join.prog.mem_iff.mpr (List.mem_cons_of_mem _ hc)
      exact (valid _ hm ne).adjusted (e := id) (c := s)
        (Box.sampled (h.fit.run.sound _ hm) sub) (fun _ hx => hx)
    have he : m'.port m'.o = n.port n.o ∘ χ := by
      funext x;simp [m',v,Net.port,wire,adjust,h.output,join.out]
    rw [he]
    exact (Same.of_eq (fun _ hx => (hs _ hx).2.2.2.2)).trans (h.fit.run.result.sample sub)
  have fixed : Fixed ρ.Dom (m'.port g.dst) := by
    obtain ⟨δ,ε,ph⟩ := h.transmission
    refine ⟨xor δ true,fun x hx => ?_⟩
    obtain ⟨hz,hq,hi,_⟩ := hs x hx
    change xor (n.v (χ x) g.dst) (s x && faceLabel τ n y g.dst) = _
    rw [ph _ hz,h.literal ph hz,hq,hi,h.zero_gate]
    simp
  have high := h.big
  have nc := nonconstant (pr.clean (by omega)) (by omega)
  have input : g.dst ∈ m.X := by simp [join.inputs]
  obtain ⟨k',hk,hx,hv,hp⟩ := run'.used_fixed nc input (basic.used _ input) fixed
    (fun _ e => (single_width basic _ _ e).1)
  have read : Reads ρ k' a := by
    intro l hl
    obtain ⟨hm,ne⟩ := mem_omit.mp (hx hl)
    obtain ⟨hl,nq,ni⟩ := join.old hm (by simpa using ne)
    have real := h.external hl nq ni
    refine ⟨pr.names.symm ▸ real,?_⟩
    rw [Net.port,hv]
    obtain ⟨u,hu⟩ := (h.reads _ hl).2.phase
    apply Same.of_phase (b := u)
    intro x hxx
    have eq : n.v (χ x) l = xor u (χ x (a l)) := hu _ (sub _ hxx)
    simp [m',v,wire,adjust,h.flip l hl nq,eq,(hs _ hxx).2.2.2.1 _ real,coord]
  have rank := pr.rank
  have := h.cut.rank
  have := join.price
  have := h.price
  have := h.lowerIH.large (read.fit pr.inst hk) (by omega) (by omega)
  change k'.price + 2 ≤ m.price at hp
  omega

end PairLabels

end KnuthNet
