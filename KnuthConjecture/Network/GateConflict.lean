import KnuthConjecture.Network.GateShadow

set_option autoImplicit false

/-! # Disjoint motions of two lifted triangles -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m : Net} {x y z : Bits} {Y P Q T Z : List Nat}
    {R S : Rows} {q i j p : Nat} {t : Sig} {b : Bool} {d : Nat → Nat} {f : Wiring} {g : Box}
    {u e : Nat} {W : List Nat} {D : Domain} {l : Net} {V : List Nat} {α : Int} {d₀ : Nat} {F : Int}

theorem independent_pair {D : Domain} (hi : Inst37 σ) (ht : Inst37 ρ) (hs : Sub σ ρ)
    (old : ρ.Re ⊆ σ.Re) (hd : Direct ρ u i j) (one : SingleSign σ ρ u ∨ SingleSign σ ρ i)
    (hz : ∀ z, D z → Shift ρ z) (hp : ∀ z, PairMove ρ u i j z → D z) :
    ∃ p, IndependentSign σ D p := by
  obtain ⟨x,hx,_⟩ := hd.left_motion
  obtain ⟨y,hy,_⟩ := hd.swap.left_motion
  have ha := hp x (.inl hx)
  have hb := hp y (.inr hy)
  have yi := hy.rest i hd.mobile.real.2.1 hd.mobile.distinct.2.2 hd.mobile.distinct.1
  rcases one with one | one
  · refine ⟨u,independent_of_shifts hi ht hs old hd.mobile.real.1 one hz ⟨_,ha,hx.second⟩ ?_⟩
    intro l hl ne
    by_cases eq : l = i
    · exact ⟨_,hb,by simp [eq,hy.second,yi]⟩
    exact ⟨_,ha,by simp [hx.second,hx.rest _ hl eq ne]⟩
  refine ⟨i,independent_of_shifts hi ht hs old hd.mobile.real.2.1 one hz ⟨_,ha,hx.first⟩ ?_⟩
  intro l hl ne
  by_cases eq : l = u
  · exact ⟨_,hb,by simp [eq,hy.second,yi]⟩
  exact ⟨_,ha,by simp [hx.first,hx.rest _ hl ne eq]⟩

theorem Multi.second (h : Multi σ ρ t F W) (sh : Shadow σ ρ n a m d f)
    (fee : phi11 ρ = (m.price : Int) + 6) (p q : Nat) :
    ∃ l ∈ W, l ≠ q ∧ ∃ u i j, Mounted ρ m d u i j ∧ Matched σ ρ t l [u,d i,d j] ∧
      p ∉ [u,d i,d j] := by
  by_cases bad : ∃ l ∈ W, ∃ u i j, Mounted ρ m d u i j ∧ Matched σ ρ t l [u,d i,d j] ∧
      p ∈ [u,d i,d j]
  · obtain ⟨l,hl,u,i,j,hm,hr,hp⟩ := bad
    obtain ⟨r,he,ne,ne'⟩ := third_of_large h.fixed.nd h.many q l
    obtain ⟨u',i',j',hm',hr'⟩ := h.seat sh fee he
    exact ⟨_,he,ne,_,_,_,hm',hr',h.disjoint hl he ne'.symm hr hr' hm.direct hp⟩
  obtain ⟨r,he,ne,_⟩ := third_of_large h.fixed.nd h.many q q
  obtain ⟨u,i,j,hm,hr⟩ := h.seat sh fee he
  exact ⟨_,he,ne,_,_,_,hm,hr,fun hp => bad ⟨_,he,_,_,_,hm,hr,hp⟩⟩

namespace GateShadow
variable (h : GateShadow σ ρ n a m d f q g e)
include h

theorem except_sign (hh : Multi σ ρ t F W) (p : Nat)
    (hp : ∃ D : List Nat, D.length ≤ 1 ∧ Protected σ ρ n.v n.X m.X (p::D))
    (allowed : ∀ l ∈ W, ∀ {u i j}, Mounted ρ m d u i j →
      Matched σ ρ t l [u,d i,d j] → p ∉ [u,d i,d j] →
      ∀ z, PairMove ρ u (d i) (d j) z → Permitted σ ρ n m d f p z) : False := by
  obtain ⟨D,len,pr⟩ := hp
  obtain ⟨l,hl,u,i,j,hm,hr,away⟩ := hh.avoids h.toShadow h.fee
    (D := p::D) (by simp;omega)
  have avoid : p ∉ [u,d i,d j] := fun e => away p e List.mem_cons_self
  have safe (v) (hv : v ∈ [u,d i,d j]) : v ∉ p::D := away v hv
  have un := h.unread pr (hr.rel.real _ List.mem_cons_self) (safe _ List.mem_cons_self) hm.unread
  have one : Singles σ ρ [u,d i,d j] := fun _ he => h.single_sign pr (hr.rel.real _ he) (safe _ he)
  have good := allowed _ hl hm hr avoid
  have first := Permitted.ready hm avoid good
  have second := Permitted.ready hm.swap (p := p) (by simp at avoid ⊢;grind)
    (fun z hz => good _ hz.swap)
  obtain ⟨r,he,ne,w,l₁,l₂,hk,hs,miss⟩ := hh.second h.toShadow h.fee p l
  have ok := allowed _ he hk hs miss
  have rest (i) (hi : i ∈ [w,d l₁,d l₂]) (hn : i ∉ D) : i ∉ p::D :=
    fun e => hn ((List.mem_cons.mp e).resolve_left (fun f => miss (f ▸ hi)))
  have one' : SingleSign σ ρ w ∨ SingleSign σ ρ (d l₁) := by
    by_cases hd : w ∈ D
    · have nd : d l₁ ∉ D := by
        intro h'
        have := nodup_length_le145 [w,d l₁] D (by simp [hk.direct.mobile.distinct.1.symm])
          (by simp [h',hd])
        simp at this
        omega
      exact .inr (h.single_sign pr hk.direct.mobile.real.2.1 (rest _ (by simp) nd))
    exact .inl (h.single_sign pr hk.direct.mobile.real.1 (rest _ (by simp) hd))
  have moves (z) (hz : PairMove ρ w (d l₁) (d l₂) z) : SideShift σ ρ n d f u i j z := by
    have hc := ok z hz
    have eq (s) (e : s ∈ [u,d i,d j]) := hz.support.2 _ (hr.rel.real _ e)
      (hh.disjoint hl he ne.symm hr hs hm.direct e)
    exact ⟨hz.support.1,hc.quiet _ hm.left (fun h => avoid (by simp [h])) (eq _ (by simp)),
      hc.quiet _ hm.right (fun h => avoid (by simp [h])) (eq _ (by simp)),eq⟩
  obtain ⟨v,hv⟩ := independent_pair h.inst h.clean hh.sub hh.old hk.direct one'
    (fun _ hz => hz.1) moves
  obtain ⟨x,y,A,l₃,l₄,hs⟩ := h.lit hh.sub hh.old hm un one first second hv
  obtain ⟨η,V,_,_,_,_,hc,_⟩ := hs.conditional h.pack
  exact h.no_conditional h.pack hc

theorem conflict (hh : Multi σ ρ t F W) (hp : Limited σ ρ n.v n.X m.X 1)
    (p : Nat) (allowed : ∀ l ∈ W, ∀ {u i j}, Mounted ρ m d u i j →
      Matched σ ρ t l [u,d i,d j] → p ∉ [u,d i,d j] →
      ∀ z, PairMove ρ u (d i) (d j) z → Permitted σ ρ n m d f p z) : False := by
  obtain ⟨D,len,pr⟩ := hp
  exact h.except_sign hh p ⟨D,len,fun i hi hn => pr i hi (fun e => hn
    (List.mem_cons_of_mem _ e))⟩ allowed

theorem internal (hh : Multi σ ρ t F W) (hp : Limited σ ρ n.v n.X m.X 1)
    (he : e ∉ n.P) : False := by
  obtain ⟨p,hp'⟩ := h.nonlinear he
  apply h.conflict hh hp p
  intro l hl u i j hm hr miss z hz
  exact hp' _ hz.support.1 (fun e => hz.support.2 _ e miss)

end GateShadow

/-! ## Disjoint motions of two mounted triangles -/

/-- A motion changing just one of the two read signs in a matched triangle. -/
def MatchedMotion (ρ : State145) (m : Net) (d : Nat → Nat) (u : Nat) (z : Bits) : Prop :=
  ∃ i j, Mounted ρ m d u i j ∧ Motion ρ (fun _ => false) (d i) u z

theorem MatchedMotion.pair (hm : Mounted ρ m d u i j)
    (hz : PairMove ρ u (d i) (d j) z) : MatchedMotion ρ m d u z := by
  rcases hz with h | h
  · exact ⟨_,_,hm,h⟩
  exact ⟨_,_,hm.swap,h⟩

theorem MatchedMotion.shift (hz : MatchedMotion ρ m d p z) : Shift ρ z := by
  obtain ⟨_,_,_,hz⟩ := hz
  exact hz.shift

namespace Shadow
variable (h : Shadow σ ρ n a m d f)
include h

theorem trial_quiet (hz : MatchedMotion ρ m d p z) :
    QuietOn n.v ρ.x0 (xorDir ρ.x0 z) m.R.flatten := by
  obtain ⟨i,j,hm,hz⟩ := hz
  obtain ⟨A,ha,_,ai,_⟩ := hm.shared
  have nr := (Net.private_reader hm.left hm.first ha ai).1
  have hx := base ρ
  have hy := dom_translate hx hz.shift
  rw [← h.value]
  intro l hl
  refine h.optimal.run.other_wires hm.left nr hx hy ?_ _ (h.optimal.run.lin.rows _ hl)
    (fun e => nr (e ▸ hl))
  intro l hl ne
  have sep : d l ≠ d i := fun e => ne (h.reads'.injective h.optimal
    (nonconstant h.clean (by have := h.high;omega)) hl hm.left e)
  have diff : d l ≠ p := fun e => hm.unread (List.mem_map.mpr ⟨_,hl,e⟩)
  have eq := hz.rest (d l) (real_of_mem h.clean (h.reads' _ hl).1) sep diff
  exact (h.reads' l hl).2.agree hx hy (by simp [coord,xorDir,eq])

theorem trial_single (hs : Sub σ ρ) (hp : Limited σ ρ n.v n.X m.X 0)
    (hz : MatchedMotion ρ m d p z) : SingleChange n.v n.X ρ.x0 (xorDir ρ.x0 z) := by
  obtain ⟨i,j,hm,hz⟩ := hz
  obtain ⟨D,len,pr⟩ := hp
  have nil : D = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst D
  have hu := h.single_sign pr hm.direct.mobile.real.1 (by simp)
  have hi := h.single_sign pr hm.direct.mobile.real.2.1 (by simp)
  have miss := h.unread pr hm.direct.mobile.real.1 (by simp) hm.unread
  have lift := reflect_motion h.inst h.clean hs hi hu hz
  have name (l) (hl : l ∈ n.X) (he : n.v ρ.x0 l ≠ n.v (xorDir ρ.x0 z) l) : a l = d i := by
    apply Classical.byContradiction
    intro ne
    have eq := lift.rest _ (h.read_real (List.mem_map_of_mem hl)) ne
      (fun e => miss (List.mem_map.mpr ⟨_,hl,e⟩))
    exact he ((h.reads _ hl).2.agree (h.sub _ (base ρ)) (h.sub _ (dom_translate (base ρ) hz.shift))
      (by simp [coord,xorDir,eq]))
  intro l hl r hr left right
  exact h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hl hr
    ((name _ hl left).trans (name _ hr right).symm)

theorem trials (hh : Sub σ ρ) (ne : p ≠ q)
    (hx : MatchedMotion ρ m d p x) (hy : MatchedMotion ρ m d q y) :
    DisjointChange n.v n.X ρ.x0 (xorDir ρ.x0 x) (xorDir ρ.x0 y) := by
  obtain ⟨i,j,hm,hx⟩ := hx
  obtain ⟨l,r,hk,hy⟩ := hy
  intro c hc
  have eq (z) (hz : Shift ρ z) (e : z (a c) = false) : n.v ρ.x0 c = n.v (xorDir ρ.x0 z) c :=
    (h.reads _ hc).2.agree (h.sub _ (base ρ)) (h.sub _ (dom_translate (base ρ) hz))
      (by simp [coord,xorDir,e])
  rcases sign_or_fixed hh h.inst h.clean (h.read_real (List.mem_map_of_mem hc))
    with hf | ⟨b,hb,he⟩
  · exact .inl (eq x hx.shift (hx.shift.still hf))
  by_cases hit : b ∈ [p,d i,d j]
  · have miss : b ∉ [q,d l,d r] := by
      intro hv
      have perm := hm.direct.overlap h.clean hk.direct.rel hit hv
      have mem : p ∈ [q,d l,d r] := perm.mem_iff.mpr List.mem_cons_self
      rcases List.mem_cons.mp mem with eq | mem
      · exact ne eq
      apply hm.unread
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with e|e
      · exact List.mem_map.mpr ⟨_,hk.left,e.symm⟩
      exact List.mem_map.mpr ⟨_,hk.right,e.symm⟩
    exact .inr (eq y hy.shift ((he.shift_eq hy.shift).trans (hy.rest _ hb
      (fun e => miss (by simp [e])) (fun e => miss (by simp [e])))))
  exact .inl (eq x hx.shift ((he.shift_eq hx.shift).trans (hx.rest _ hb
    (fun e => hit (by simp [e])) (fun e => hit (by simp [e])))))

end Shadow

/-! ## One lost affine operand can affect at most one triangle -/

def Unshared (σ ρ : State145) (n m : Net) (d : Nat → Nat) (e : Nat) : Prop :=
  ∀ p q, p ≠ q → ∀ {x y}, MatchedMotion ρ m d p x →
    MatchedMotion ρ m d q y → Steady σ n x e ∨ Steady σ n y e

theorem Unshared.of_steady (hs : Unshared σ ρ n m d i)
    (he : ∀ z, Shift ρ z → Steady σ n z i → Steady σ n z e) :
    Unshared σ ρ n m d e :=
  fun _ _ ne _ _ hx hy => (hs _ _ ne hx hy).imp (he _ hx.shift) (he _ hy.shift)

namespace Shadow
variable (h : Shadow σ ρ n a m d f)
include h

theorem unshared (hh : Multi σ ρ t F W) (he : e ∈ n.U) (mem : e ∈ n.X ∨ e ∈ R.flatten)
    (hr : Recovery σ ρ n.v n.X Y R m.X Z S d₀)
    (test : RowTest ρ.Dom n.v m.X S m.R) : Unshared σ ρ n m d e := by
  intro p q ne x y hx hy
  have split := h.trials hh.sub ne hx hy
  have first := base ρ
  have left := dom_translate first hx.shift
  have right := dom_translate first hy.shift
  have same (z) (hz : Shift ρ z) (eq : n.v ρ.x0 e = n.v (xorDir ρ.x0 z) e) :=
    (h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ he).steady (hz.lift h.sub)
      (h.sub _ first) eq
  apply Or.imp (same _ hx.shift) (same _ hy.shift)
  rcases mem with he | he
  · exact split _ he
  have quiet : QuietRows n.v ρ.x0 (xorDir ρ.x0 x) (xorDir ρ.x0 y) m.R :=
    ⟨h.trial_quiet hx,h.trial_quiet hy⟩
  rcases hr with pass' | ⟨_,_,wide,zero,back⟩
  · have old := test.colors first left right (fun _ hi => split _ (h.inputs hi)) quiet.plain
    exact (pass' first left right split old).split he
  exact (back first left right split (h.trial_single hh.sub zero hx)
    (h.trial_single hh.sub zero hy) (test.back wide first left right quiet)).split he

end Shadow

namespace GateShadow
variable (h : GateShadow σ ρ n a m d f q g e)
include h

theorem affine (hh : Multi σ ρ t F W) (hp : Limited σ ρ n.v n.X m.X 1)
    (he : e ∈ n.U) (hs : Unshared σ ρ n m d e) : False := by
  have miss : e ∉ ids n.G := h.fit.run.chain.sep he
  have ok {l z} (hm : MatchedMotion ρ m d l z) (p)
      (hf : Steady σ n z e) : Permitted σ ρ n m d f p z :=
    h.permit (h.clear hm.shift hf) (fun _ _ _ => h.private_of (fun e => (miss e).elim))
  by_cases bad : ∃ l z, MatchedMotion ρ m d l z ∧ ¬Steady σ n z e
  · obtain ⟨l,z,hz,hn⟩ := bad
    apply h.conflict hh hp l
    intro w hw c l₁ l₂ ht ht' avoid x hx
    have ne : l ≠ c := fun eq => avoid (by simp [eq])
    have pair := MatchedMotion.pair ht hx
    exact ok pair _ ((hs _ _ ne hz pair).resolve_left hn)
  apply h.conflict hh hp 0
  intro l hl u i j hm hr _ z hz
  have pair := MatchedMotion.pair hm hz
  exact ok pair _ (Classical.byContradiction fun no => bad ⟨_,_,pair,no⟩)

end GateShadow
theorem Absorption.impossible (h : Absorption σ τ ρ n a q t p b g e T Z S Q)
    (multi : Multi σ ρ t (n.remaining g ρ σ T Z S Q) W)
    (once : (refs (n.G.erase g) n.o).count g.dst ≤ 1)
    (hl : Lin T Z S (V ++ Q)) (le : bill σ ρ + cost T Z S (V ++ Q) ≤ n.reserve g)
    (rc : Receipt σ ρ n.v n.X Y R P T Z S (V ++ Q) 1)
    (pay : (∀ i ∈ V, Fixed ρ.Dom (n.port i)) → e ∈ n.P → Solvent Y R P ∧
      ∃ i ∈ n.U, (i ∈ n.X ∨ i ∈ R.flatten) ∧
      ∀ z, Shift ρ z → Steady σ n z i → Steady σ n z e) : False := by
  obtain ⟨m,d,f,sh,hx,test,fix⟩ := h.project multi once hl le
  have hp : Limited σ ρ n.v n.X m.X 1 := hx ▸ rc.limited
  by_cases ep : e ∈ n.P
  · obtain ⟨paid,i,hi,hm,he⟩ := pay fix ep
    obtain ⟨paid',track⟩ := rc.track (by decide) paid
    rw [← hx] at track test
    exact sh.affine multi hp (mem_ports.mp ep).2
      ((sh.unshared multi hi hm track (test paid')).of_steady he)
  exact sh.internal multi hp ep

end KnuthNet
