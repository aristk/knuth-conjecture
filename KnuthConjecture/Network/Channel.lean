import KnuthConjecture.Network.Shadow

set_option autoImplicit false

/-! # A sole projected reader captures every change of its primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

/-- Along z, any change that enters the suffix must be transmitted
until it meets g. -/
structure Channel (σ : State145) (n : Net) (f : Wiring) (z : Bits) (i : Nat) (g : Box) : Prop where
  out : f n.o ≠ some i
  start : ∀ l ∈ n.P, ¬Steady σ n z l → f l = some i
  through : ∀ T ∈ n.G, T ≠ g → T.receives f i → f T.dst = some i

namespace Shadow
variable (h : Shadow σ τ n a m d f)
include h

theorem moves (hz : Shift τ z) (hi : i ∈ m.X) (ho : z (d i) = true)
    (he : e ∈ n.P ++ ids n.G) (ef : f e = some i) :
    n.v τ.x0 e ≠ n.v (xorDir τ.x0 z) e := by
  intro eq
  have ha := (h.reads' i hi).2
  rw [Net.port,h.value] at ha
  have hh := ((h.routed e he i ef).trans ha).symm.agree (base τ)
    (dom_translate (base τ) hz) eq
  simp [coord,xorDir,ho] at hh

theorem channel_of (hm : Mounted τ m d u i j) (hz : Shift τ z)
    (init : ∀ l ∈ n.P, f l = none → Steady σ n z l)
    (free : ∀ B ∈ n.G, B.receives f i → blocked f B ≠ true)
    (rest : ∀ c ∈ τ.Re, c ≠ d i → c ≠ u → z c = false)
    (hg : g ∈ n.G) (ha : A ∈ m.G) (im : g.image f = some A) (ai : A.reads i) :
    Channel σ n f z i g := by
  obtain ⟨nr,sole⟩ := Net.private_reader hm.left hm.first ha ai
  refine ⟨fun e => sole.out (Option.some.inj (e.symm.trans h.out)),?_,?_⟩
  · intro l hl hn
    cases ex : f l with
    | none => exact (hn (init _ hl ex)).elim
    | some c =>
      by_cases ne : c = i
      · rw [ne]
      apply False.elim
      apply hn
      apply h.transfer hz hl
      have hx := base τ
      have hy := dom_translate (base τ) hz
      have eq := h.optimal.run.other_wires hm.left nr hx hy (by
        intro j hj ne
        have sep : d j ≠ d i := fun e => ne (h.reads'.injective h.optimal
          (nonconstant h.clean (by have := h.high;omega)) hj hm.left e)
        have ju : d j ≠ u := fun e => hm.unread (List.mem_map.mpr ⟨_,hj,e⟩)
        have hj' := rest (d j) (real_of_mem h.clean (h.reads' _ hj).1) sep ju
        exact (h.reads' j hj).2.agree hx hy (by simp [coord,xorDir,hj']))
        c (h.arrives _ hl _ ex) ne
      rw [h.value] at eq
      exact (h.routed _ (List.mem_append_left _ hl) _ ex).agree hx hy eq
  intro B hb ne hit
  have na : f B.dst ≠ none := by
    intro e
    have hh := h.action _ hb
    apply free B hb hit
    cases ba : f B.a <;> cases bb : f B.b <;>
      simp [Box.step,ba,bb,blocked,e,Box.receives] at hh hit ⊢
  have hh := h.action _ hb
  unfold Box.receives at hit
  cases ba : f B.a <;> cases bb : f B.b <;> simp only [Box.step,ba,bb] at hh hit
  · contradiction
  · exact (hh.resolve_right na).trans (hit.resolve_left (by simp))
  · exact (hh.resolve_right na).trans (hit.resolve_right (by simp))
  rename_i a' b'
  have mem : {B with a := a', b := b'} ∈ m.G := by
    rw [h.prog]
    exact List.mem_filterMap.mpr ⟨_,hb,by simp [Box.image,ba,bb]⟩
  have same := sole.only _ mem (hit.imp (fun e => (Option.some.inj e).symm)
    (fun e => (Option.some.inj e).symm))
  exact (ne (h.fit.run.chain.same_box hb hg ((congrArg Box.dst same).trans
    (Box.of_image im).2.2.1.symm))).elim

theorem clear_pass (hz : ClearAt σ τ n f z) (hi : i ∈ m.X) (zi : z (d i) = true) :
    ∀ B ∈ n.G, B.receives f i → blocked f B ≠ true := by
  intro B hb hit bl
  obtain ⟨r,er,ef⟩ := hit.name
  exact h.moves hz.shift hi zi (h.fit.run.chain.on_ports.cover _ (er.refs hb _))
    ef (hz.block _ hb bl _ er _ (h.sub _ (base τ)))

theorem channel (hm : Mounted τ m d u i j) (hz : ClearAt σ τ n f z)
    (zi : z (d i) = true) (rest : ∀ c ∈ τ.Re, c ≠ d i → c ≠ u → z c = false)
    (hg : g ∈ n.G) (ha : A ∈ m.G) (im : g.image f = some A) (ai : A.reads i) :
    Channel σ n f z i g :=
  h.channel_of hm hz.shift hz.initial (h.clear_pass hz hm.left zi) rest hg ha im ai

end Shadow


theorem Channel.absent (h : Channel σ n f z i g) (sub : H ⊆ n.G) (no : g ∉ H)
    (hc : Chain X H n.o) (hl : Live H n.o) : ∀ l ∈ refs H n.o, f l ≠ some i := by
  induction H generalizing X with
  | nil => simpa [refs] using h.out
  | cons A H ih =>
    have tail := ih (List.subset_cons_of_subset _ (List.Subset.refl _ ) |>.trans sub)
      (fun he => no (List.mem_cons_of_mem _ he)) hc.2.2.2 (hl.tail hc)
    have miss : ¬A.receives f i := fun e => tail _ (hl.first hc)
      (h.through _ (sub List.mem_cons_self) (fun e => no (by simp [e])) e)
    intro l he
    rcases List.mem_cons.mp he with rfl | he
    · exact fun e => miss (.inl e)
    rcases List.mem_cons.mp he with rfl | he
    · exact fun e => miss (.inr e)
    exact tail _ he

theorem Channel.change (h : Channel σ n f z i g) (run : Runs σ.Dom (target σ) n)
    (hz : Shift σ z) (hx : σ.Dom x) (ne : target σ x ≠ target σ (xorDir x z)) :
    n.v x g.dst ≠ n.v (xorDir x z) g.dst := by
  intro eq
  have hy := dom_translate hx hz
  apply h.out
  apply run.chain.on_ports.track_change run.sound hx hy (fun l => f l = some i)
  · exact fun _ hl hh => h.start _ hl (fun e => hh (e _ hx))
  · exact fun A ha hh => h.through A ha (by rintro rfl; contradiction)
  exact fun e => ne (run.result.agree hx hy e)

end KnuthNet
