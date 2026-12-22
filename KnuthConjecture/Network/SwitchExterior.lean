import KnuthConjecture.Network.QuartetRest

set_option autoImplicit false

/-! # Cutting the two outputs of a negative quartet -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {x y : Bits} {X P : List Nat}
    {q i j p : Nat} {t : Sig} {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H : Program} {o : Nat} {D : Domain} {s : Sig} {y₁ y₂ e₁ e₂ : Nat}
    {δ ε θ ν : Bool} {M : Box} {y₀ : Nat} {α₁ β₁ γ₁ : Bool} {P₀ : Nat → Prop}

namespace SwitchFormula
variable (h : SwitchFormula σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂
  α₁ β₁ γ₁ θ ν)
include h

theorem full_four : IndependentFour σ u (a i) (a j) (a w) := by
  obtain ⟨W,hw⟩ := h.four.group
  refine ⟨⟨_,h.face.perm.trans hw⟩,h.face.inherit_flip h.four.left,
    h.face.inherit_flip h.four.right,h.face.inherit_flip h.four.third,?_⟩
  intro x hx
  have eq := h.sign_product hx
  rw [h.negative,ite_self] at eq
  have id (a b c d : Bool) (eq : a = fourth true b c d) : xor b c = xor a (!d) := by
    rw [eq,fourth,← Bool.xor_assoc b]
    simp [Bool.xor_comm,Bool.xor_left_comm]
  exact id _ _ _ _ eq

theorem choose_outputs (hx : σ.Dom x) :
    ∃ y, σ.Dom y ∧ t y = t x ∧
      (∀ l ∈ σ.Re, l ∉ [u,a i,a j,a w] → y l = x l) ∧
      signBit σ y (a j) = δ ∧ signBit σ y (a w) = δ ∧
      (tuned τ n e₁ (phaseBit σ δ (a i)) y && !tuned τ n l₁ (mixBit σ (a i) (a j)) y) =
        (θ && trigger t b x) ∧
      (tuned τ n e₂ (phaseBit σ δ (a w)) y && tuned τ n l₂ (mixBit σ (a i) (a j)) y) =
        false := by
  obtain ⟨r,s,z,wt⟩ := h.weights
  obtain ⟨eq,first⟩ := (h.truth wt).1 h.negative
  let R := offset3 σ (a i) (a j) (a w) δ (gateSignal n e ε) r s z x
  let X := !(xor α₁ R)
  obtain ⟨y,hy,ty,rest,yi,yj,yw,ey⟩ := wt x hx X false false
  have raw (l) (e : phaseBit σ δ l y = false) : signBit σ y l = δ :=
    (bxor_false145 e).symm
  refine ⟨_,hy,ty,rest,raw _ yj,raw _ yw,?_⟩
  by_cases tx : t x = b
  · obtain ⟨ex,ew,ep,ep'⟩ := h.open_bits hy (ty.trans tx)
    rw [ex,ew,ep,ep',mixBit.eq σ _ _ δ,yi,yj,yw,trigger.off tx]
    simp
  have on := Bool.eq_not_of_ne tx
  rw [h.upper_code y hy (ty.trans on),h.lower_code y hy (ty.trans on),trigger.on on]
  simp only [codeLine,commonJ,commonK,yi,yj,yw,eq]
  cases ev : θ
  · simp
  have em := h.change_w ev
  have en := Bool.eq_false_iff.mpr (fun e => Bool.false_ne_true ((h.split e).1.symm.trans ev))
  have er := first ev
  have val : gateSignal n e ε y = R := by rw [ey,er];simp [cubic,R,er]
  rw [en,h.side_xor em,em,val]
  cases hr : R <;> cases α₁ <;> simp [through,controlBit,X,hr]

theorem representatives (hr : QuartetRest σ ρ u (a i) (a j) (a w) δ) :
    ∃ select : Bits → Bits, (∀ x, ρ.Dom x → σ.Dom (select x)) ∧
      (∀ x, ρ.Dom x → target ρ x = target σ (select x)) ∧
      (∀ x, ρ.Dom x → t (select x) = t x) ∧
      (∀ x, ρ.Dom x → ∀ l ∈ σ.Re, l ∉ [u,a j,a w,a i] → select x l = x l) ∧
      Same ρ.Dom (fun x => n.v (select x) A.dst) (fun x => θ && trigger t b x) ∧
      Fixed ρ.Dom (fun x => n.v (select x) B.dst) := by
  classical
  have choose (x : Bits) : ∃ y, ρ.Dom x →
      σ.Dom y ∧ t y = t x ∧
      (∀ l ∈ σ.Re, l ∉ [u,a i,a j,a w] → y l = x l) ∧
      signBit σ y (a j) = δ ∧ signBit σ y (a w) = δ ∧
      (tuned τ n e₁ (phaseBit σ δ (a i)) y && !tuned τ n l₁ (mixBit σ (a i) (a j)) y) =
        (θ && trigger t b x) ∧
      (tuned τ n e₂ (phaseBit σ δ (a w)) y && tuned τ n l₂ (mixBit σ (a i) (a j)) y) =
        false := by
    by_cases hx : ρ.Dom x
    · obtain ⟨y,hy⟩ := h.choose_outputs ((hr.dom _).mp hx).1
      exact ⟨_,fun _ => hy⟩
    exact ⟨x,fun h => (hx h).elim⟩
  let f := fun x => Classical.choose (choose x)
  have he (x) := Classical.choose_spec (choose x)
  have dom (x) (hx : ρ.Dom x) : σ.Dom (f x) := (he x hx).1
  refine ⟨f,dom,?_,fun x hx => (he x hx).2.1,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hx',xi,xj,xw⟩ := (hr.dom _).mp hx
    obtain ⟨_,_,rest,hj,hw,_⟩ := he x hx
    rw [hr.answer _ hx]
    apply h.full_four.answer h.inst hx' (dom _ hx) rest
    change signBit σ (f x) (a j) = δ at hj
    change signBit σ (f x) (a w) = δ at hw
    simp [sides,major,xi,xj,xw,hj,hw]
  · intro x hx l hl nl
    exact (he _ hx).2.2.1 l hl (by simpa [or_left_comm,or_comm,or_assoc] using nl)
  · exact (h.upper.sample dom).trans (Same.of_eq (fun x hx => (he _ hx).2.2.2.2.2.1))
  exact (h.lower'.sample dom).fixed ⟨false,fun x hx => (he _ hx).2.2.2.2.2.2⟩

end SwitchFormula

/-! ## Cut two gate outputs and retain only their live continuation -/

structure ExteriorProgram (n : Net) (P : Nat → Prop) (i j : Nat) (G : Program) : Prop where
  chain : Chain (i :: j :: n.U) G n.o
  live : Live G n.o
  sub : G ⊆ n.G
  exterior : ∀ l ∈ refs G n.o, P l
  first : i ∈ ids n.G
  second : j ∈ ids n.G
  ne : i ≠ j

theorem Chain.exterior (ch : Chain X G o) (hl : Live G o) (out : P₀ o)
    (step : ∀ A ∈ G, P₀ A.dst → ∀ i, A.reads i → P₀ i) : ∀ l ∈ refs G o, P₀ l := by
  induction G generalizing X with
  | nil => simpa [refs] using out
  | cons C G ih =>
    have rest := ih ch.2.2.2 (hl.tail ch) (fun _ hc => step _ (List.mem_cons_of_mem _ hc))
    have go := step C List.mem_cons_self (rest _ (hl.first ch))
    intro l hl'
    rcases List.mem_cons.mp hl' with rfl|hs
    · exact go _ (.inl rfl)
    rcases List.mem_cons.mp hs with rfl|hs
    · exact go _ (.inr rfl)
    exact rest _ hs

theorem Boundary.exterior (h : Boundary n P₀ [i,j]) (hc : Chain n.U n.G n.o)
    (hi : i ∈ ids n.G) (hj : j ∈ ids n.G) (ne : i ≠ j) :
    ∃ G, ExteriorProgram n P₀ i j G := by
  obtain ⟨A,ha,rfl⟩ := mem_ids.mp hi
  obtain ⟨B,hb,rfl⟩ := mem_ids.mp hj
  have ha' := (List.mem_erase_of_ne (show A ≠ B from fun e => ne (congrArg Box.dst e))).mpr ha
  obtain ⟨G,L,hp,ch,live⟩ := ((hc.cut_gate hb).cut_gate ha').live_part
  have sub : G ⊆ n.G := fun _ hg => List.mem_of_mem_erase (List.mem_of_mem_erase
    (hp.mem_iff.mpr (List.mem_append_right _ hg)))
  refine ⟨_,ch,live,sub,ch.exterior live h.out ?_,mem_ids.mpr ⟨_,ha,rfl⟩,mem_ids.mpr ⟨_,hb,rfl⟩,ne⟩
  intro C hc' hc''
  exact h.next _ (sub hc') hc'' (fun e => ch.sep (List.mem_append_left n.U e)
    (mem_ids.mpr ⟨_,hc',rfl⟩))

namespace ExteriorProgram
variable (h : ExteriorProgram n P₀ i j G)
include h

theorem short (hl : W.Nodup) (hs : W ⊆ ids n.G)
    (disj : ∀ l ∈ W, ¬P₀ l ∨ l = i ∨ l = j) :
    G.length + W.length ≤ n.G.length := by
  have nd : (ids G ++ W).Nodup := by
    refine List.nodup_append.mpr ⟨h.chain.nd,hl,?_⟩
    rintro l hl l' hl' rfl
    rcases disj _ hl' with off|rfl|rfl
    · obtain ⟨C,hc,rfl⟩ := mem_ids.mp hl
      exact off (h.exterior _ (h.live _ hc))
    · exact h.chain.sep List.mem_cons_self hl
    exact h.chain.sep (by simp) hl
  have sub : ids G ++ W ⊆ ids n.G := by
    intro l he
    rcases List.mem_append.mp he with hi|hw
    · obtain ⟨_,hc,rfl⟩ := mem_ids.mp hi
      exact mem_ids.mpr ⟨_,h.sub hc,rfl⟩
    exact hs hw
  simpa [ids] using nodup_length_le145 _ _ nd (fun _ => @sub _)

theorem agree (run : Runs D s n) (hx : D x) (hy : D y)
    (hu : ∀ l ∈ n.U, P₀ l → n.v x l = n.v y l)
    (ha : i ∈ refs G n.o → n.v x i = n.v y i)
    (hb : j ∈ refs G n.o → n.v x j = n.v y j) : s x = s y := by
  apply run.result.agree hx hy
  refine h.chain.on_ports.observe (fun _ => False) ?_ ?_ id
  · intro l hl _
    obtain ⟨ref,mem⟩ := mem_ports.mp hl
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ha ref
    rcases List.mem_cons.mp mem with rfl|mem
    · exact hb ref
    exact hu _ mem (h.exterior _ ref)
  intro C hc _ ih
  obtain ⟨_,tab⟩ := Box.table (run.sound _ (h.sub hc))
  exact tab.agree hx hy (by rw [ih _ (.inl rfl) id,ih _ (.inr rfl) id])

end ExteriorProgram

/-! ## Both selector outputs are used and at least five gates disappear -/

private theorem need_both (δ : Bool) (a b : Prop)
    (test : ∀ i j q x y z : Bool,
      (a → (xor δ i && !xor i j) = (xor δ x && !xor x y)) →
      (b → (xor δ q && xor i j) = (xor δ z && xor x y)) →
      fourSum true i j q = fourSum true x y z) : a ∧ b := by
  constructor
  · apply Classical.byContradiction
    intro no
    have := test false false false true true false (fun e => (no e).elim) (by simp)
    contradiction
  apply Classical.byContradiction
  intro no
  have := test false true false false true true (by simp) (fun e => (no e).elim)
  contradiction

namespace SwitchCore
variable (h : SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε)
include h

theorem both_visible (bd : SwitchBoundary σ n a q t g H f u i j w c A B P₀)
    (ex : ExteriorProgram n P₀ A.dst B.dst G) : A.dst ∈ refs G n.o ∧ B.dst ∈ refs G n.o := by
  apply need_both δ
  intro I J Q L N T he hf
  obtain ⟨x,y,hx,hy,rest,xi,xj,xq,yi,yj,yq,see⟩ := h.four.realize h.face.clean
    (by rw [← h.face.perm.length_eq];have := h.real_six;omega) I J Q L N T
  obtain ⟨hx',tx⟩ := (h.face.dom _).mp hx
  obtain ⟨hy',ty⟩ := (h.face.dom _).mp hy
  have outside := bd.wire _ _ hx' hy' (tx.trans ty.symm) (fun l hl ne =>
    rest l (h.face.perm.mem_iff.mp hl) (by simpa [or_left_comm,or_comm,or_assoc] using ne))
  obtain ⟨ex₁,ex₂,lx,rx⟩ := h.open_bits hx' tx
  obtain ⟨ey₁,ey₂,ly,ry⟩ := h.open_bits hy' ty
  have sign (x : Bits) (v) (hv : v ∈ k.X) :
      signBit σ x (a v) = signBit τ x (a v) := by
    simp [signBit,xorDir,h.face.signs _ (h.eq.read_real (List.mem_map_of_mem hv))]
  apply see
  apply (sub_target h.fit.inst h.face.sub).agree hx hy
  apply ex.agree h.fit.run hx' hy' outside
  · intro ref
    apply h.upper.agree hx' hy'
    rw [ex₁,ey₁,lx,ly]
    simp only [phaseBit,mixBit,sign _ _ h.sel.input,sign _ _ h.sel.left,xi,xj,yi,yj]
    exact he ref
  intro ref
  apply h.lower'.agree hx' hy'
  rw [ex₂,ey₂,rx,ry]
  simp only [phaseBit,mixBit,sign _ _ h.sel.input,sign _ _ h.sel.left,sign _ _ h.sel.right,
    xi,xj,xq,yi,yj,yq]
  exact hf ref

end SwitchCore

namespace SwitchMixer
variable (h : SwitchMixer σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂)
include h

theorem outer : ∃ P G, SwitchBoundary σ n a q t g H f u i j w c A B P ∧
    ExteriorProgram n P A.dst B.dst G ∧ G.length + 5 ≤ n.G.length ∧
    A.dst ∈ refs G n.o ∧ B.dst ∈ refs G n.o := by
  obtain ⟨P,bd⟩ := h.projection
  have lift {D : Box} (hd : D ∈ k.G) : D.dst ∈ ids n.G ∧ f D.dst = some D.dst := by
    obtain ⟨E,he,im⟩ := h.lift hd
    exact ⟨mem_ids.mpr ⟨_,h.subG he,(Box.of_image im).2.2.1⟩,h.retained he im⟩
  have ha := lift h.sel.gate
  have hb := lift h.sel.other
  have hc := lift h.mix
  have ne : A.dst ≠ B.dst := fun eq => h.sel.qj
    (h.sel.separate A h.sel.gate h.sel.first _ h.sel.input h.sel.arg _ h.sel.right
      ((h.eq.fit.run.chain.same_box h.sel.gate h.sel.other eq).symm ▸ h.sel.partner))
  obtain ⟨G,ex⟩ := bd.toBoundary.exterior h.fit.run.chain ha.1 hb.1 ne
  refine ⟨_,_,bd,ex,?_,h.both_visible bd ex⟩
  have hg : g.dst ∈ ids n.G := mem_ids.mpr ⟨_,h.gate,rfl⟩
  have hm : M.dst ∈ ids n.G := mem_ids.mpr ⟨_,h.subG h.main.gate,rfl⟩
  have ni {D : Box} (hd : D ∈ k.G) : i ≠ D.dst := fun eq =>
    h.eq.fit.run.chain.sep (List.mem_append_left _ h.sel.input) (mem_ids.mpr ⟨_,hd,eq.symm⟩)
  have off {D : Box} (hd : D ∈ k.G) : M.dst ≠ D.dst := fun eq =>
    ni hd (Option.some.inj (h.main.out.symm.trans (eq.symm ▸ (lift hd).2)))
  have gone {l r : Nat} (he : f l = some r) : g.dst ≠ l := fun e => by rw [← e,h.marked] at he;contradiction
  have notc {D : Box} (hd : D ∈ k.G) (cd : D.conj = true) : C.dst ≠ D.dst := fun eq =>
    Bool.false_ne_true (h.addition.symm.trans ((congrArg Box.conj
      (h.eq.fit.run.chain.same_box h.mix hd eq)).trans cd))
  have inner : ¬P C.dst := by
    obtain ⟨D,hd,im⟩ := h.lift h.mix
    rw [← (Box.of_image im).2.2.1]
    exact bd.mixer _ hd (by rw [(Box.of_image im).2.2.1,hc.2,h.result])
  exact ex.short (W := [g.dst,M.dst,C.dst,A.dst,B.dst])
    (by simp [gone h.main.out,gone ha.2,gone hb.2,gone hc.2,off h.sel.gate,off h.sel.other,off h.mix,
      notc h.sel.gate h.sel.first,notc h.sel.other h.sel.second,ne])
    (by simp [hg,hm,hc.1,ha.1,hb.1])
    (by simp [bd.blocked,bd.next_gate _ h.main.gate h.main.mark,inner])

end SwitchMixer

end KnuthNet
