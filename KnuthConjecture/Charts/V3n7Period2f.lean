import KnuthConjecture.Charts.V3n7Product

set_option autoImplicit false

/-- A list of masks has an independent sublist of its members whose span contains all of it. -/
theorem basis37 (n : Nat) (V : List (List Bool)) (hV : ∀ v ∈ V, v.length = n) :
    ∃ D : List (List Bool), (∀ d ∈ D, d ∈ V) ∧ (∀ d ∈ D, d.length = n) ∧ Indep145 n D ∧
      ∀ v ∈ V, InSpan37 n D v := by
  refine ⟨greedy145 n [] V, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨E0, hE0, hE0s⟩ := greedy_eq145 n V []
    rw [hE0, List.append_nil] at hb
    exact hE0s b hb
  · intro b hb
    obtain ⟨E0, hE0, hE0s⟩ := greedy_eq145 n V []
    rw [hE0, List.append_nil] at hb
    exact hV b (hE0s b hb)
  · exact greedy_indep145 n V [] (by simp) hV (indep_nil145 n)
  · intro v hv
    exact greedy_span145 n V [] (by simp) hV v hv

/-- An independent family inside the span of `M ++ E` has at most `|D'| + |E|` members, for an
    independent family `D'` inside the span of `M`. -/
theorem rank_extra37 (n : Nat) (M E D : List (List Bool)) (hM : ∀ m ∈ M, m.length = n)
    (hE : ∀ e ∈ E, e.length = n) (hD : ∀ d ∈ D, d.length = n) (hI : Indep145 n D)
    (hsp : ∀ d ∈ D, InSpan37 n (M ++ E) d) :
    ∃ D' : List (List Bool), Indep145 n D' ∧ (∀ d ∈ D', d.length = n) ∧
      (∀ d ∈ D', InSpan37 n M d) ∧ D.length ≤ D'.length + E.length := by
  obtain ⟨D', hD'M, hD'l, hD'I, hD'sp⟩ := basis37 n M hM
  have hDE : ∀ b ∈ D' ++ E, b.length = n := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hD'l b hb
    · exact hE b hb
  have hcov : ∀ g ∈ M ++ E, InSpan37 n (D' ++ E) g := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact inSpan_trans37 n (D' ++ E) D' hDE
        (fun d hd => inSpan_mem37 n (D' ++ E) hDE d (List.mem_append_left _ hd)) g (hD'sp g hg)
    · exact inSpan_mem37 n (D' ++ E) hDE g (List.mem_append_right _ hg)
  have hle := indep_le_span37 n (D' ++ E) D hDE hD hI (fun d hd =>
    inSpan_trans37 n (D' ++ E) (M ++ E) hDE hcov d (hsp d hd))
  refine ⟨D', hD'I, hD'l, fun d hd => inSpan_mem37 n M hM d (hD'M d hd), ?_⟩
  rw [List.length_append] at hle
  exact hle

/-- `a + b = c + d` gives `a + c = b + d`. -/
theorem xor_swap37 (a b c d : List Bool) (n : Nat) (ha : a.length = n) (hb : b.length = n)
    (hc : c.length = n) (hd : d.length = n) (h : xorM145 a b = xorM145 c d) :
    xorM145 a c = xorM145 b d := by
  have e1 := xorM_cancel145 a b c (by rw [ha, hb]) (by rw [hb, hc])
  have e2 : xorM145 (xorM145 a b) (xorM145 a c) = xorM145 b c := e1
  have hab : (xorM145 a b).length = n := by rw [length_xorM145 (by rw [ha, hb]), ha]
  have hac : (xorM145 a c).length = n := by rw [length_xorM145 (by rw [ha, hc]), ha]
  have e3 : xorM145 a c = xorM145 (xorM145 a b) (xorM145 b c) := by
    rw [← e2, xor_cancel_left37 (xorM145 a b) (xorM145 a c) (by rw [hab, hac])]
  have e4 : xorM145 (xorM145 c d) (xorM145 b c) = xorM145 b d := by
    rw [xorM_comm145 b c, xorM_cancel145 c d b (by rw [hc, hd]) (by rw [hd, hb]),
      xorM_comm145 d b]
  rw [e3, h, e4]

/-- No sum `alpha + beta` with `alpha ∈ X`, `beta ∈ Y` is represented once: it has a second
    representation `alpha' + beta'`, which has `beta' ≠ beta` and so also `alpha' ≠ alpha`. -/
def Pair37 (X Y : List (List Bool)) : Prop :=
  ∀ α ∈ X, ∀ β ∈ Y, ∃ α' ∈ X, ∃ β' ∈ Y, β' ≠ β ∧ xorM145 α' β' = xorM145 α β

theorem pair_symm37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (h : Pair37 X Y) : Pair37 Y X := by
  intro β hβ α hα
  obtain ⟨α', hα', β', hβ', hne, hsum⟩ := h α hα β hβ
  refine ⟨β', hβ', α', hα', ?_, by rw [xorM_comm145 β' α', hsum, xorM_comm145]⟩
  intro heq
  rw [heq] at hsum
  exact hne (xor_inj_left37 α β' β (by rw [hX α hα, hY β' hβ']) (by rw [hX α hα, hY β hβ]) hsum)

theorem span_swap37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (d : List Bool) (h : InSpan37 n (X ++ Y) d) :
    InSpan37 n (Y ++ X) d := by
  have hYX : ∀ m ∈ Y ++ X, m.length = n := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hY m hm
    · exact hX m hm
  refine inSpan_trans37 n (Y ++ X) (X ++ Y) hYX (fun g hg => ?_) d h
  refine inSpan_mem37 n (Y ++ X) hYX g ?_
  rcases List.mem_append.mp hg with hg | hg
  · exact List.mem_append_right _ hg
  · exact List.mem_append_left _ hg

/-- The bound for the pair `(X, Y)`: every independent family `D` in the span of `X ++ Y` has
    `2 |D| <= |X| + |Y| + 2`, and `2 |D| <= |X| + |Y|` if the zero vector is among `X`, `Y`. -/
def Bnd37 (n : Nat) (X Y : List (List Bool)) : Prop :=
  ∀ D : List (List Bool), (∀ d ∈ D, d.length = n) → Indep145 n D →
    (∀ d ∈ D, InSpan37 n (X ++ Y) d) →
    2 * D.length ≤ X.length + Y.length + 2 ∧
    ((zerosM145 n ∈ X ∨ zerosM145 n ∈ Y) → 2 * D.length ≤ X.length + Y.length)

theorem bnd_symm37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (h : Bnd37 n X Y) : Bnd37 n Y X := by
  intro D hDl hI hsp
  obtain ⟨h1, h2⟩ := h D hDl hI (fun d hd => span_swap37 n Y X hY hX d (hsp d hd))
  refine ⟨by omega, fun hz => ?_⟩
  have := h2 (hz.symm)
  omega

/-- The members of `X` outside the class of `x` modulo the span of `Y`. -/
def keep37 (n : Nat) (Y X : List (List Bool)) (x : List Bool) : List (List Bool) :=
  X.filter (fun m => !inSpan145 n Y (xorM145 m x))

theorem mem_keep37 (n : Nat) (Y X : List (List Bool)) (x m : List Bool) :
    m ∈ keep37 n Y X x ↔ m ∈ X ∧ ¬ InSpan37 n Y (xorM145 m x) := by
  unfold keep37
  rw [List.mem_filter]
  have hiff := inSpan_iff145 n Y (xorM145 m x)
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun hs => ?_⟩
    have := hiff.mpr hs
    rw [this] at h
    exact absurd h (by decide)
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    cases hb : inSpan145 n Y (xorM145 m x)
    · rfl
    · exact absurd (hiff.mp hb) h

/-- The members of `X` in the class of `x` modulo the span of `Y`. -/
theorem mem_drop37 (n : Nat) (Y X : List (List Bool)) (x m : List Bool) :
    m ∈ X.filter (fun a => !(!inSpan145 n Y (xorM145 a x))) ↔
      m ∈ X ∧ InSpan37 n Y (xorM145 m x) := by
  rw [List.mem_filter]
  have hiff := inSpan_iff145 n Y (xorM145 m x)
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, hiff.mp ?_⟩
    cases hb : inSpan145 n Y (xorM145 m x)
    · rw [hb] at h
      exact absurd h (by decide)
    · rfl
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    rw [hiff.mpr h]
    rfl

/-- Dropping the class of `x` modulo the span of `Y` from `X` (it has at least two members, and
    `Pair37` survives): the bound for the smaller pair gives the bound for `(X, Y)`.  The vector
    `z` is outside the class of `x`, and is `0` if `0 ∈ X`, so that `0` is kept. -/
theorem drop_step37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (hXnd : X.Nodup) (hYne : Y ≠ []) (hP : Pair37 X Y)
    (x z : List Bool) (hx : x ∈ X) (hz : z ∈ X) (hxz : ¬ InSpan37 n Y (xorM145 x z))
    (hz0 : zerosM145 n ∈ X → z = zerosM145 n)
    (ih : ∀ X' : List (List Bool), X'.length + 2 ≤ X.length → (∀ m ∈ X', m ∈ X) →
      X'.Nodup → X' ≠ [] → Pair37 X' Y → Bnd37 n X' Y) : Bnd37 n X Y := by
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∈ Y := by
    cases Y with
    | nil => exact absurd rfl hYne
    | cons y ys => exact ⟨y, List.mem_cons_self⟩
  have hxl : x.length = n := hX x hx
  have hy0l : y0.length = n := hY y0 hy0
  have hYspan : ∀ y ∈ Y, InSpan37 n Y y := fun y hy => inSpan_mem37 n Y hY y hy
  obtain ⟨X', hX'⟩ : ∃ X', X' = keep37 n Y X x := ⟨_, rfl⟩
  have hmem : ∀ m, m ∈ X' ↔ m ∈ X ∧ ¬ InSpan37 n Y (xorM145 m x) := by
    intro m
    rw [hX']
    exact mem_keep37 n Y X x m
  have hsplit : X.length = (X.filter (fun m => !inSpan145 n Y (xorM145 m x))).length +
      (X.filter (fun a => !(!inSpan145 n Y (xorM145 a x)))).length :=
    length_filter_split37 (fun m => !inSpan145 n Y (xorM145 m x)) X
  have hkeepLen : (X.filter (fun m => !inSpan145 n Y (xorM145 m x))).length = X'.length := by
    rw [hX']
    rfl
  obtain ⟨α', hα', β', hβ', hne, hsum⟩ := hP x hx y0 hy0
  have hα'l : α'.length = n := hX α' hα'
  have hβ'l : β'.length = n := hY β' hβ'
  have hswap : xorM145 α' x = xorM145 β' y0 :=
    xor_swap37 α' β' x y0 n hα'l hβ'l hxl hy0l hsum
  have hα'x : InSpan37 n Y (xorM145 α' x) := by
    rw [hswap]
    exact inSpan_xor37 n Y hY β' y0 (hYspan β' hβ') (hYspan y0 hy0)
  have hxx : InSpan37 n Y (xorM145 x x) := by
    rw [xorM_self145, hxl]
    exact inSpan_zero37 n Y
  have hα'ne : α' ≠ x := by
    intro heq
    rw [heq] at hsum
    exact hne (xor_inj_left37 x β' y0 (by rw [hxl, hβ'l]) (by rw [hxl, hy0l]) hsum)
  have hdrop2 : 2 ≤ (X.filter (fun a => !(!inSpan145 n Y (xorM145 a x)))).length := by
    have hnd : [x, α'].Nodup :=
      List.nodup_cons.mpr ⟨by simpa using hα'ne.symm,
        List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
    have := nodup_length_le_gen145 [x, α'] _ hnd (fun m hm => by
      rcases List.mem_cons.mp hm with h | h
      · rw [h]
        exact (mem_drop37 n Y X x x).mpr ⟨hx, hxx⟩
      · have : m = α' := by simpa using h
        rw [this]
        exact (mem_drop37 n Y X x α').mpr ⟨hα', hα'x⟩)
    simpa using this
  have hlen : X'.length + 2 ≤ X.length := by omega
  have hsub : ∀ m ∈ X', m ∈ X := fun m hm => ((hmem m).mp hm).1
  have hnd' : X'.Nodup := by
    rw [hX']
    unfold keep37
    exact List.Pairwise.filter _ hXnd
  have hzX' : z ∈ X' := by
    rw [hmem]
    refine ⟨hz, fun h => hxz ?_⟩
    rw [xorM_comm145]
    exact h
  have hne' : X' ≠ [] := by
    intro h
    rw [h] at hzX'
    simp at hzX'
  have hP' : Pair37 X' Y := by
    intro α hα β hβ
    obtain ⟨hαX, hαn⟩ := (hmem α).mp hα
    obtain ⟨α'', hα''X, β'', hβ''Y, hne'', hsum''⟩ := hP α hαX β hβ
    refine ⟨α'', ?_, β'', hβ''Y, hne'', hsum''⟩
    rw [hmem]
    refine ⟨hα''X, fun hcontra => hαn ?_⟩
    have hαl : α.length = n := hX α hαX
    have hβl : β.length = n := hY β hβ
    have hα''l : α''.length = n := hX α'' hα''X
    have hβ''l : β''.length = n := hY β'' hβ''Y
    have h1 : xorM145 α'' α = xorM145 β'' β :=
      xor_swap37 α'' β'' α β n hα''l hβ''l hαl hβl hsum''
    have h3 : xorM145 (xorM145 α'' α) (xorM145 α'' x) = xorM145 α x :=
      xorM_cancel145 α'' α x (by rw [hα''l, hαl]) (by rw [hαl, hxl])
    rw [← h3, h1]
    exact inSpan_xor37 n Y hY _ _ (inSpan_xor37 n Y hY β'' β (hYspan β'' hβ''Y) (hYspan β hβ))
      hcontra
  have hIH := ih X' hlen hsub hnd' hne' hP'
  intro D hDl hDI hDsp
  have hM : ∀ m ∈ X' ++ Y, m.length = n := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hX m (hsub m hm)
    · exact hY m hm
  have hE : ∀ e ∈ [x], e.length = n := by
    intro e he
    rw [List.mem_singleton.mp he]
    exact hxl
  have hMx : ∀ m ∈ (X' ++ Y) ++ [x], m.length = n := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hM m hm
    · exact hE m hm
  have hcov : ∀ d ∈ D, InSpan37 n ((X' ++ Y) ++ [x]) d := by
    intro d hd
    refine inSpan_trans37 n ((X' ++ Y) ++ [x]) (X ++ Y) hMx (fun g hg => ?_) d (hDsp d hd)
    rcases List.mem_append.mp hg with hg | hg
    · by_cases hk : InSpan37 n Y (xorM145 g x)
      · have h1 : InSpan37 n ((X' ++ Y) ++ [x]) (xorM145 g x) :=
          inSpan_trans37 n ((X' ++ Y) ++ [x]) Y hMx
            (fun y hy => inSpan_mem37 n _ hMx y (by simp [hy])) _ hk
        have h2 : InSpan37 n ((X' ++ Y) ++ [x]) x := inSpan_mem37 n _ hMx x (by simp)
        have h3 := inSpan_xor37 n _ hMx _ _ h1 h2
        rwa [xor_xor145 g x (by rw [hX g hg, hxl])] at h3
      · exact inSpan_mem37 n _ hMx g
          (List.mem_append_left _ (List.mem_append_left _ ((hmem g).mpr ⟨hg, hk⟩)))
    · exact inSpan_mem37 n _ hMx g (List.mem_append_left _ (List.mem_append_right _ hg))
  obtain ⟨D', hD'I, hD'l, hD'sp, hDle⟩ := rank_extra37 n (X' ++ Y) [x] D hM hE hDl hDI hcov
  obtain ⟨h1, h2⟩ := hIH D' hD'l hD'I hD'sp
  simp only [List.length_singleton] at hDle
  refine ⟨by omega, fun hz' => ?_⟩
  have hz'' : zerosM145 n ∈ X' ∨ zerosM145 n ∈ Y := by
    rcases hz' with h | h
    · left
      have := hz0 h
      rw [← this]
      exact hzX'
    · right
      exact h
  have := h2 hz''
  omega

/-- If `M` spans `X`, contains `y0`, and spans the differences `y + y0` of `Y`, it spans
    `X ++ Y`. -/
theorem cover_base37 (n : Nat) (M X Y : List (List Bool)) (hM : ∀ m ∈ M, m.length = n)
    (hXs : ∀ x ∈ X, InSpan37 n M x) (hYl : ∀ y ∈ Y, y.length = n) (y0 : List Bool)
    (hy0 : y0 ∈ M) (hYy : ∀ y ∈ Y, InSpan37 n M (xorM145 y y0)) :
    ∀ g ∈ X ++ Y, InSpan37 n M g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact hXs g hg
  · have h3 := inSpan_xor37 n M hM _ _ (hYy g hg) (inSpan_mem37 n M hM y0 hy0)
    rwa [xor_xor145 g y0 (by rw [hYl g hg, hM y0 hy0])] at h3

/-- If the differences of `Y` lie in the span of `X`, then `|D| <= |X| + 1`. -/
theorem base_one37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (y0 : List Bool) (hy0 : y0 ∈ Y)
    (hYX : ∀ y ∈ Y, InSpan37 n X (xorM145 y y0))
    (D : List (List Bool)) (hDl : ∀ d ∈ D, d.length = n) (hDI : Indep145 n D)
    (hDsp : ∀ d ∈ D, InSpan37 n (X ++ Y) d) : D.length ≤ X.length + 1 := by
  have hy0l : y0.length = n := hY y0 hy0
  have hM : ∀ m ∈ X ++ [y0], m.length = n := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hX m hm
    · rw [List.mem_singleton.mp hm]
      exact hy0l
  have hXspan : ∀ x ∈ X, InSpan37 n (X ++ [y0]) x := fun x hx =>
    inSpan_mem37 n _ hM x (List.mem_append_left _ hx)
  have hcov := cover_base37 n (X ++ [y0]) X Y hM hXspan hY y0 (by simp) (fun y hy =>
    inSpan_trans37 n (X ++ [y0]) X hM hXspan _ (hYX y hy))
  have h := indep_le_span37 n (X ++ [y0]) D hM hDl hDI (fun d hd =>
    inSpan_trans37 n (X ++ [y0]) (X ++ Y) hM hcov d (hDsp d hd))
  simpa using h

/-- If `X` lies in the span of `Y`, then `|D| <= |Y|`. -/
theorem base_span37 (n : Nat) (X Y : List (List Bool)) (hY : ∀ m ∈ Y, m.length = n)
    (hXY : ∀ x ∈ X, InSpan37 n Y x) (D : List (List Bool)) (hDl : ∀ d ∈ D, d.length = n)
    (hDI : Indep145 n D) (hDsp : ∀ d ∈ D, InSpan37 n (X ++ Y) d) : D.length ≤ Y.length := by
  refine indep_le_span37 n Y D hY hDl hDI (fun d hd => ?_)
  refine inSpan_trans37 n Y (X ++ Y) hY (fun g hg => ?_) d (hDsp d hd)
  rcases List.mem_append.mp hg with hg | hg
  · exact hXY g hg
  · exact inSpan_mem37 n Y hY g hg

/-- If `0 ∈ X` and the differences of `Y` lie in the span of `X`, then `|D| <= |X|`: the zero
    vector is not needed to span. -/
theorem base_erase37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (h0 : zerosM145 n ∈ X) (y0 : List Bool) (hy0 : y0 ∈ Y)
    (hYX : ∀ y ∈ Y, InSpan37 n X (xorM145 y y0))
    (D : List (List Bool)) (hDl : ∀ d ∈ D, d.length = n) (hDI : Indep145 n D)
    (hDsp : ∀ d ∈ D, InSpan37 n (X ++ Y) d) : D.length ≤ X.length := by
  have hy0l : y0.length = n := hY y0 hy0
  have hM : ∀ m ∈ X.erase (zerosM145 n) ++ [y0], m.length = n := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hX m (List.mem_of_mem_erase hm)
    · rw [List.mem_singleton.mp hm]
      exact hy0l
  have hXspan : ∀ x ∈ X, InSpan37 n (X.erase (zerosM145 n) ++ [y0]) x := by
    intro x hx
    by_cases hz : x = zerosM145 n
    · rw [hz]
      exact inSpan_zero37 n _
    · exact inSpan_mem37 n _ hM x
        (List.mem_append_left _ ((List.mem_erase_of_ne hz).mpr hx))
  have hcov := cover_base37 n (X.erase (zerosM145 n) ++ [y0]) X Y hM hXspan hY y0 (by simp)
    (fun y hy => inSpan_trans37 n _ X hM hXspan _ (hYX y hy))
  have h := indep_le_span37 n _ D hM hDl hDI (fun d hd =>
    inSpan_trans37 n _ (X ++ Y) hM hcov d (hDsp d hd))
  have hlen : (X.erase (zerosM145 n)).length = X.length - 1 := List.length_erase_of_mem h0
  have hpos : 0 < X.length := List.length_pos_of_mem h0
  simp only [List.length_append, List.length_singleton] at h
  omega

/-- The base case of `pair_bound37`: every difference of `X` lies in the span of `Y` and every
    difference of `Y` in the span of `X`. -/
theorem base_all37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (hXne : X ≠ []) (hYne : Y ≠ [])
    (hA : ∀ x ∈ X, ∀ x' ∈ X, InSpan37 n Y (xorM145 x x'))
    (hB : ∀ y ∈ Y, ∀ y' ∈ Y, InSpan37 n X (xorM145 y y')) : Bnd37 n X Y := by
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ X := by
    cases X with
    | nil => exact absurd rfl hXne
    | cons x xs => exact ⟨x, List.mem_cons_self⟩
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 ∈ Y := by
    cases Y with
    | nil => exact absurd rfl hYne
    | cons y ys => exact ⟨y, List.mem_cons_self⟩
  intro D hDl hDI hDsp
  have hDsp' : ∀ d ∈ D, InSpan37 n (Y ++ X) d := fun d hd =>
    span_swap37 n X Y hX hY d (hDsp d hd)
  have h1 := base_one37 n X Y hX hY y0 hy0 (fun y hy => hB y hy y0 hy0) D hDl hDI hDsp
  have h2 := base_one37 n Y X hY hX x0 hx0 (fun x hx => hA x hx x0 hx0) D hDl hDI hDsp'
  refine ⟨by omega, fun hz => ?_⟩
  rcases hz with hz | hz
  · have hXY : ∀ x ∈ X, InSpan37 n Y x := by
      intro x hx
      have := hA x hx _ hz
      rwa [xorM_zerosM145 x n (hX x hx)] at this
    have h3 := base_span37 n X Y hY hXY D hDl hDI hDsp
    have h4 := base_erase37 n X Y hX hY hz y0 hy0 (fun y hy => hB y hy y0 hy0) D hDl hDI hDsp
    omega
  · have hYX : ∀ y ∈ Y, InSpan37 n X y := by
      intro y hy
      have := hB y hy _ hz
      rwa [xorM_zerosM145 y n (hY y hy)] at this
    have h3 := base_span37 n Y X hX hYX D hDl hDI hDsp'
    have h4 := base_erase37 n Y X hY hX hz x0 hx0 (fun x hx => hA x hx x0 hx0) D hDl hDI hDsp'
    omega

/-- If some difference of `X` is outside the span of `Y`, two vectors of `X` in different classes,
    the second being `0` when `0 ∈ X`. -/
theorem choose_xz37 (n : Nat) (X Y : List (List Bool)) (hX : ∀ m ∈ X, m.length = n)
    (hY : ∀ m ∈ Y, m.length = n) (hA : ∃ x ∈ X, ∃ x' ∈ X, ¬ InSpan37 n Y (xorM145 x x')) :
    ∃ x z, x ∈ X ∧ z ∈ X ∧ ¬ InSpan37 n Y (xorM145 x z) ∧
      (zerosM145 n ∈ X → z = zerosM145 n) := by
  obtain ⟨xa, hxa, xb, hxb, hab⟩ := hA
  by_cases h0 : zerosM145 n ∈ X
  · by_cases hxa0 : InSpan37 n Y (xorM145 xa (zerosM145 n))
    · refine ⟨xb, zerosM145 n, hxb, h0, fun hxb0 => hab ?_, fun _ => rfl⟩
      have h := inSpan_xor37 n Y hY _ _ hxa0 hxb0
      rwa [xorM_zerosM145 xa n (hX xa hxa), xorM_zerosM145 xb n (hX xb hxb)] at h
    · exact ⟨xa, zerosM145 n, hxa, h0, hxa0, fun _ => rfl⟩
  · exact ⟨xa, xb, hxa, hxb, hab, fun h => absurd h h0⟩

/-- **The bound for a pair** (the paper's `|X| + |Y| >= 2 r + 2`): for nonempty duplicate-free
    lists with no sum represented once, `Bnd37 n X Y`.  Induction on `|X| + |Y|`. -/
theorem pair_bound37 (n : Nat) : ∀ N : Nat, ∀ X Y : List (List Bool), X.length + Y.length ≤ N →
    (∀ m ∈ X, m.length = n) → (∀ m ∈ Y, m.length = n) → X.Nodup → Y.Nodup → X ≠ [] → Y ≠ [] →
    Pair37 X Y → Bnd37 n X Y := by
  intro N
  induction N with
  | zero =>
    intro X Y hlen _ _ _ _ hXne _ _
    cases X with
    | nil => exact absurd rfl hXne
    | cons x xs =>
      exfalso
      rw [List.length_cons] at hlen
      omega
  | succ N ih =>
    intro X Y hlen hX hY hXnd hYnd hXne hYne hP
    by_cases hA : ∃ x ∈ X, ∃ x' ∈ X, ¬ InSpan37 n Y (xorM145 x x')
    · obtain ⟨x, z, hx, hz, hxz, hz0⟩ := choose_xz37 n X Y hX hY hA
      exact drop_step37 n X Y hX hY hXnd hYne hP x z hx hz hxz hz0
        (fun X' hlen' hsub hnd hne hP' =>
          ih X' Y (by omega) (fun m hm => hX m (hsub m hm)) hY hnd hYnd hne hYne hP')
    · by_cases hB : ∃ y ∈ Y, ∃ y' ∈ Y, ¬ InSpan37 n X (xorM145 y y')
      · obtain ⟨y, z, hy, hz, hyz, hz0⟩ := choose_xz37 n Y X hY hX hB
        refine bnd_symm37 n Y X hY hX ?_
        exact drop_step37 n Y X hY hX hYnd hXne (pair_symm37 n X Y hX hY hP) y z hy hz hyz hz0
          (fun Y' hlen' hsub hnd hne hP' =>
            bnd_symm37 n X Y' hX (fun m hm => hY m (hsub m hm))
              (ih X Y' (by omega) hX (fun m hm => hY m (hsub m hm)) hXnd hnd hXne hne
                (pair_symm37 n Y' X (fun m hm => hY m (hsub m hm)) hX hP')))
      · have hA' : ∀ x ∈ X, ∀ x' ∈ X, InSpan37 n Y (xorM145 x x') := by
          intro x hx x' hx'
          by_cases h : InSpan37 n Y (xorM145 x x')
          · exact h
          · exact absurd ⟨x, hx, x', hx', h⟩ hA
        have hB' : ∀ y ∈ Y, ∀ y' ∈ Y, InSpan37 n X (xorM145 y y') := by
          intro y hy y' hy'
          by_cases h : InSpan37 n X (xorM145 y y')
          · exact h
          · exact absurd ⟨y, hy, y', hy', h⟩ hB
        exact base_all37 n X Y hX hY hXne hYne hA' hB'

/-- The support of the fixed part `A` of the spectrum (the constant included). -/
def suppFix37 (n : Nat) (c : List Bool → Int) (v : List Bool) : List (List Bool) :=
  (allMasks n).filter (fun w => decide (fixPart37 v c w % 3 ≠ 0))

/-- The support of the changed part `B` of the spectrum. -/
def suppFlip37 (n : Nat) (c : List Bool → Int) (v : List Bool) : List (List Bool) :=
  (allMasks n).filter (fun w => decide (flipPart37 v c w % 3 ≠ 0))

theorem mem_suppFix37 (n : Nat) (c : List Bool → Int) (v w : List Bool) :
    w ∈ suppFix37 n c v ↔ w.length = n ∧ dotB w v = false ∧ c w % 3 ≠ 0 := by
  unfold suppFix37
  rw [List.mem_filter, mem_allMasks_iff145]
  simp only [decide_eq_true_eq]
  rw [fix_supp37]

theorem mem_suppFlip37 (n : Nat) (c : List Bool → Int) (v w : List Bool) :
    w ∈ suppFlip37 n c v ↔ w.length = n ∧ dotB w v = true ∧ c w % 3 ≠ 0 := by
  unfold suppFlip37
  rw [List.mem_filter, mem_allMasks_iff145]
  simp only [decide_eq_true_eq]
  rw [flip_supp37]

theorem period2f37 (n : Nat) (c : List Bool → Int) (v : List Bool) (hv : v ∈ allMasks n)
    (hp : IsPeriod37 n c v) (a : List Bool) (ha : a ∈ freqs37 n c) (hav : dotB a v = false)
    (b : List Bool) (hb : b ∈ freqs37 n c) (hbv : dotB b v = true) :
    2 * rank37 n c ≤ nc145 n c + 2 := by
  obtain ⟨hal, haz, hac⟩ := (mem_freqs37 n c a).mp ha
  obtain ⟨hbl, hbz, hbc⟩ := (mem_freqs37 n c b).mp hb
  have hX : ∀ m ∈ suppFix37 n c v, m.length = n := fun m hm =>
    ((mem_suppFix37 n c v m).mp hm).1
  have hY : ∀ m ∈ suppFlip37 n c v, m.length = n := fun m hm =>
    ((mem_suppFlip37 n c v m).mp hm).1
  have hXnd : (suppFix37 n c v).Nodup := List.Pairwise.filter _ (nodup_allMasks145 n)
  have hYnd : (suppFlip37 n c v).Nodup := List.Pairwise.filter _ (nodup_allMasks145 n)
  have haX : a ∈ suppFix37 n c v := (mem_suppFix37 n c v a).mpr ⟨hal, hav, hac⟩
  have hbY : b ∈ suppFlip37 n c v := (mem_suppFlip37 n c v b).mpr ⟨hbl, hbv, hbc⟩
  have hXne : suppFix37 n c v ≠ [] := fun h => by
    rw [h] at haX
    simp at haX
  have hYne : suppFlip37 n c v ≠ [] := fun h => by
    rw [h] at hbY
    simp at hbY
  have hP : Pair37 (suppFix37 n c v) (suppFlip37 n c v) := by
    intro α hα β hβ
    obtain ⟨hαl, hαd, hαc⟩ := (mem_suppFix37 n c v α).mp hα
    obtain ⟨hβl, hβd, hβc⟩ := (mem_suppFlip37 n c v β).mp hβ
    obtain ⟨α', hα'm, β', hβ'm, _, hne2, hsum, hα'f, hβ'f⟩ := period_nus37 n c v hv hp α β
      (mem_allMasks_iff145.mpr hαl) (mem_allMasks_iff145.mpr hβl)
      ((fix_supp37 v c α).mpr ⟨hαd, hαc⟩) ((flip_supp37 v c β).mpr ⟨hβd, hβc⟩)
    obtain ⟨hα'd, hα'c⟩ := (fix_supp37 v c α').mp hα'f
    obtain ⟨hβ'd, hβ'c⟩ := (flip_supp37 v c β').mp hβ'f
    exact ⟨α', (mem_suppFix37 n c v α').mpr ⟨mem_allMasks_iff145.mp hα'm, hα'd, hα'c⟩, β',
      (mem_suppFlip37 n c v β').mpr ⟨mem_allMasks_iff145.mp hβ'm, hβ'd, hβ'c⟩, hne2, hsum⟩
  have hB := pair_bound37 n _ (suppFix37 n c v) (suppFlip37 n c v) (Nat.le_refl _) hX hY hXnd
    hYnd hXne hYne hP
  have hXY : ∀ m ∈ suppFix37 n c v ++ suppFlip37 n c v, m.length = n := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hX m hm
    · exact hY m hm
  have hDsp : ∀ d ∈ greedy145 n [] (freqs37 n c),
      InSpan37 n (suppFix37 n c v ++ suppFlip37 n c v) d := by
    intro d hd
    obtain ⟨hdl, _, hdc⟩ := (mem_freqs37 n c d).mp (greedy_freqs_mem37 n c d hd)
    refine inSpan_mem37 n _ hXY d ?_
    cases hdv : dotB d v
    · exact List.mem_append_left _ ((mem_suppFix37 n c v d).mpr ⟨hdl, hdv, hdc⟩)
    · exact List.mem_append_right _ ((mem_suppFlip37 n c v d).mpr ⟨hdl, hdv, hdc⟩)
  obtain ⟨hD1, hD2⟩ := hB _ (greedy_freqs_length37 n c) (greedy_freqs_indep37 n c) hDsp
  have hr : rank37 n c = (greedy145 n [] (freqs37 n c)).length := rfl
  have hzY : zerosM145 n ∉ suppFlip37 n c v := fun h => by
    have := ((mem_suppFlip37 n c v _).mp h).2.1
    rw [dotB_zerosM145] at this
    exact absurd this (by decide)
  have hWnd : ((suppFix37 n c v).erase (zerosM145 n) ++ suppFlip37 n c v).Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.erase _ hXnd, hYnd, fun x hx y hy hxy => ?_⟩
    have h1 := ((mem_suppFix37 n c v x).mp (List.mem_of_mem_erase hx)).2.1
    have h2 := ((mem_suppFlip37 n c v y).mp hy).2.1
    rw [hxy] at h1
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hWsub : ∀ w ∈ (suppFix37 n c v).erase (zerosM145 n) ++ suppFlip37 n c v,
      w ∈ freqs37 n c := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨hwl, _, hwc⟩ := (mem_suppFix37 n c v w).mp (List.mem_of_mem_erase hw)
      have hwz : w ≠ zerosM145 n := fun h =>
        (List.Nodup.not_mem_erase hXnd : zerosM145 n ∉ (suppFix37 n c v).erase (zerosM145 n))
          (h ▸ hw)
      exact (mem_freqs37 n c w).mpr ⟨hwl, hwz, hwc⟩
    · obtain ⟨hwl, _, hwc⟩ := (mem_suppFlip37 n c v w).mp hw
      have hwz : w ≠ zerosM145 n := fun h => hzY (h ▸ hw)
      exact (mem_freqs37 n c w).mpr ⟨hwl, hwz, hwc⟩
  have hW : ((suppFix37 n c v).erase (zerosM145 n) ++ suppFlip37 n c v).length ≤ nc145 n c := by
    rw [nc_eq_length_freqs37]
    exact nodup_length_le_gen145 _ _ hWnd hWsub
  rw [List.length_append] at hW
  by_cases h0 : zerosM145 n ∈ suppFix37 n c v
  · have he := List.length_erase_of_mem h0
    have hpos : 0 < (suppFix37 n c v).length := List.length_pos_of_mem h0
    have h2 := hD2 (Or.inl h0)
    rw [hr]
    omega
  · have he : (suppFix37 n c v).erase (zerosM145 n) = suppFix37 n c v :=
      List.erase_of_not_mem h0
    rw [he] at hW
    rw [hr]
    omega
