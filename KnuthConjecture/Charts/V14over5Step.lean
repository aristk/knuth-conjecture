import KnuthConjecture.Charts.V14over5Hidden

theorem hdec_never3_145 (h r : Nat) (f : List Bool → Int) (hNf : Never3_145 (h + r) f) :
    ∀ z ∈ allMasks h, (kap145 h r f + ((clOf145 h r f).map
      (fun w => f w * chiZ (w.take h) z)).sum) % 3 ≠ 0 := by
  intro z hz hzero
  have h1 := spec_hidden145 h r f z (mem_allMasks_iff145.mp hz)
  have h2 := hNf (z ++ zerosM145 r) (mem_allMasks_iff145.mpr (by
    rw [List.length_append, mem_allMasks_iff145.mp hz, length_zerosM145]))
  omega

/-- Multiplication by a sign sends a nonzero residue to either nonzero residue. -/
theorem signed_match145 (a b : Int) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ∃ s, (a * signZ s) % 3 = b % 3 := by
  by_cases same : a % 3 = b % 3
  · exact ⟨false, by simpa [signZ] using same⟩
  have sum : a % 3 + b % 3 = 3 := by omega
  refine ⟨true, ?_⟩
  simp [signZ]
  omega

/-- Choose the first sign so that the residual target is nonzero.
The second sign can then meet it. -/
theorem signed_pair145 (a b c r : Int) (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    ∃ p q, (c + (a * signZ p + b * signZ q)) % 3 = r % 3 := by
  obtain ⟨p,hp⟩ : ∃ p, (r - c - a * signZ p) % 3 ≠ 0 := by
    by_cases h : (r - c - a) % 3 = 0
    · refine ⟨true, ?_⟩
      simp only [show signZ true = -1 from rfl, Int.mul_neg, Int.mul_one]
      omega
    exact ⟨false,by simpa [signZ] using h⟩
  obtain ⟨q,hq⟩ := signed_match145 b _ hb hp
  exact ⟨p,q,by omega⟩

/-- Two hidden classes whose hidden parts span `F_2^2` cannot occur: the four sign patterns of
    the two characters all occur, and `kappa ± p ± q` takes every residue mod `3`. -/
theorem e2_false145 (r : Nat) (f : List Bool → Int) (hNf : Never3_145 (2 + r) f)
    (hAnn : Ann0_145 2 ((clOf145 2 r f).map (fun w => w.take 2)))
    (hl : (clOf145 2 r f).length = 2) : False := by
  have hdec := hdec_never3_145 2 r f hNf
  have hmem := fun w (hw : w ∈ clOf145 2 r f) => (mem_clOf145 2 r f w).mp hw
  generalize clOf145 2 r f = cl at hl hAnn hdec hmem
  rcases cl with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, t⟩⟩⟩
  · simp at hl
  · simp at hl
  · have m1 := hmem w₁ List.mem_cons_self
    have m2 := hmem w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hlen1 : (w₁.take 2).length = 2 := by
      rw [List.length_take]
      have := m1.1
      omega
    have hlen2 : (w₂.take 2).length = 2 := by
      rw [List.length_take]
      have := m2.1
      omega
    have hB : ∀ b ∈ [w₁.take 2, w₂.take 2], b.length = 2 := by
      intro b hb
      rcases List.mem_cons.mp hb with e | e
      · rw [e]
        exact hlen1
      · rcases List.mem_cons.mp e with e | e
        · rw [e]
          exact hlen2
        · cases e
    have hsurj := fun (t : List Bool) (ht : t ∈ allMasks 2) =>
      phi_surj145 2 [w₁.take 2, w₂.take 2] hB hAnn rfl ht
    obtain ⟨p,q,sum⟩ := signed_pair145 (f w₁) (f w₂) (kap145 2 r f) 0 m1.2.2 m2.2.2
    obtain ⟨y,hy,e⟩ := hsurj [p,q] (mem_allMasks_iff145.mpr rfl)
    simp only [phi145, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    rw [Int.zero_emod] at sum
    apply hdec y hy
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
      chiZ, e.1, e.2] using sum
  · simp at hl

/-- The spectrum of `f_0 + s f_1` with `f_1` supported (mod `3`) at one point `α₁`. -/
theorem spec_two145 (r : Nat) (f0 f1 : List Bool → Int) (s : Int) (hs : s = 1 ∨ s = -1)
    (α₁ : List Bool) (hα₁ : α₁ ∈ allMasks r)
    (h1 : ∀ α ∈ allMasks r, f1 α % 3 ≠ 0 → α = α₁) (u : List Bool) :
    spec145 r (fun w => f0 w + s * f1 w) u % 3
      = (spec145 r f0 u + s * (f1 α₁ * chiZ α₁ u)) % 3 := by
  unfold spec145
  have e : ∀ w ∈ allMasks r, ((f0 w + s * f1 w) * chiZ w u) % 3
      = (f0 w * chiZ w u + s * (if w = α₁ then f1 w * chiZ w u else 0)) % 3 := by
    intro w hw
    by_cases hwa : w = α₁
    · rw [ite_eq_left hwa]
      rw [Int.add_mul, Int.mul_assoc]
    · rw [ite_eq_right hwa]
      have hz : f1 w % 3 = 0 := by
        by_cases hz : f1 w % 3 = 0
        · exact hz
        · exact absurd (h1 w hw hz) hwa
      rcases hs with rfl | rfl <;> rcases chiZ_pm w u with e | e <;> rw [e] <;> omega
  rw [sum_emod145 (allMasks r) _ _ e, sum_map_add_int, sum_map_mul_left_int,
    sum_indicator_gen145 (allMasks r) (nodup_allMasks145 r) α₁ hα₁ (fun w => f1 w * chiZ w u)]

/-- One hidden class in one hidden dimension forces the slice `f (false :: ·)` to vanish mod `3`:
    at both signs the value `kappa ± p` is nonzero, so `kappa ≡ 0` at every visible point. -/
theorem e1_slice145 (r : Nat) (f : List Bool → Int) (hNf : Never3_145 (1 + r) f)
    (hl : (clOf145 1 r f).length = 1) : ∀ α ∈ allMasks r, f (false :: α) % 3 = 0 := by
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, clOf145 1 r f = [w₁] := by
    rcases hcl : clOf145 1 r f with _ | ⟨w₁, _ | ⟨w₂, t⟩⟩
    · rw [hcl] at hl
      simp at hl
    · exact ⟨w₁, rfl⟩
    · rw [hcl] at hl
      simp at hl
  have hm := (mem_clOf145 1 r f w₁).mp (by rw [hw₁]; exact List.mem_cons_self)
  obtain ⟨α₁, hα₁⟩ : ∃ α₁, w₁ = true :: α₁ := by
    rcases w₁ with _ | ⟨b, α⟩
    · have := hm.1
      simp at this
      exfalso
      omega
    · cases b
      · exact absurd rfl hm.2.1
      · exact ⟨α, rfl⟩
  subst hα₁
  have hα₁len : α₁.length = r := by
    have := hm.1
    simp at this
    omega
  have hα₁mem : α₁ ∈ allMasks r := mem_allMasks_iff145.mpr hα₁len
  have hsingle : ∀ α ∈ allMasks r, f (true :: α) % 3 ≠ 0 → α = α₁ := by
    intro α hα hne
    have hin : true :: α ∈ clOf145 1 r f := by
      rw [mem_clOf145]
      refine ⟨by simp [mem_allMasks_iff145.mp hα]; omega, ?_, hne⟩
      intro h
      have := congrArg (fun l => l.head?) h
      simp [zerosM145] at this
    rw [hw₁] at hin
    have := List.mem_singleton.mp hin
    exact (List.cons.inj this).2
  have hNf' : Never3_145 (r + 1) f := by
    rw [Nat.add_comm r 1]
    exact hNf
  have hsp : ∀ x : Bool, ∀ u ∈ allMasks r,
      (spec145 r (fun w => f (false :: w)) u + signZ x * (f (true :: α₁) * chiZ α₁ u)) % 3 ≠ 0 := by
    intro x u hu
    have h1 := hNf' (x :: u) (mem_allMasks_iff145.mpr (by
      simp [mem_allMasks_iff145.mp hu]))
    rw [spec_split145 r f x u] at h1
    have h2 := spec_two145 r (fun w => f (false :: w)) (fun w => f (true :: w)) (signZ x)
      (signZ_pm x) α₁ hα₁mem hsingle u
    omega
  have hp : f (true :: α₁) % 3 ≠ 0 := hm.2.2
  have hk : ∀ u ∈ allMasks r, spec145 r (fun w => f (false :: w)) u % 3 = 0 := by
    intro u hu
    apply Classical.byContradiction
    intro nz
    let d := f (true :: α₁) * chiZ α₁ u
    have nd : d % 3 ≠ 0 := by
      unfold d
      rcases chiZ_pm α₁ u with eq | eq <;> rw [eq] <;> omega
    obtain ⟨p,m⟩ := signed_match145 d (-spec145 r (fun w => f (false :: w)) u) nd (by omega)
    apply hsp p u hu
    rw [Int.mul_comm (signZ p)]
    unfold d at m
    omega
  exact spec_zero145 r (fun w => f (false :: w)) hk

theorem ann0_of_span145 (n : Nat) (G L : List (List Bool)) (hG : ∀ g ∈ G, g.length = n)
    (hL : Ann0_145 n L) (hs : ∀ v ∈ L, ∃ x ∈ allMasks G.length, comb145 n G x = v) :
    Ann0_145 n G := by
  intro y hy hort
  apply hL y hy
  intro b hb
  obtain ⟨x, hx, rfl⟩ := hs b hb
  rw [dotB_comb145 n G hG x y (mem_allMasks_iff145.mp hx) (mem_allMasks_iff145.mp hy),
    map_dotB_zero145 hort]
  exact dotB_zerosM_right145 _ _

theorem dotB_split145 (h r : Nat) (w yh yv : List Bool) (hw : w.length = h + r)
    (hyh : yh.length = h) :
    dotB w (yh ++ yv) = xor (dotB (w.take h) yh) (dotB (w.drop h) yv) := by
  have hl : (w.take h).length = yh.length := by
    rw [List.length_take, hyh]
    omega
  have := dotB_append145 (w.take h) (w.drop h) yh yv hl
  rw [List.take_append_drop] at this
  exact this

/-- Three hidden dimensions and four hidden classes: the unit vectors of the visible part and the
    hidden classes together span `F_2^(3 + r)` and lie in the support of `f`, so the induction
    hypothesis `TG` applies to `f` itself. -/
theorem e3_tg145 (r : Nat) (hTG : TG145 (3 + r)) (f : List Bool → Int)
    (hNf : Never3_145 (3 + r) f)
    (hAnn : Ann0_145 3 ((clOf145 3 r f).map (fun w => w.take 3)))
    (hunits : ∀ j, j < r → f (zerosM145 3 ++ unitM145 r j) % 3 ≠ 0) :
    3 * (3 + r) ≤ nc145 (3 + r) f + 5 := by
  obtain ⟨L, hL⟩ : ∃ L : List (List Bool),
      L = ((List.range r).map (fun j => zerosM145 3 ++ unitM145 r j)) ++ clOf145 3 r f :=
    ⟨_, rfl⟩
  have hLrows : ∀ w ∈ L, w.length = 3 + r := by
    intro w hw
    rw [hL] at hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
      rw [List.length_append, length_zerosM145, length_unitM145]
    · exact ((mem_clOf145 3 r f w).mp hw).1
  have hLsupp : ∀ w ∈ L, f w % 3 ≠ 0 := by
    intro w hw
    rw [hL] at hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact hunits j (List.mem_range.mp hj)
    · exact ((mem_clOf145 3 r f w).mp hw).2.2
  have hLAnn : Ann0_145 (3 + r) L := by
    intro y hy hort
    have hyl : y.length = 3 + r := mem_allMasks_iff145.mp hy
    have hyh : (y.take 3).length = 3 := by
      rw [List.length_take]
      omega
    have hyv : (y.drop 3).length = r := by
      rw [List.length_drop]
      omega
    have hy' : y = y.take 3 ++ y.drop 3 := (List.take_append_drop 3 y).symm
    have hv : y.drop 3 = zerosM145 r := by
      apply eq_zeros_of_getD145 r _ hyv
      intro j hj
      have hmem : zerosM145 3 ++ unitM145 r j ∈ L := by
        rw [hL]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      have h1 := hort _ hmem
      rw [hy', dotB_split145 3 r _ (y.take 3) (y.drop 3)
        (by rw [List.length_append, length_zerosM145, length_unitM145]) hyh,
        List.take_left' (length_zerosM145 3), List.drop_left' (length_zerosM145 3),
        dotB_zerosM145, dotB_unitM145 r j _ hyv] at h1
      simpa using h1
    have hh : y.take 3 = zerosM145 3 := by
      apply hAnn _ (mem_allMasks_iff145.mpr hyh)
      intro b hb
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      have hmem : w ∈ L := by
        rw [hL]
        exact List.mem_append_right _ hw
      have h1 := hort _ hmem
      rw [hy', dotB_split145 3 r w (y.take 3) (y.drop 3) (hLrows w hmem) hyh, hv,
        dotB_zerosM_right145] at h1
      simpa using h1
    rw [hy', hh, hv, zerosM_add145]
  obtain ⟨C, G, _, _, _, _, hGI, hGrows, hGspan, hGV⟩ := exists_basis_G145 (3 + r) L hLrows
  have hGAnn : Ann0_145 (3 + r) G := ann0_of_span145 (3 + r) G L hGrows hLAnn hGspan
  have h1 := length_ge_of_ann0_145 (3 + r) G hGrows hGAnn
  have h2 := hTG f G hNf hGrows hGI (fun g hg => hLsupp g (hGV g hg))
  omega

theorem two_countP145 {α : Type} (L : List α) (p : α → Bool) (a b : α) (hab : a ≠ b)
    (ha : a ∈ L) (hb : b ∈ L) (hpa : p a = true) (hpb : p b = true) : 2 ≤ L.countP p := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    by_cases hxa : x = a
    · subst hxa
      have hb' : b ∈ L := by
        rcases List.mem_cons.mp hb with e | e
        · exact absurd e.symm hab
        · exact e
      have := List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
      rw [List.countP_cons_of_pos hpa]
      omega
    · by_cases hxb : x = b
      · subst hxb
        have ha' : a ∈ L := by
          rcases List.mem_cons.mp ha with e | e
          · exact absurd e.symm hxa
          · exact e
        have := List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
        rw [List.countP_cons_of_pos hpb]
        omega
      · have ha' : a ∈ L := by
          rcases List.mem_cons.mp ha with e | e
          · exact absurd e.symm hxa
          · exact e
        have hb' : b ∈ L := by
          rcases List.mem_cons.mp hb with e | e
          · exact absurd e.symm hxb
          · exact e
        have := ih ha' hb'
        have h3 : L.countP p ≤ (x :: L).countP p := by
          rw [List.countP_cons]
          omega
        omega

/-- Both values nonzero mod `3`. -/
def nS145 (n : Nat) (g f : List Bool → Int) : Nat :=
  (allMasks n).countP (fun x => decide (g x % 3 ≠ 0 ∧ f x % 3 ≠ 0))

/-- `g` nonzero and `f` zero mod `3`. -/
def nA145 (n : Nat) (g f : List Bool → Int) : Nat :=
  (allMasks n).countP (fun x => decide (g x % 3 ≠ 0 ∧ f x % 3 = 0))

/-- `g` zero and `f` nonzero mod `3`. -/
def nC145 (n : Nat) (g f : List Bool → Int) : Nat :=
  (allMasks n).countP (fun x => decide (g x % 3 = 0 ∧ f x % 3 ≠ 0))

theorem supp_g145 (n : Nat) (g f : List Bool → Int) :
    supp145 n g = nS145 n g f + nA145 n g f := by
  unfold supp145 nS145 nA145
  apply countP_add145
  intro x _
  by_cases hf : f x % 3 = 0 <;> simp [hf]

theorem supp_f145 (n : Nat) (g f : List Bool → Int) :
    supp145 n f = nS145 n g f + nC145 n g f := by
  unfold supp145 nS145 nC145
  apply countP_add145
  intro x _
  by_cases hg : g x % 3 = 0 <;> simp [hg]

theorem unitM_ne_zeros145 : ∀ (n j : Nat), j < n → unitM145 n j ≠ zerosM145 n
  | 0, j, h => by omega
  | n + 1, 0, _ => by
    intro e
    have := (List.cons.inj e).1
    cases this
  | n + 1, j + 1, h => by
    intro e
    exact unitM_ne_zeros145 n j (by omega) (List.cons.inj e).2

/-- With no class on the zero hidden part, the support of `f` is the set of hidden classes. -/
theorem supp_hidden145 (h r : Nat) (f : List Bool → Int)
    (hz : ∀ α ∈ allMasks r, f (zerosM145 h ++ α) % 3 = 0) :
    supp145 (h + r) f = (clOf145 h r f).length := by
  unfold supp145 clOf145
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro x hx
  have hxl : x.length = h + r := mem_allMasks_iff145.mp hx
  simp only [decide_eq_true_eq]
  constructor
  · intro hne
    refine ⟨?_, hne⟩
    intro htk
    have e : x = zerosM145 h ++ x.drop h := by
      conv => lhs; rw [← List.take_append_drop h x]
      rw [htk]
    have hd : x.drop h ∈ allMasks r := mem_allMasks_iff145.mpr (by rw [List.length_drop]; omega)
    have := hz _ hd
    rw [← e] at this
    exact hne this
  · intro hh
    exact hh.2

/-- The core step.  In coordinates `F_2^(h + r)` (hidden first), `g` is the visible function
    `c_0 + c_1` (supported on zero hidden part, units supported) and `f` the hidden function
    `c_0 - c_1`.  The classes of the pair `(g, f)` satisfy
    `3 (h + r + 1) <= S + 2 A + 2 C + 2`. -/
theorem step_new145 (h r : Nat) (hTG : TG145 (h + r)) (f g : List Bool → Int)
    (hNf : Never3_145 (h + r) f) (hNg : Never3_145 (h + r) g)
    (hg0 : g (zerosM145 (h + r)) % 3 ≠ 0) (hf0 : f (zerosM145 (h + r)) % 3 = 0)
    (hH4 : ∀ x ∈ allMasks (h + r), g x % 3 ≠ 0 → x.take h = zerosM145 h)
    (hH5 : ∀ j, j < r → g (zerosM145 h ++ unitM145 r j) % 3 ≠ 0)
    (hAnn : Ann0_145 h ((clOf145 h r f).map (fun w => w.take h)))
    (hvis : 3 * r ≤ supp145 (h + r) g + 2)
    (hr0 : supp145 (h + r) g = 1 → r = 0) :
    3 * (h + r + 1) ≤ nS145 (h + r) g f + 2 * nA145 (h + r) g f + 2 * nC145 (h + r) g f + 2 := by
  have hSg := supp_g145 (h + r) g f
  have hSf := supp_f145 (h + r) g f
  have hpg := parity145 (h + r) g hNg
  have hpf := parity145 (h + r) f hNf
  have hzero : zerosM145 (h + r) ∈ allMasks (h + r) :=
    mem_allMasks_iff145.mpr (length_zerosM145 _)
  have hA1 : 1 ≤ nA145 (h + r) g f := by
    have h1 : decide (g (zerosM145 (h + r)) % 3 ≠ 0 ∧ f (zerosM145 (h + r)) % 3 = 0) = true := by
      simp [hg0, hf0]
    have h2 : 0 < (allMasks (h + r)).countP
        (fun x => decide (g x % 3 ≠ 0 ∧ f x % 3 = 0)) :=
      List.countP_pos_iff.mpr ⟨zerosM145 (h + r), hzero, h1⟩
    exact h2
  have hcl_mem : ∀ w ∈ clOf145 h r f,
      w.length = h + r ∧ w.take h ≠ zerosM145 h ∧ f w % 3 ≠ 0 :=
    fun w hw => (mem_clOf145 h r f w).mp hw
  have hc1 : h ≤ (clOf145 h r f).length := by
    have := length_ge_of_ann0_145 h ((clOf145 h r f).map (fun w => w.take h)) (by
      intro b hb
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      rw [List.length_take, (hcl_mem w hw).1]
      omega) hAnn
    simpa using this
  have hc2 : 2 * h ≤ (clOf145 h r f).length + 2 :=
    hidden_bound145 h (clOf145 h r f) f (kap145 h r f) (fun w hw => (hcl_mem w hw).2.2)
      (fun w hw => by rw [(hcl_mem w hw).1]; omega) hAnn (hdec_never3_145 h r f hNf)
  have hcc : (clOf145 h r f).length ≤ nC145 (h + r) g f := by
    unfold clOf145 nC145
    rw [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro x hx hp
    simp only [decide_eq_true_eq] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_cases hz : g x % 3 = 0
    · exact hz
    · exact absurd (hH4 x hx hz) hp.1
  rcases core_arith145 (nS145 (h + r) g f) (nA145 (h + r) g f) (nC145 (h + r) g f) h r
      (clOf145 h r f).length hA1 (by omega) (by omega) (by omega) hc1 hc2 hcc with
    hgoal | ⟨hh, hC, hA, hc⟩ | ⟨hh, hC, hA, hc⟩ | ⟨hh, hC, hA, hc⟩
  · exact hgoal
  · subst hh
    have hz := e1_slice145 r f hNf hc
    have hsupp := supp_hidden145 1 r f (fun α hα => hz α hα)
    have hr : r = 0 := hr0 (by omega)
    omega
  · subst hh
    exact (e2_false145 r f hNf hAnn hc).elim
  · subst hh
    have hunits : ∀ j, j < r → f (zerosM145 3 ++ unitM145 r j) % 3 ≠ 0 := by
      intro j hj hfz
      have hne : zerosM145 3 ++ unitM145 r j ≠ zerosM145 (3 + r) := by
        intro e
        rw [zerosM_add145] at e
        exact unitM_ne_zeros145 r j hj (List.append_cancel_left e)
      have hmem : zerosM145 3 ++ unitM145 r j ∈ allMasks (3 + r) :=
        mem_allMasks_iff145.mpr (by rw [List.length_append, length_zerosM145, length_unitM145])
      have h1 : decide (g (zerosM145 (3 + r)) % 3 ≠ 0 ∧ f (zerosM145 (3 + r)) % 3 = 0) = true := by
        simp [hg0, hf0]
      have h2 : decide (g (zerosM145 3 ++ unitM145 r j) % 3 ≠ 0
          ∧ f (zerosM145 3 ++ unitM145 r j) % 3 = 0) = true := by
        simp [hH5 j hj, hfz]
      have h3 := two_countP145 (allMasks (3 + r))
        (fun x => decide (g x % 3 ≠ 0 ∧ f x % 3 = 0)) (zerosM145 (3 + r))
        (zerosM145 3 ++ unitM145 r j) (Ne.symm hne) hzero hmem h1 h2
      have h4 : 2 ≤ nA145 (3 + r) g f := h3
      omega
    have hE3 := e3_tg145 r hTG f hNf hAnn hunits
    have hs := supp_nc145 (3 + r) f
    rw [ite_eq_right (by omega)] at hs
    omega

/-- The hidden parts of the hidden classes span `F_2^h` when the supports of the visible and
    the hidden function together span `F_2^(h + r)`. -/
theorem hidden_ann0_145 (h r : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = h + r)
    (hI : Indep145 (h + r) B) (hA : Ann0_145 (h + r) B) (hlen : B.length = h + r)
    (cp cm : List Bool → Int)
    (hU : ∀ y ∈ allMasks (h + r), (∀ w ∈ allMasks (h + r),
      (cp w % 3 ≠ 0 ∨ cm w % 3 ≠ 0) → dotB w y = false) → y = zerosM145 (h + r))
    (hH4 : ∀ x ∈ allMasks (h + r), cp (comb145 (h + r) B x) % 3 ≠ 0 → x.take h = zerosM145 h) :
    Ann0_145 h ((clOf145 h r (fun x => cm (comb145 (h + r) B x))).map (fun w => w.take h)) := by
  intro yh hyh hort
  have hyhl : yh.length = h := mem_allMasks_iff145.mp hyh
  have ht : yh ++ zerosM145 r ∈ allMasks (h + r) :=
    mem_allMasks_iff145.mpr (by rw [List.length_append, hyhl, length_zerosM145])
  obtain ⟨y, hy, hphi⟩ := phi_surj145 (h + r) B hB hA hlen ht
  have hyl : y.length = h + r := mem_allMasks_iff145.mp hy
  have hort' : ∀ w ∈ allMasks (h + r), (cp w % 3 ≠ 0 ∨ cm w % 3 ≠ 0) → dotB w y = false := by
    intro w hw hne
    obtain ⟨x, hx, hxw⟩ := comb_surj145 (h + r) B hB hI hlen hw
    have hxl : x.length = h + r := mem_allMasks_iff145.mp hx
    have e1 : dotB w y = dotB x (yh ++ zerosM145 r) := by
      rw [← hxw, dotB_comb145 (h + r) B hB x y (by rw [hxl, hlen]) hyl]
      exact congrArg (dotB x) hphi
    rw [e1, dotB_split145 h r x yh (zerosM145 r) hxl hyhl, dotB_zerosM_right145, Bool.xor_false]
    by_cases hz : x.take h = zerosM145 h
    · rw [hz, dotB_zerosM145]
    · have hcm : cm w % 3 ≠ 0 := by
        rcases hne with h1 | h1
        · exact absurd (hH4 x hx (by rw [hxw]; exact h1)) hz
        · exact h1
      apply hort (x.take h)
      refine List.mem_map.mpr ⟨x, ?_, rfl⟩
      rw [mem_clOf145]
      exact ⟨hxl, hz, by show cm (comb145 (h + r) B x) % 3 ≠ 0; rw [hxw]; exact hcm⟩
  have hy0 := hU y hy hort'
  rw [hy0, phi_zeros145 (h + r) B hlen, zerosM_add145] at hphi
  exact ((List.append_inj hphi (by rw [length_zerosM145, hyhl])).1).symm

/-- The class counts do not change under a change of coordinates. -/
theorem counts_comb145 (n : Nat) (B : List (List Bool)) (hB : ∀ b ∈ B, b.length = n)
    (hI : Indep145 n B) (hlen : B.length = n) (g f : List Bool → Int) :
    nS145 n (fun x => g (comb145 n B x)) (fun x => f (comb145 n B x)) = nS145 n g f ∧
    nA145 n (fun x => g (comb145 n B x)) (fun x => f (comb145 n B x)) = nA145 n g f ∧
    nC145 n (fun x => g (comb145 n B x)) (fun x => f (comb145 n B x)) = nC145 n g f :=
  ⟨countP_comb145 n B hB hI hlen (fun w => decide (g w % 3 ≠ 0 ∧ f w % 3 ≠ 0)),
   countP_comb145 n B hB hI hlen (fun w => decide (g w % 3 ≠ 0 ∧ f w % 3 = 0)),
   countP_comb145 n B hB hI hlen (fun w => decide (g w % 3 = 0 ∧ f w % 3 ≠ 0))⟩

/-- The two-function step.  `cp = c_0 + c_1` and `cm = c_0 - c_1` never vanish mod `3`, `cp` has a
    nonzero constant coefficient and `cm` a zero one, and the supports of the two together span
    `F_2^M`; given the lemma in dimensions `M` (`TC`, `TG`), the classes satisfy
    `3 (M + 1) <= S + 2 A + 2 C + 2`. -/
theorem hv145 (M : Nat) (hTC : TC145 M) (hTG : TG145 M) (cp cm : List Bool → Int)
    (hNp : Never3_145 M cp) (hNm : Never3_145 M cm)
    (hp0 : cp (zerosM145 M) % 3 ≠ 0) (hm0 : cm (zerosM145 M) % 3 = 0)
    (hU : ∀ y ∈ allMasks M, (∀ w ∈ allMasks M,
      (cp w % 3 ≠ 0 ∨ cm w % 3 ≠ 0) → dotB w y = false) → y = zerosM145 M) :
    3 * (M + 1) ≤ nS145 M cp cm + 2 * nA145 M cp cm + 2 * nC145 M cp cm + 2 := by
  obtain ⟨Vl, hVl⟩ : ∃ Vl : List (List Bool), Vl = (allMasks M).filter
      (fun w => decide (w ≠ zerosM145 M ∧ cp w % 3 ≠ 0)) := ⟨_, rfl⟩
  have hVmem : ∀ w, w ∈ Vl ↔ w.length = M ∧ w ≠ zerosM145 M ∧ cp w % 3 ≠ 0 := by
    intro w
    rw [hVl, List.mem_filter, mem_allMasks_iff145, decide_eq_true_eq]
  have hVrows : ∀ v ∈ Vl, v.length = M := fun v hv => ((hVmem v).mp hv).1
  obtain ⟨C, G, hrows, hlen, hbI, hbA, hGI, hGrows, hGspan, hGV⟩ :=
    exists_basis_G145 M Vl hVrows
  have hGsupp : ∀ g ∈ G, cp g % 3 ≠ 0 := fun g hg => ((hVmem g).mp (hGV g hg)).2.2
  have hTC' := hTC cp G hNp hp0 hGrows hGI hGsupp
  have hsn := supp_nc145 M cp
  rw [ite_eq_left hp0] at hsn
  have hr0old : nc145 M cp = 0 → G.length = 0 := by
    intro h0
    have hVlen : Vl.length = 0 := by
      rw [hVl, ← List.countP_eq_length_filter]
      exact h0
    have hnil : Vl = [] := List.eq_nil_of_length_eq_zero hVlen
    have hGnil : G = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro g hg
      have := hGV g hg
      rw [hnil] at this
      simp at this
    rw [hGnil]
    rfl
  have hM : M = C.length + G.length := by
    rw [← List.length_append]
    exact hlen.symm
  subst hM
  have hlen' : (C ++ G).length = C.length + G.length := List.length_append
  have hmemB : ∀ x, x ∈ allMasks (C.length + G.length) → x ∈ allMasks (C ++ G).length := by
    intro x hx
    rw [hlen']
    exact hx
  have hz0 : comb145 (C.length + G.length) (C ++ G) (zerosM145 (C.length + G.length))
      = zerosM145 (C.length + G.length) := by
    have := comb_zerosM145 (C.length + G.length) (C ++ G)
    rw [hlen'] at this
    exact this
  -- adapted coordinates
  have hH4 : ∀ x ∈ allMasks (C.length + G.length),
      cp (comb145 (C.length + G.length) (C ++ G) x) % 3 ≠ 0 → x.take C.length = zerosM145 C.length := by
    intro x hx hne
    have hxl : x.length = C.length + G.length := mem_allMasks_iff145.mp hx
    by_cases hu : comb145 (C.length + G.length) (C ++ G) x = zerosM145 (C.length + G.length)
    · have hxz : x = zerosM145 (C.length + G.length) :=
        comb_inj145 (C.length + G.length) (C ++ G) hrows hbI (hmemB x hx)
          (hmemB _ (mem_allMasks_iff145.mpr (length_zerosM145 _))) (by rw [hu, hz0])
      rw [hxz, zerosM_add145, List.take_left' (length_zerosM145 _)]
    · have hum : comb145 (C.length + G.length) (C ++ G) x ∈ Vl := by
        rw [hVmem]
        exact ⟨length_comb145 _ _ hrows _, hu, hne⟩
      obtain ⟨y, hy, hye⟩ := hGspan _ hum
      have hyl : y.length = G.length := mem_allMasks_iff145.mp hy
      have e1 := comb_zeros_prefix145 (C.length + G.length) C G hGrows y
      have hx' : zerosM145 C.length ++ y ∈ allMasks (C ++ G).length :=
        mem_allMasks_iff145.mpr (by rw [List.length_append, length_zerosM145, hyl, hlen'])
      have := comb_inj145 (C.length + G.length) (C ++ G) hrows hbI (hmemB x hx) hx'
        (by rw [e1, hye])
      rw [this, List.take_left' (length_zerosM145 _)]
  have hH5 : ∀ j, j < G.length →
      cp (comb145 (C.length + G.length) (C ++ G) (zerosM145 C.length ++ unitM145 G.length j))
        % 3 ≠ 0 := by
    intro j hj
    rw [comb_zeros_prefix145 (C.length + G.length) C G hGrows, comb_unit145 _ G hGrows j hj]
    exact hGsupp _ (List.getElem_mem hj)
  have hNf := never3_reduce145 (C.length + G.length) (C ++ G) hrows hbI hbA hlen' cm hNm
  have hNg := never3_reduce145 (C.length + G.length) (C ++ G) hrows hbI hbA hlen' cp hNp
  have hAnn := hidden_ann0_145 C.length G.length (C ++ G) hrows hbI hbA hlen' cp cm hU hH4
  have hsupg := supp_reduce145 (C.length + G.length) (C ++ G) hrows hbI hlen' cp
  have hvis : 3 * G.length ≤ supp145 (C.length + G.length)
      (fun x => cp (comb145 (C.length + G.length) (C ++ G) x)) + 2 := by
    rw [hsupg]
    omega
  have hr0 : supp145 (C.length + G.length)
      (fun x => cp (comb145 (C.length + G.length) (C ++ G) x)) = 1 → G.length = 0 := by
    intro h1
    rw [hsupg] at h1
    exact hr0old (by omega)
  have key := step_new145 C.length G.length hTG
    (fun x => cm (comb145 (C.length + G.length) (C ++ G) x))
    (fun x => cp (comb145 (C.length + G.length) (C ++ G) x)) hNf hNg
    (by show cp (comb145 _ (C ++ G) (zerosM145 (C.length + G.length))) % 3 ≠ 0
        rw [hz0]
        exact hp0)
    (by show cm (comb145 _ (C ++ G) (zerosM145 (C.length + G.length))) % 3 = 0
        rw [hz0]
        exact hm0)
    hH4 hH5 hAnn hvis hr0
  obtain ⟨cS, cA, cC⟩ := counts_comb145 (C.length + G.length) (C ++ G) hrows hbI hlen' cp cm
  rw [cS, cA, cC] at key
  exact key

theorem mem_snoc145 (M : Nat) (v : List Bool) (hv : v ∈ allMasks (M + 1)) :
    ∃ β b, β.length = M ∧ v = β ++ [b] := by
  have hl := mem_allMasks_iff145.mp hv
  have hd : (v.drop M).length = 1 := by
    rw [List.length_drop]
    omega
  rcases hh : v.drop M with _ | ⟨b, rest⟩
  · rw [hh] at hd
    simp at hd
  · rw [hh] at hd
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hd)
    subst hr
    refine ⟨v.take M, b, by rw [List.length_take]; omega, ?_⟩
    conv => lhs; rw [← List.take_append_drop M v]
    rw [hh]

theorem spec_snoc145 (M : Nat) (c : List Bool → Int) (z : List Bool) (x : Bool)
    (hz : z.length = M) :
    spec145 (M + 1) c (z ++ [x])
      = spec145 M (fun β => c (β ++ [false]) + signZ x * c (β ++ [true])) z := by
  rw [spec_add145 M 1 c z [x] hz]
  unfold spec145
  congr 1
  apply List.map_congr_left
  intro β _
  have e : allMasks 1 = [[false], [true]] := rfl
  rw [e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : chiZ [false] [x] = 1 := by cases x <;> rfl
  have h2 : chiZ [true] [x] = signZ x := by cases x <;> rfl
  rw [h1, h2, Int.mul_one, Int.add_zero, Int.mul_comm (c (β ++ [true])) (signZ x)]

theorem never3_cof145 (M : Nat) (c : List Bool → Int) (hN : Never3_145 (M + 1) c) (x : Bool) :
    Never3_145 M (fun β => c (β ++ [false]) + signZ x * c (β ++ [true])) := by
  intro z hz
  have hm : z ++ [x] ∈ allMasks (M + 1) :=
    mem_allMasks_iff145.mpr (by simp [mem_allMasks_iff145.mp hz])
  have := hN _ hm
  rwa [spec_snoc145 M c z x (mem_allMasks_iff145.mp hz)] at this

theorem supp_sign145 (M : Nat) (t : Bool) (c : List Bool → Int) :
    supp145 M (fun β => signZ t * c β) = supp145 M c := by
  unfold supp145
  apply List.countP_congr
  intro w _
  simp only [decide_eq_true_eq]
  have hs : signZ t = 1 ∨ signZ t = -1 := by cases t <;> simp [signZ]
  rcases hs with hs | hs <;> rw [hs] <;> omega

theorem supp_two_cpm145 (M : Nat) (c0 c1 : List Bool → Int) :
    supp145 M c0 + supp145 M c1
      = nS145 M (fun w => c0 w + c1 w) (fun w => c0 w - c1 w)
        + 2 * nA145 M (fun w => c0 w + c1 w) (fun w => c0 w - c1 w)
        + 2 * nC145 M (fun w => c0 w + c1 w) (fun w => c0 w - c1 w) := by
  unfold supp145 nS145 nA145 nC145
  apply countP_two145
  intro w _
  simp only [decide_eq_true_eq]
  -- A singleton survives on both halves. A pair of nonzero
  -- coefficients survives on exactly one of them.
  generalize c0 w = a
  generalize c1 w = b
  by_cases ha : a % 3 = 0
  · have hp : (a + b) % 3 = 0 ↔ b % 3 = 0 := by omega
    have hm : (a - b) % 3 = 0 ↔ b % 3 = 0 := by omega
    simp [ha, ne_eq, hp, hm]
  by_cases hb : b % 3 = 0
  · have hp : (a + b) % 3 ≠ 0 := by omega
    have hm : (a - b) % 3 ≠ 0 := by omega
    simp [ha, hb, hp, hm]
  by_cases same : a % 3 = b % 3
  · have hp : (a + b) % 3 ≠ 0 := by omega
    have hm : (a - b) % 3 = 0 := by omega
    simp [ha, hb, hp, hm]
  have hp : (a + b) % 3 = 0 := by omega
  have hm : (a - b) % 3 ≠ 0 := by omega
  simp [ha, hb, hp, hm]

/-- The step of the induction for a function whose last unit vector is supported. -/
theorem step_core145 (M : Nat) (hIH : ∀ N, N ≤ M → PC145 N) (c : List Bool → Int)
    (hN : Never3_145 (M + 1) c) (hF : Full145 (M + 1) c)
    (hz : c (zerosM145 (M + 1)) % 3 ≠ 0) (hl : c (zerosM145 M ++ [true]) % 3 ≠ 0) :
    3 * (M + 1) ≤ nc145 (M + 1) c + 3 := by
  have hTC : TC145 M := tc_of_pc145 M hIH
  have hTG : TG145 M := tg_of_tc145 M hTC
  have hz0 : c (zerosM145 M ++ [false]) % 3 ≠ 0 := by
    have : zerosM145 (M + 1) = zerosM145 M ++ [false] := by
      rw [zerosM_add145]
      rfl
    rw [← this]
    exact hz
  obtain ⟨t, ht⟩ : ∃ t : Bool,
      (c (zerosM145 M ++ [false]) - signZ t * c (zerosM145 M ++ [true])) % 3 = 0 := by
    obtain ⟨s,hs⟩ := signed_match145 _ _ hl hz0
    exact ⟨s, by rw [Int.mul_comm (signZ s)]; omega⟩
  have hst : signZ t = 1 ∨ signZ t = -1 := by cases t <;> simp [signZ]
  have hnt : signZ (!t) = - signZ t := by cases t <;> simp [signZ]
  -- the two functions
  have hNp : Never3_145 M (fun w => c (w ++ [false]) + signZ t * c (w ++ [true])) :=
    never3_cof145 M c hN t
  have hcm_eq : (fun w => c (w ++ [false]) - signZ t * c (w ++ [true]))
      = (fun w => c (w ++ [false]) + signZ (!t) * c (w ++ [true])) := by
    funext w
    rw [hnt, Int.neg_mul, Int.sub_eq_add_neg]
  have hNm : Never3_145 M (fun w => c (w ++ [false]) - signZ t * c (w ++ [true])) := by
    rw [hcm_eq]
    exact never3_cof145 M c hN (!t)
  have hp0 : (c (zerosM145 M ++ [false]) + signZ t * c (zerosM145 M ++ [true])) % 3 ≠ 0 := by
    rcases hst with hs | hs <;> rw [hs] at ht ⊢ <;> omega
  have hm0 : (c (zerosM145 M ++ [false]) - signZ t * c (zerosM145 M ++ [true])) % 3 = 0 := ht
  have hU : ∀ y ∈ allMasks M, (∀ w ∈ allMasks M,
      ((c (w ++ [false]) + signZ t * c (w ++ [true])) % 3 ≠ 0
        ∨ (c (w ++ [false]) - signZ t * c (w ++ [true])) % 3 ≠ 0) → dotB w y = false) →
      y = zerosM145 M := by
    intro y hy hort
    have hyl : y.length = M := mem_allMasks_iff145.mp hy
    have hy' : y ++ [false] ∈ allMasks (M + 1) :=
      mem_allMasks_iff145.mpr (by simp [hyl])
    have h0 := hF (y ++ [false]) hy' (by
      intro v hv hne
      obtain ⟨β, b, hβ, rfl⟩ := mem_snoc145 M v hv
      have hβm : β ∈ allMasks M := mem_allMasks_iff145.mpr hβ
      have hd : dotB (β ++ [b]) (y ++ [false]) = dotB β y := by
        rw [dotB_append145 β [b] y [false] (by rw [hβ, hyl])]
        cases dotB β y <;> rfl
      rw [hd]
      apply hort β hβm
      cases b
      · rcases hst with hs | hs <;> rw [hs] <;> omega
      · rcases hst with hs | hs <;> rw [hs] <;> omega)
    have h1 : y ++ [false] = zerosM145 M ++ [false] := by
      rw [h0, zerosM_add145]
      rfl
    exact (List.append_inj h1 (by rw [hyl, length_zerosM145])).1
  have key := hv145 M hTC hTG _ _ hNp hNm
    hp0 hm0 hU
  -- the count of nonzero nonconstant coefficients
  have hlast := nc_last145 M c
  have hs0 : supp145 M (fun β => c (β ++ [false]))
      = nc145 M (fun β => c (β ++ [false])) + 1 := by
    have h := supp_nc145 M (fun β => c (β ++ [false]))
    have hif : (if (fun β => c (β ++ [false])) (zerosM145 M) % 3 ≠ 0 then 1 else 0) = 1 :=
      ite_eq_left hz0
    rw [hif] at h
    exact h
  have hs1 := supp_sign145 M t (fun β => c (β ++ [true]))
  have htwo : supp145 M (fun β => c (β ++ [false])) + supp145 M (fun β => signZ t * c (β ++ [true]))
      = nS145 M (fun w => c (w ++ [false]) + signZ t * c (w ++ [true]))
          (fun w => c (w ++ [false]) - signZ t * c (w ++ [true]))
        + 2 * nA145 M (fun w => c (w ++ [false]) + signZ t * c (w ++ [true]))
          (fun w => c (w ++ [false]) - signZ t * c (w ++ [true]))
        + 2 * nC145 M (fun w => c (w ++ [false]) + signZ t * c (w ++ [true]))
          (fun w => c (w ++ [false]) - signZ t * c (w ++ [true])) :=
    supp_two_cpm145 M (fun β => c (β ++ [false])) (fun β => signZ t * c (β ++ [true]))
  omega

/-- The spectral lemma in dimension `0`: `3 * 0 <= nc + 3`. -/
theorem pc_zero145 : PC145 0 := by
  intro c _ _ _
  omega

/-- The induction step: if the lemma holds below `M + 1` it holds at `M + 1`. -/
theorem pc_step145 (M : Nat) (hIH : ∀ N, N ≤ M → PC145 N) : PC145 (M + 1) := by
  intro c hN hF hz
  have hex : ∃ lam, lam ∈ allMasks (M + 1) ∧ lam ≠ zerosM145 (M + 1) ∧ c lam % 3 ≠ 0 := by
    by_cases hexl : ∃ lam, lam ∈ allMasks (M + 1) ∧ lam ≠ zerosM145 (M + 1) ∧ c lam % 3 ≠ 0
    · exact hexl
    · exfalso
      have hu : unitM145 (M + 1) 0 ∈ allMasks (M + 1) :=
        mem_allMasks_iff145.mpr (length_unitM145 _ _)
      have h0 := hF _ hu (by
        intro w hw hne
        by_cases hwz : w = zerosM145 (M + 1)
        · rw [hwz, dotB_zerosM145]
        · exact absurd ⟨w, hw, hwz, hne⟩ hexl)
      exact unitM_ne_zeros145 (M + 1) 0 (Nat.succ_pos M) h0
  obtain ⟨lam, hlam, hlne, hlsupp⟩ := hex
  have hlamlen : lam.length = M + 1 := mem_allMasks_iff145.mp hlam
  have hV : ∀ v ∈ [lam], v.length = M + 1 := by
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact hlamlen
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7⟩ := exists_basis145 (M + 1) [lam] hV
  have hG : greedy145 (M + 1) [] [lam] = [lam] := by
    rw [greedy_cons_neg145 (M + 1) [] lam [] (by
      intro hin
      obtain ⟨x, hx, hxe⟩ := (inSpan_iff145 (M + 1) [] lam).mp hin
      apply hlne
      rw [← hxe]
      rfl)]
    rfl
  rw [hG] at h1 h2 h3 h4 h6
  have hCl : C.length = M := by
    have h2' := h2
    rw [List.length_append] at h2'
    simp at h2'
    omega
  have hN1 := never3_reduce145 (M + 1) (C ++ [lam]) h1 h3 h4 h2 c hN
  have hF1 := full_reduce145 (M + 1) (C ++ [lam]) h1 h3 h4 h2 c hF
  have hnc1 := nc_reduce145 (M + 1) (C ++ [lam]) h1 h3 h2 c
  have hz0 : comb145 (M + 1) (C ++ [lam]) (zerosM145 (M + 1)) = zerosM145 (M + 1) := by
    have := comb_zerosM145 (M + 1) (C ++ [lam])
    rw [h2] at this
    exact this
  have hz1 : c (comb145 (M + 1) (C ++ [lam]) (zerosM145 (M + 1))) % 3 ≠ 0 := by
    rw [hz0]
    exact hz
  have hl1 : c (comb145 (M + 1) (C ++ [lam]) (zerosM145 M ++ [true])) % 3 ≠ 0 := by
    have e1 := comb_zeros_prefix145 (M + 1) C [lam] h6 [true]
    rw [hCl] at e1
    rw [e1]
    have e2 : comb145 (M + 1) [lam] [true] = lam := by
      rw [comb_cons_true145]
      exact xorM_zerosM145 lam (M + 1) hlamlen
    rw [e2]
    exact hlsupp
  have := step_core145 M hIH (fun x => c (comb145 (M + 1) (C ++ [lam]) x)) hN1 hF1 hz1 hl1
  omega

theorem pc_upto145 : ∀ n N, N ≤ n → PC145 N
  | 0, N, h => by
    have : N = 0 := by omega
    subst this
    exact pc_zero145
  | n + 1, N, h => by
    by_cases hN : N ≤ n
    · exact pc_upto145 n N hN
    · have : N = n + 1 := by omega
      subst this
      exact pc_step145 n (fun N' hN' => pc_upto145 n N' hN')

/-- **The spectral lemma, full form.**  A function `F_2^n -> Z` read mod `3`, never `0` after the
    Fourier transform, with nonzero constant coefficient and a support that spans `F_2^n`, has at
    least `3 n - 3` nonzero nonconstant coefficients. -/
theorem pc145 (n : Nat) : PC145 n := pc_upto145 n n (Nat.le_refl n)

/-- The same for an independent list of `k` supported vectors in any ambient dimension. -/
theorem tc145 (n : Nat) : TC145 n := tc_of_pc145 n (fun N _ => pc145 N)

/-- Without the condition on the constant coefficient: `3 k - 5`. -/
theorem tg145 (n : Nat) : TG145 n := tg_of_tc145 n (tc145 n)
