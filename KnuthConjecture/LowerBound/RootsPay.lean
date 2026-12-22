import KnuthConjecture.LowerBound.Flow
import KnuthConjecture.LowerBound.NetCut
import KnuthConjecture.LowerBound.SupplyOps

set_option autoImplicit false
namespace X11

private theorem splitRP {A E L R : List Pin} (hp : (A ++ E).Perm (L ++ R)) :
    ∃ B C D F, A.Perm (B ++ D) ∧ E.Perm (C ++ F) ∧ L.Perm (B ++ C) ∧ R.Perm (D ++ F) := by
  classical
  induction L generalizing A E with
  | nil => exact ⟨[], [], A, E, .refl _, .refl _, .refl _, hp.symm⟩
  | cons x L ih =>
    rcases List.mem_append.mp (hp.symm.subset (.head _)) with ha | he
    · have pa := List.perm_cons_erase ha
      obtain ⟨B, C, D, F, hd, hf, hl, hr⟩ := ih
        (A := A.erase x) (E := E) ((pa.symm.append_right E).trans hp).cons_inv
      exact ⟨x :: B, C, D, F, pa.trans (hd.cons x), hf, hl.cons x, hr⟩
    · have pe := List.perm_cons_erase he
      obtain ⟨B, C, D, F, hd, hf, hl, hr⟩ := ih
        (A := A) (E := E.erase x) (((pe.append_left A).trans List.perm_middle).symm.trans hp).cons_inv
      exact ⟨B, x :: C, D, F, hd, pe.trans (hf.cons x), List.perm_cons_append_cons _ hl, hr⟩

private theorem reorderRP {σ : State145} {T U : List Pin} {n : Nat}
    (h : Roots σ T n) (hp : U.Perm T) : Roots σ U n := by
  cases h with
  | nil => rw [hp.eq_nil]; exact .nil
  | atom hr ha hg ht => exact .atom hr ha hg (hp.trans ht)

private theorem extractRP {σ : State145} {T : List Pin} {x : Pin} {n : Nat}
    (h : Roots σ T n) (hx : x ∈ T) :
    ∃ k R L u, n = k+1 ∧ Roots σ R k ∧ Atom σ u ∧ Group σ L u false ∧
      x ∈ L ∧ T.Perm (L ++ R) := by
  induction h with
  | nil => contradiction
  | @atom E L T n u hr ha hg hp ih =>
    rcases List.mem_append.mp (hp.subset hx) with hl | he
    · exact ⟨n, E, L, u, rfl, hr, ha, hg, hl, hp⟩
    obtain ⟨k, R, M, v, rfl, hR, hv, hm, hx', he'⟩ := ih he
    exact ⟨k+1, L ++ R, M, v, rfl, .atom hR ha hg (.refl _), hv, hm, hx',
      hp.trans ((he'.append_left L).trans (List.perm_append_comm_assoc L M R))⟩

theorem pickRP {σ : State145} {x : Pin} {A E : List Pin} {n : Nat}
    (h : Roots σ (x :: (A ++ E)) n) :
    ∃ k B C D F, n = k+1 ∧ A.Perm (B ++ D) ∧ E.Perm (C ++ F) ∧ Roots σ (D ++ F) k ∧
      Atom σ x.val ∧ (∀ v ∈ vals (B ++ C), Same σ v x.val) ∧
      (x.single = true ↔ B.length + C.length = 0) := by
  classical
  obtain ⟨k, R, L, u, hn, hr, ha, hg, hx, hp⟩ := extractRP h (.head _)
  have pl := List.perm_cons_erase hx
  obtain ⟨B, C, D, F, hd, hf, hl, hR⟩ := splitRP (A := A) (E := E) (L := L.erase x)
    (R := R) (hp.trans (pl.append_right R)).cons_inv
  have p := pl.trans (hl.cons x)
  obtain ⟨⟨a, hax⟩, hs, _⟩ := hg x hx
  refine ⟨k, B, C, D, F, hn, hd, hf, reorderRP hr hR.symm, ?_, ?_, ?_⟩
  · rcases ha with ⟨b, hb⟩ | ⟨i, hi, b, hb⟩
    · exact .inl ⟨xor b a, fun w hw => by rw [hax w hw, hb w hw]⟩
    · exact .inr ⟨i, hi, xor b a, fun w hw => by rw [hax w hw, hb w hw, Bool.xor_assoc]⟩
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    obtain ⟨b, hb⟩ := (hg t (p.symm.subset (.tail _ ht))).1
    refine ⟨xor a b, fun w hw => ?_⟩
    rw [hb w hw, hax w hw, Bool.xor_assoc, ← Bool.xor_assoc a, Bool.xor_self, Bool.false_xor]
  · rw [hs, p.length_eq, List.length_cons, List.length_append]
    omega

theorem compRP {σ ρ τ : State145} (h : Sub σ ρ) (g : Sub ρ τ) : Sub σ τ := by
  refine ⟨g.inst, fun v hv => h.dom v (g.dom v hv),
    fun v hv => (g.target v hv).trans (h.target v (g.dom v hv)),
    fun u hu => g.atoms u (h.atoms u hu), ?_⟩
  rcases g.dim with rfl | hg
  · exact h.dim
  rcases h.dim with rfl | hh
  · exact .inr hg
  · exact .inr (Nat.lt_trans hg hh)

theorem massRP {ρ τ : State145} (h : Sub ρ τ) (E : List S) :
    mass τ E ≤ mass ρ E ∧ mass τ E ≤ E.length := by
  induction E with
  | nil => simp [mass]
  | cons v E ih =>
    have hw : wt τ v ≤ wt ρ v ∧ wt τ v ≤ 1 := by
      by_cases hv : Fixed ρ v
      · obtain ⟨b, hb⟩ := hv
        have hf : Fixed τ v := ⟨b, fun w hw => hb w (h.dom w hw)⟩
        simp [wt, hf]
      · simp [wt, hv]; split <;> omega
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem fixedRP {σ τ : State145} (h : Sub σ τ) {x v : S}
    (hx : Fixed τ x) (hv : Same σ v x) : Fixed τ v := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hv
  exact ⟨xor a b, fun w hw => by rw [hb w (h.dom w hw), ha w hw]⟩

theorem restoreRP {σ : State145} {E C F : List Pin} {m : Nat}
    (he : E.Perm (C ++ F)) (hc : ∀ v ∈ vals C, Fixed σ v) (hf : Supply σ (vals F) m) :
    Supply σ (vals E) m ∧ mass σ (vals E) = mass σ (vals F) := by
  have hp : (vals E).Perm (vals C ++ vals F) := by
    simpa only [vals, List.map_append] using he.map Pin.val
  constructor
  · apply hf.copy
    intro v hv
    rcases List.mem_append.mp (hp.subset hv) with h | h
    · exact .inl (hc v h)
    · exact .inr ⟨v, h, false, fun _ _ => (Bool.xor_false _).symm⟩
  · have hz : mass σ (vals C) = 0 := by
      generalize vals C = L at hc ⊢
      induction L with
      | nil => rfl
      | cons v L ih =>
        have hl := ih fun u hu => hc u (.tail _ hu)
        simp only [mass, List.map_cons, List.sum_cons, wt, ite_eq_left (hc v (.head _)), Nat.zero_add]
        exact hl
    unfold mass at hz ⊢
    rw [(hp.map _).sum_nat, List.map_append, List.sum_append, hz, Nat.zero_add]

theorem debtRP {x : Pin} {A B C D : List Pin} (ha : A.Perm (B ++ D))
    (hs : x.single = true ↔ B.length + C.length = 0) :
    debt D + 3 + B.length ≤ debt (x :: A) + C.length := by
  have hl := ha.length_eq
  have hp := (ha.filter Pin.single).length_eq
  rw [List.filter_append, List.length_append] at hp
  rw [List.length_append] at hl
  by_cases hx : x.single = true
  · simp only [debt, List.filter_cons, hx, ite_true, List.length_cons]
    omega
  · have hn := mt hs.mpr hx
    simp only [debt, List.filter_cons, ite_eq_right hx, List.length_cons]
    omega

private theorem payAtomRP {σ : State145} {x : Pin} {A B C D E F : List Pin}
    {k : Nat} {d d' : Int} (ha : A.Perm (B ++ D)) (he : E.Perm (C ++ F))
    (hx : Atom σ x.val) (hs : ∀ v ∈ vals (B ++ C), Same σ v x.val)
    (hp : Pay σ (vals D) (vals F) k d) (hd : d + 3 ≤ d' + C.length) :
    Pay σ (vals (x :: A)) (vals E) (k+1) d' := by
  obtain ⟨ρ, hρ, hD, m, hm, hF, hc⟩ := hp
  obtain ⟨τ, ht, hf, hcost⟩ := atomFix hρ.inst (hρ.atoms _ hx)
  have hστ := compRP hρ ht
  rw [show vals (B ++ C) = vals B ++ vals C from List.map_append] at hs
  have hC (v) (hv : v ∈ vals C) :=
    fixedRP hστ hf (hs v (List.mem_append.mpr (.inr hv)))
  obtain ⟨hE, hmass⟩ := restoreRP he hC (hF.sub ht)
  refine ⟨τ, hστ, ?_, m, by omega, hE, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hf
    have hmem := (ha.map Pin.val).subset hv
    rw [List.map_append] at hmem
    rcases List.mem_append.mp hmem with hb | hd'
    · exact fixedRP hστ hf (hs v (List.mem_append.mpr (.inl hb)))
    · obtain ⟨b, hb⟩ := hD v hd'
      exact ⟨b, fun w hw => hb w (ht.dom w hw)⟩
  · have hle := (massRP ht (vals F)).1
    have hl := he.length_eq
    rw [List.length_append] at hl
    simp only [vals, List.length_map] at hc hmass hle ⊢
    omega

private theorem netRP {σ : State145} {E : List Pin} {n : Nat}
    (h : Roots σ E n) : Net σ (vals E) n := by
  induction h with
  | nil => exact .nil
  | @atom E L T n u _ ha hg hp ih =>
    refine .atom (L := vals L) ih ha ?_ ?_
    · intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact (hg t ht).1
    · simpa only [vals, List.map_append] using hp.map Pin.val

theorem Roots.pay {σ : State145} {A E : List Pin} {n : Nat} (hi : Inst11 σ)
    (h : Roots σ (A ++ E) n) : Pay σ (vals A) (vals E) n (debt A) := by
  induction n using Nat.strongRecOn generalizing A E with
  | ind n ih =>
    cases A with
    | nil =>
      have hr : Sub σ σ := ⟨hi, fun _ hv => hv, fun _ _ => rfl, fun _ ha => ha, .inl rfl⟩
      have hn : Net σ (vals E) n := netRP (E := E) h
      refine ⟨σ, hr, by simp [vals], n, Nat.le_refl _,
        ⟨n, Nat.le_refl _, vals E, hn, fun _ hv => .inr hv⟩, ?_⟩
      have hl := (massRP hr (vals E)).2
      rw [show debt [] = 0 from rfl]
      omega
    | cons x A =>
      obtain ⟨k, B, C, D, F, rfl, ha, he, hr, hx, hs, hsingle⟩ :=
        pickRP (x := x) (A := A) (E := E) h
      have hd := debtRP ha hsingle
      exact payAtomRP ha he hx hs (ih k (by omega) hr) (by omega)

private theorem aliasRP {σ τ : State145} {x y z : S} {C G : List Pin}
    (h : Sub σ τ) (hs : Sum σ x y z) (hf : Fixed τ z)
    (hx : ∀ v ∈ vals C, Same σ v x) (hy : ∀ v ∈ vals G, Same σ v y) :
    ∀ v ∈ vals (C ++ G), Same τ v x := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hf
  have he (w) (hw : τ.Dom w) : y w = xor (x w) (xor b a) := by
    have e : z w = xor (xor (x w) (y w)) a := ha w (h.dom w hw)
    rw [← hb w hw, e, Bool.xor_assoc (xor (x w) (y w)),
      Bool.xor_self, Bool.xor_false, ← Bool.xor_assoc,
      Bool.xor_self, Bool.false_xor]
  intro v hv
  rw [show vals (C ++ G) = vals C ++ vals G from List.map_append] at hv
  rcases List.mem_append.mp hv with hc | hg
  · obtain ⟨c, hc⟩ := hx v hc
    exact ⟨c, fun w hw => hc w (h.dom w hw)⟩
  · obtain ⟨c, hc⟩ := hy v hg
    exact ⟨xor (xor b a) c, fun w hw => by rw [hc w (h.dom w hw), he w hw, Bool.xor_assoc]⟩

private theorem restoreAliasRP {τ : State145} {x : S} {E C F : List Pin} {m : Nat}
    (he : E.Perm (C ++ F)) (hx : Atom τ x) (hc : ∀ v ∈ vals C, Same τ v x)
    (hf : Supply τ (vals F) m) : Supply τ (vals E) (m+1) := by
  obtain ⟨k, hk, L, hl, hL⟩ := hf
  refine ⟨k+1, by omega, vals C ++ L, .atom hl hx hc (.refl _), ?_⟩
  intro v hv
  have hp := (he.map Pin.val).subset hv
  rw [List.map_append] at hp
  rcases List.mem_append.mp hp with h | h
  · exact .inr (List.mem_append.mpr (.inl h))
  · exact (hL v h).imp_right fun hv => List.mem_append.mpr (.inr hv)

theorem payPairRP {σ : State145} {x y z : S} {A C G E F : List Pin}
    {k : Nat} {d d' : Int} (he : E.Perm ((C ++ G) ++ F))
    (hx : Atom σ x) (hy : Atom σ y) (hs : Sum σ x y z)
    (hC : ∀ v ∈ vals C, Same σ v x) (hG : ∀ v ∈ vals G, Same σ v y)
    (hp : Pay σ (vals A) (vals F) k d) (hd : d + 3 ≤ d')
    (hd' : d + 4 ≤ d' + (C ++ G).length) :
    Pay σ (z :: vals A) (vals E) (k+2) d' := by
  obtain ⟨ρ, hρ, hA, m, hm, hF, hc⟩ := hp
  have hs' : Sum ρ x y z := by
    obtain ⟨b, hb⟩ := hs
    exact ⟨b, fun w hw => hb w (hρ.dom w hw)⟩
  obtain ⟨τ, ht, hz, hcost⟩ := pairFix hρ.inst (hρ.atoms _ hx) (hρ.atoms _ hy) hs'
  have hστ := compRP hρ ht
  have ha := aliasRP hστ hs hz hC hG
  refine ⟨τ, hστ, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hz
    · obtain ⟨b, hb⟩ := hA v hv
      exact ⟨b, fun w hw => hb w (ht.dom w hw)⟩
  have hle := (massRP ht (vals F)).1
  have hl : (vals E).length = (C ++ G).length + (vals F).length := by
    simp only [vals, List.length_map, he.length_eq, List.length_append]
  rcases hcost with hcost | ⟨hcost, fx, _⟩
  · refine ⟨m+1, by omega, restoreAliasRP he (hστ.atoms _ hx) ha (hF.sub ht), ?_⟩
    have hp : (vals E).Perm (vals (C ++ G) ++ vals F) := by
      simpa only [vals, List.map_append] using he.map Pin.val
    have hmass : mass τ (vals E) = mass τ (vals (C ++ G)) + mass τ (vals F) := by
      unfold mass
      rw [(hp.map _).sum_nat, List.map_append, List.sum_append]
    have hbound := (massRP ht (vals (C ++ G))).2
    rw [show (vals (C ++ G)).length = (C ++ G).length from List.length_map Pin.val] at hbound
    omega
  · have hr : Sub τ τ := ⟨ht.inst, fun _ hv => hv, fun _ _ => rfl, fun _ h => h, .inl rfl⟩
    obtain ⟨hE, hmass⟩ := restoreRP he (fun v hv => fixedRP hr fx (ha v hv)) (hF.sub ht)
    exact ⟨m, by omega, hE, by omega⟩

private theorem sumRP {σ : State145} {x y : Pin} {z : S} {A E : List Pin}
    {n : Nat} {d : Int} (hs : Sum σ x.val y.val z)
    (hp : Pay σ (vals (x :: y :: A)) (vals E) n d) : Pay σ (z :: vals A) (vals E) n d := by
  obtain ⟨τ, ht, hf, hrest⟩ := hp
  refine ⟨τ, ht, ?_, hrest⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · obtain ⟨a, ha⟩ := hf x.val (.head _)
    obtain ⟨b, hb⟩ := hf y.val (.tail _ (.head _))
    obtain ⟨c, hc⟩ := hs
    exact ⟨xor (xor a b) c, fun w hw => by simp only [hc w (ht.dom w hw), ha w hw, hb w hw]⟩
  · exact hf v (.tail _ (.tail _ hv))

theorem Roots.pair {σ : State145} {x y : Pin} {z : S} {A E : List Pin} {n : Nat}
    (hi : Inst11 σ) (h : Roots σ (x :: y :: (A ++ E)) n) (hs : Sum σ x.val y.val z) :
    Pay σ (z :: vals A) (vals E) n (debt (x :: y :: A) - 1) := by
  obtain ⟨k, B, C, D, F, rfl, ha, he, hr, hx, hc, hsx⟩ :=
    pickRP (A := y :: A) (E := E) h
  have dx := debtRP ha hsx
  cases B with
  | cons b B =>
    apply sumRP hs
    rw [List.length_cons] at dx
    exact payAtomRP ha he hx hc (hr.pay hi) (by omega)
  | nil =>
    have hr' : Roots σ (y :: (A ++ F)) k := reorderRP hr (ha.append_right F)
    obtain ⟨l, B, G, D', H, rfl, ha', he', hr'', hy, hg, hsy⟩ :=
      pickRP (A := A) (E := F) hr'
    have dy := debtRP ha' hsy
    have hd : debt D = debt (y :: A) := by
      unfold debt
      rw [ha.length_eq, (ha.filter Pin.single).length_eq]
      rfl
    cases B with
    | cons b B =>
      have hp : Pay σ (vals (y :: A)) (vals F) (l+1) (debt (y :: A) - 1) := by
        rw [List.length_cons] at dy
        exact payAtomRP ha' he' hy hg (hr''.pay hi) (by omega)
      apply sumRP hs
      exact payAtomRP (.refl (y :: A)) he hx hc hp (by omega)
    | nil =>
      have hrest : Roots σ (A ++ H) l := reorderRP hr'' (ha'.append_right H)
      have hperm : E.Perm ((C ++ G) ++ H) := by
        rw [List.append_assoc]
        exact he.trans (he'.append_left C)
      have hd' : debt D' = debt A := by
        unfold debt
        rw [ha'.length_eq, (ha'.filter Pin.single).length_eq]
        rfl
      refine payPairRP hperm hx hy hs hc hg (hrest.pay hi) ?_ ?_
      · have step (t : Pin) (T : List Pin) : debt T + 2 ≤ debt (t :: T) := by
          unfold debt
          rw [List.length_cons, List.filter_cons]
          split
          · rw [List.length_cons]; omega
          · omega
        have := step x (y :: A)
        have := step y A
        omega
      · rw [List.length_append]
        omega

end X11
