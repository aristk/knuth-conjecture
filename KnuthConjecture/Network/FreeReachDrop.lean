import KnuthConjecture.Network.FirstValue

set_option autoImplicit false

/-! # Eliminating a fictitious bit used by two ordinary XOR gates -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


theorem Later.resume (h : Later D v w' U G H o q c) (hq : q ∈ U) (nc : c ∉ U) (out : c ≠ o)
    (away : ∀ A ∈ G, A.conj = true → ¬A.reads c)
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ≠ q) (hl : Live G o) (ho : ¬Fixed D (wire v o))
    (hf : FreeAt D (wire v o) v V q) (two : (refs G o).count q = 2)
    (linear : ∀ g ∈ G, g.reads q → g.conj = false) (hit : ReachesAnd D v U G q)
    (ih : Live H o → ¬Fixed D (wire w' o) → FreeAt D (wire w' o) w' V q →
      (refs H o).count q = 2 → (∀ g ∈ H, g.reads q → g.conj = false) →
      ReachesAnd D w' U H q → SavesThree D w' V H o) :
    SavesThree D v V G o := by
  have eq (i) (hi : i ∈ U) := h.unchanged i (fun e => nc (e ▸ hi))
  have ev (i) (hi : i ∈ V) := eq _ ((hv _).mp hi).1
  have hu := h.unchanged o out.symm
  have live : Live H o := by
    intro g hg
    obtain ⟨B,hb,e⟩ := mem_ids.mp (h.names.mem_iff.mp (mem_ids.mpr ⟨_,hg,rfl⟩))
    exact h.uses.mem_iff.mpr (e ▸ hl _ hb)
  have hand (g) (hg : g.conj = true) : g ∈ H ↔ g ∈ G := by
    have hh : g ∈ H.filter Box.conj ↔ g ∈ G.filter Box.conj := by rw [h.gates]
    simpa [hg] using hh
  have free : FreeAt D (wire w' o) w' V q := by
    rw [hu]
    intro x hx
    obtain ⟨y,hy,he,hr,diff⟩ := hf x hx
    have qn := h.unchanged q (fun e => nc (e ▸ hq))
    refine ⟨y,hy,he,fun i hi => ?_,?_⟩
    · change wire w' i x = wire w' i y
      rw [ev _ hi];exact hr _ hi
    · change wire w' q x ≠ wire w' q y
      rwa [qn]
  have lin (g) (hg : g ∈ H) (hr : g.reads q) : g.conj = false := Bool.eq_false_iff.mpr
    (fun e => Bool.false_ne_true ((linear g ((hand _ e).mp hg) hr).symm.trans e))
  have hit' : ReachesAnd D w' U H q := by
    obtain ⟨x,y,hx,hy,inlet,A,ha,ac,i,ai,ne⟩ := hit
    refine ⟨x,y,hx,hy,?_,A,(hand _ ac).mpr ha,ac,i,ai,?_⟩
    · intro i hi hn
      change wire w' i x = wire w' i y
      rw [eq _ hi];exact inlet _ hi hn
    · change wire w' i x ≠ wire w' i y
      rw [h.unchanged _ (fun e => away _ ha ac (e ▸ ai))]
      exact ne
  obtain ⟨E,L,r,w,sub,rep,keep,chain,sound,res,fee⟩ :=
    ih live (hu.symm ▸ ho) free ((h.uses.count_eq _).trans two) lin hit'
  refine ⟨E,L,r,w,sub,?_,fun i hi => (keep i hi).trans (ev _ hi),chain,sound,
    hu ▸ res,by rw [h.size] at fee;exact fee⟩
  rw [hu] at rep
  intro x hx
  obtain ⟨y,hy,he,eq'⟩ := rep _ hx
  refine ⟨y,hy,he,fun i hi => ?_⟩
  change wire v i x = wire v i y
  rw [← ev _ hi]
  exact eq' i hi

theorem Chain.two_xors (h : Chain U G o) (hs : Sound D v G) (hl : Live G o)
    (ho : ¬Fixed D (wire v o)) (hq : q ∈ U) (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ≠ q)
    (hf : FreeAt D (wire v o) v V q) (two : (refs G o).count q = 2)
    (linear : ∀ g ∈ G, g.reads q → g.conj = false) (hit : ReachesAnd D v U G q) :
    SavesThree D v V G o := by
  generalize he : G.length + waitCost q G = u
  induction u using Nat.strongRecOn generalizing v G U V with
  | ind u ih =>
    cases G with
    | nil =>
      simp only [refs,List.count_cons,List.count_nil] at two
      split at two <;> omega
    | cons g G =>
      by_cases hr : g.reads q
      · rcases h.first_free hs hl ho hq hv hf (linear _ List.mem_cons_self hr) hr two hit
          with done | ⟨H,w,hp,no,away⟩
        · exact done
        apply hp.resume hq h.2.2.1 no away hv hl ho hf two linear hit
        intro live out free count lin reach
        exact ih _ (by have := hp.earlier;have := hp.size;omega :
          H.length + waitCost q H < u) hp.chain hp.sound live out hq hv free count lin reach rfl
      have nd := not_or.mp hr
      have ha := (hv _).mpr ⟨h.1,Ne.symm nd.1⟩
      have hb := (hv _).mpr ⟨h.2.1,Ne.symm nd.2⟩
      have next (i) : i ∈ g.dst :: V ↔ i ∈ g.dst :: U ∧ i ≠ q := by
        have ne : g.dst ≠ q := fun e => h.2.2.1 (e.symm ▸ hq)
        simp only [List.mem_cons,hv];grind
      have free : FreeAt D (wire v o) v (g.dst :: V) q := by
        intro x hx
        obtain ⟨y,hy,eq,hi,hne⟩ := hf x hx
        refine ⟨y,hy,eq,?_,hne⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · obtain ⟨_,hh⟩ := Box.table hs.head
          exact hh.agree hx hy (by rw [hi _ ha,hi _ hb])
        exact hi _ hj
      have cnt : (refs G o).count q = 2 := by
        simpa [refs,List.count_cons,Ne.symm nd.1,Ne.symm nd.2] using two
      obtain ⟨E,H,r,w,sub,rep,keep,chain,sound,res,fee⟩ := ih _ (by
        rw [List.length_cons,waitCost] at he;omega : G.length + waitCost q G < u)
        h.2.2.2 hs.tail (hl.tail h) ho (List.mem_cons_of_mem _ hq) next free cnt
        (fun _ e => linear _ (List.mem_cons_of_mem _ e)) (hit.tail h hs hr) rfl
      have orig i (hi : i ∈ V) := keep _ (List.mem_cons_of_mem _ hi)
      refine ⟨E,g::H,r,w,sub,?_,orig,⟨ha,hb,fun e => h.2.2.1 ((hv _).mp e).1,chain⟩,?_,res,
        by simp only [List.length_cons];omega⟩
      · intro x hx
        obtain ⟨y,hy,eq,hi⟩ := rep _ hx
        exact ⟨_,hy,eq,fun _ e => hi _ (List.mem_cons_of_mem _ e)⟩
      intro A e
      rcases List.mem_cons.mp e with rfl | e
      · exact (hs.restrict sub).head.change (fun x _ => congrFun (orig _ ha) x)
          (fun x _ => congrFun (orig _ hb) x) (fun x _ => congrFun (keep _ List.mem_cons_self) x)
      exact sound _ e

#print axioms Chain.two_xors

end KnuthNet
