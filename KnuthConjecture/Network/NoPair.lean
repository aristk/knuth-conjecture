import KnuthConjecture.Network.Best
import KnuthConjecture.Network.Factor

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net}

theorem box_refs {G : Program} {g : Box} (hg : g ∈ G) (o : Nat) :
    g.a ∈ refs G o ∧ g.b ∈ refs G o := by
  induction G with
  | nil => simp at hg
  | cons b G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    obtain ⟨ha, hb⟩ := ih hg
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)⟩

#print axioms box_refs

/-- Values at a fresh name affect neither the equations nor the ordinary program. -/
theorem Opt.extend_fresh (h : Opt D s A n) {q : Nat} (hq : q ∉ n.U ++ ids n.G)
    (t : Sig) : Opt D s A {n with v := extend n.v q t} := by
  let w := extend n.v q t
  have keep (i : Nat) (hi : i ∈ n.U ++ ids n.G) : wire w i = wire n.v i := by
    have hn : i ≠ q := fun e => hq (e ▸ hi)
    funext x
    simp [wire, w, extend, hn]
  refine ⟨⟨h.run.lin, ?_, h.run.wide, h.run.chain, ?_, ?_⟩, ⟨?_⟩, h.low⟩
  · change Holds D w n.R
    apply h.run.holds.congr
    intro i hi
    rw [keep i (List.mem_append_left _ (h.run.lin.rows i hi))]
    exact Same.refl _ _
  · change Sound D w n.G
    intro g hg
    obtain ⟨ha, hb⟩ := box_refs hg n.o
    unfold Box.ok
    rw [keep g.a (h.run.chain.cover _ ha), keep g.b (h.run.chain.cover _ hb),
      keep g.dst (List.mem_append_right _ (mem_ids.mpr ⟨g, hg, rfl⟩))]
    exact h.run.sound g hg
  · change Same D s (wire w n.o)
    rw [keep n.o h.run.chain.answer]
    exact h.run.result
  · intro i hi
    change ∃ t, A t ∧ Same D (wire w i) t
    rw [keep i (List.mem_append_left _ (List.mem_append_left _ hi))]
    exact h.src.input i hi

#print axioms Opt.extend_fresh

/-- The replacement may contain two-position rows. Normalize before rebuilding
    the program to compare its price with the original one. -/
theorem Opt.linear_le (h : Opt D s A n) (ho : ¬ Fixed D s)
    {Y : List Nat} {R : Rows} (hl : Lin n.X Y R n.P) (hv : Holds D n.v R)
    (hd : ∀ i ∈ n.X ++ Y, i ∉ ids n.G) : n.linearCost ≤ cost n.X Y R n.P := by
  obtain ⟨Z, S, Q, hs, hn⟩ := hl.normalize hv
  have hd' : ∀ i ∈ n.X ++ Z, i ∉ ids n.G := by
    intro i hi
    apply hd
    rcases List.mem_append.mp hi with hx | hz
    · exact List.mem_append_left _ hx
    exact List.mem_append_right _ (hs.names i hz)
  obtain ⟨f, r, _, hr, he⟩ := h.run.rebuild h.live h.paid ho hs.lin hs.holds hn hs.route hd'
  have low := h.low _ hr (h.src.inherit rfl (fun _ hi => hi))
  have hc := hs.cost_le
  omega

#print axioms Opt.linear_le

/-- Each shared name loses one position. The new name has three positions. -/
private theorem solvent_factor {Y P : List Nat} {p u : Nat} {a b : Row} {R : Rows}
    (h : Solvent Y ((p :: u :: a) :: (p :: u :: b) :: R) P)
    (hp : p ∈ Y → 3 ≤ (((p :: u :: a) :: (p :: u :: b) :: R).flatten ++ P).count p)
    (hu : u ∈ Y → 3 ≤ (((p :: u :: a) :: (p :: u :: b) :: R).flatten ++ P).count u)
    (hne : p ≠ u) (q : Nat) :
    Solvent (q :: Y) ([q, p, u] :: (q :: a) :: (q :: b) :: R) P := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · simp only [List.flatten_cons, List.count_append, List.count_cons, beq_self_eq_true,
      ite_true, List.count_nil]
    omega
  have bound : 2 + (if p == i then 1 else 0) + (if u == i then 1 else 0) ≤
      (((p :: u :: a) :: (p :: u :: b) :: R).flatten ++ P).count i := by
    by_cases ep : p = i
    · subst i
      simpa [Ne.symm hne] using hp hi
    by_cases eu : u = i
    · subst i
      simpa [hne] using hu hi
    simpa [ep, eu] using h i hi
  simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil] at bound ⊢
  omega

#print axioms solvent_factor

theorem Opt.no_factor (h : Opt D s A n) (ho : ¬ Fixed D s) {p u : Nat} {a b : Row}
    {R : Rows} (he : n.R = (p :: u :: a) :: (p :: u :: b) :: R)
    (hp : p ∈ n.Y → 3 ≤ n.d p) (hu : u ∈ n.Y → 3 ≤ n.d u) (hne : p ≠ u) : False := by
  let q := ((n.U ++ ids n.G).map id).sum + 1
  have hq : q ∉ n.U ++ ids n.G := by
    intro hm
    have bad : q ≤ ((n.U ++ ids n.G).map id).sum := sum_pos_at id hm
    unfold q at bad
    omega
  have hqu : q ∉ n.U := fun hm => hq (List.mem_append_left _ hm)
  have hd : ∀ i ∈ n.X ++ q :: n.Y, i ∉ ids n.G := by
    intro i hi
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hi) with rfl | hi
    · exact fun hg => hq (List.mem_append_right _ hg)
    exact h.run.chain.sep hi
  have hl := h.run.lin
  have hv := h.run.holds
  have old := h.paid
  unfold Net.d Net.L at hp hu
  rw [he] at hl hv old hp hu
  have hl' := hl.factor hqu
  have hv' := hv.factor (fun hm => hqu (hl.rows q hm))
  have h' := h.extend_fresh hq (fun x => xor (n.v x p) (n.v x u))
  have low : cost n.X n.Y n.R n.P ≤
      cost n.X (q :: n.Y) ([q, p, u] :: (q :: a) :: (q :: b) :: R) n.P :=
    h'.linear_le ho hl' hv' hd
  rw [he] at low
  have hold := hl.formula old
  have hnew := hl'.formula (solvent_factor old hp hu hne q)
  simp only [List.length_cons, List.length_nil, List.flatten_cons, List.length_append] at hold hnew
  omega

#print axioms Opt.no_factor

end KnuthNet

namespace KnuthNet

open KnuthMatrix

def NoPair (R : Rows) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ i ∈ a, i ∈ b → ∀ j ∈ a, j ∈ b → i = j

variable {D : Domain} {s : Sig} {A : Sig → Prop} {n : Net}

theorem Opt.arrange (h : Opt D s A n) {S : Rows} (hp : n.R.flatten.Perm S.flatten)
    (hw : ∀ a ∈ S, 3 ≤ a.length)
    (hs : Simplifies D n.v n.X n.Y n.R n.P n.Y S n.P) :
    Opt D s A { n with R := S } := by
  have he : n.R.length = S.length := h.run.lin.square.size.trans hs.lin.square.size.symm
  refine ⟨⟨hs.lin, hs.holds, hw, h.run.chain, h.run.sound, h.run.result⟩,
    h.src.inherit rfl (fun _ hi => hi), ?_⟩
  intro m hm ha
  have hl := h.low m hm ha
  simpa only [Net.price, Net.gates, he, hp.length_eq] using hl

#print axioms Opt.arrange

theorem Opt.no_pair (h : Opt D s A n) (ho : ¬Fixed D s) (hn : Normal n.Y n.R n.P) :
    NoPair n.R := by
  intro a ha b hb hab i hia hib j hja hjb
  apply Classical.byContradiction
  intro hij
  have ab := (List.mem_erase_of_ne (Ne.symm hab)).mpr hb
  let R := (n.R.erase a).erase b
  let c := (a.erase i).erase j
  let d := (b.erase i).erase j
  have hp : n.R.Perm (a :: b :: R) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase ab).cons a)
  have hc : a.Perm (i :: j :: c) := (List.perm_cons_erase hia).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hij)).mpr hja)).cons i)
  have hd : b.Perm (i :: j :: d) := (List.perm_cons_erase hib).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm hij)).mpr hjb)).cons i)
  let S := (i :: j :: c) :: (i :: j :: d) :: R
  have hflat : n.R.flatten.Perm S.flatten :=
    hp.flatten.trans (hc.append (hd.append_right _))
  have hs : Simplifies D n.v n.X n.Y n.R n.P n.Y S n.P := by
    have hu := ((Simplifies.refl h.run.lin h.run.holds).perm hp).row hc
    exact ((hu.perm (List.Perm.swap _ _ _)).row hd).perm (List.Perm.swap _ _ _)
  have hw : ∀ r ∈ S, 3 ≤ r.length := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hc.length_eq ▸ h.run.wide a ha
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hd.length_eq ▸ h.run.wide b hb
    exact h.run.wide r (hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  have ht := h.arrange hflat hw hs
  have h3 (k : Nat) (hk : k ∈ n.Y) (hk' : 2 ≤ S.flatten.count k) :
      3 ≤ (S.flatten ++ n.P).count k := by
    rw [← (hflat.append_right _).count_eq]
    exact hn.branch k hk (by rw [hflat.count_eq]; exact hk')
  exact ht.no_factor ho rfl
    (fun hm => h3 i hm (by simp [S, List.count_cons]; omega))
    (fun hm => h3 j hm (by simp [S, List.count_cons]; omega)) hij

#print axioms Opt.no_pair

end KnuthNet
