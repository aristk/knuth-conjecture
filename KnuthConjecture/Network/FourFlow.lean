import KnuthConjecture.Network.NoFork
import KnuthConjecture.Network.Labels

set_option autoImplicit false

/-! # The independent primary contributions at index four -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {X : List Nat} {G : Program} {o : Nat} {g k : Box}
  {σ : State145} {n : Net} {a : Nat → Nat}

theorem Chain.same_gate (h : Chain X G o) (hg : g ∈ G) (hk : k ∈ G)
    (he : g.dst = k.dst) : g = k := by
  induction G generalizing X with
  | nil => contradiction
  | cons u G ih =>
    have hn := (List.nodup_cons.mp h.nd).1
    rcases List.mem_cons.mp hg with rfl | hg' <;> rcases List.mem_cons.mp hk with rfl | hk'
    · rfl
    · exact (hn (mem_ids.mpr ⟨_,hk',he.symm⟩)).elim
    · exact (hn (mem_ids.mpr ⟨_,hg',he⟩)).elim
    exact ih h.2.2.2 hg' hk'

theorem Chain.no_loop (h : Chain X G o) (hg : g ∈ G) : ¬g.reads g.dst := by
  induction G generalizing X with
  | nil => contradiction
  | cons u G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact fun he => h.2.2.1 (he.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2.1))
    exact ih h.2.2.2 hg

def bottom (X : List Nat) (g : Box) := X.contains g.a && X.contains g.b

theorem bottom_iff : bottom X g = true ↔ g.a ∈ X ∧ g.b ∈ X := by simp [bottom]

theorem primary_total (X : List Nat) (G : Program) (ho : o ∉ X) :
    (G.filter (touches X)).length + (G.filter (bottom X)).length =
      ((refs G o).filter X.contains).length := by
  induction G with
  | nil => simp [refs,ho]
  | cons g G ih =>
    simp only [refs,List.filter_cons]
    cases ha : X.contains g.a <;> cases hb : X.contains g.b <;>
      simp only [bottom,touches,ha,hb,Bool.false_and,Bool.true_and,Bool.false_or,Bool.true_or,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

structure FourBad (σ : State145) (n : Net) (a : Nat → Nat) : Prop extends Fourth σ n a where
  rigid : ¬Symmetry σ n a

namespace FourBad

variable (h : FourBad σ n a)
include h

theorem six : 6 ≤ σ.Fp.length := by
  have hp := h.big
  rw [phi11,h.inst.noAux] at hp
  have := h.index
  omega

theorem not_input : n.o ∉ n.X := h.reads.no_output h.fit.run h.inst (by have := h.big; omega)

theorem and_rank :
    σ.Fp.length ≤ 2 * (interior n.X n.G).length + 3 * excess (refs n.G n.o) (ids n.G) 1 := by
  obtain ⟨W,hw,he⟩ := h.partner.cover h.chain.nd
  have hr := hw.rank h.inst h.fit.run h.ordinary h.rigid
  rcases he with he | ⟨_,he⟩ <;> omega

theorem totals :
    (n.G.filter (touches n.X)).length = σ.Fp.length ∧
    (n.G.filter (bottom n.X)).length = excess n.L n.X 1 ∧
    1 ≤ excess (refs n.G n.o) (ids n.G) 1 := by
  have hp := h.big
  have hk := h.index
  have hf := h.six
  obtain ⟨hd,hg,he,_⟩ := h.dimensions
  have hl := h.fit.run.occurrences h.basic h.ordinary h.rows
  have hh := primary_total n.X n.G h.not_input
  have ht := h.reads.touch_rank h.fit.run h.inst (by omega) (by omega)
    h.ordinary h.partner (by omega)
  obtain ⟨g,G,hs,_,ha,hb,_⟩ := h.first
  have hb' : g ∈ n.G.filter (bottom n.X) :=
    List.mem_filter.mpr ⟨by rw [hs];exact List.mem_cons_self,bottom_iff.mpr ⟨ha,hb⟩⟩
  have := List.length_pos_of_mem hb'
  have := interior_le n.X n.G
  have := h.and_rank
  omega

/-- We may prescribe independently the change at each gate due to
    its primary arguments alone. -/
theorem prescribe (w : Box → Bool) :
    ∃ z, Shift σ z ∧ ∀ g ∈ n.G, touches n.X g = true → contribution n.X a g z = w g := by
  let T := n.G.filter (touches n.X)
  let L := T.map (contribution n.X a)
  let B := chartDirs σ.Fp σ.dir
  let M := L.map (fun l => B.map l)
  have hc : Controls σ L := h.reads.contributions h.fit.run h.ordinary h.partner h.not_input
  have single : ∃ i ∈ σ.Re, coord i ∈ L := by
    apply Classical.byContradiction
    intro hn
    have eq : n.G.filter (touches n.X) = n.G.filter (bottom n.X) := by
      apply List.filter_congr
      intro g hg
      by_cases hl : g.a ∈ n.X
      · by_cases hr : g.b ∈ n.X
        · simp [touches,bottom,hl,hr]
        apply False.elim
        apply hn
        refine ⟨_,real_of_mem h.inst (h.reads _ hl).1,List.mem_map.mpr
          ⟨g,List.mem_filter.mpr ⟨hg,touches_iff.mpr (.inl hl)⟩,?_⟩⟩
        funext; simp [contribution,primaryPart,hl,hr]
      by_cases hr : g.b ∈ n.X
      · apply False.elim
        apply hn
        refine ⟨_,real_of_mem h.inst (h.reads _ hr).1,List.mem_map.mpr
          ⟨g,List.mem_filter.mpr ⟨hg,touches_iff.mpr (.inr hr)⟩,?_⟩⟩
        funext; simp [contribution,primaryPart,hl,hr]
      simp [touches,bottom,hl,hr]
    have := congrArg List.length eq
    have := h.six
    have := h.totals.1
    have := h.totals.2.1
    have := h.dimensions.2.2.1
    omega
  have ha := hc.ann h.inst (by have := h.index; omega) (.inr single)
  have hl : T.length = σ.Fp.length := h.totals.1
  have hw : ∀ v ∈ M, v.length = σ.Fp.length := by
    intro v hv
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hv
    simp [B,chartDirs]
  obtain ⟨v,_,he⟩ := phi_surj145 _ M hw ha (by simp [M,L,hl])
    (y' := T.map w) (mem_allMasks_iff145.mpr (by simp [hl]))
  simp only [phi145,M,L,List.map_map,List.map_inj_left,Function.comp_def] at he
  refine ⟨spanShift B v,⟨v,by funext i; simp [B]⟩,fun g hg ht => ?_⟩
  have hm : g ∈ T := List.mem_filter.mpr ⟨hg,ht⟩
  rw [linear_dot11 (hc.linear _ (List.mem_map.mpr ⟨g,hm,rfl⟩))]
  exact he g hm

/-- A primary contribution entering an XOR cannot be absorbed by
    changing just the contributions to its XOR readers. -/
theorem reader (hg : g ∈ n.G) (hl : g.conj = false) (ht : touches n.X g = true) :
    ∃ k ∈ n.G, k.reads g.dst ∧ (k.conj = true ∨ touches n.X k = false) := by
  apply Classical.byContradiction
  intro hn
  let u := unitDir g.dst
  let w (k : Box) := xor (u k.dst) (xor (u k.a) (u k.b))
  obtain ⟨z,hz,hz'⟩ := h.prescribe w
  have none (k) (hk : k ∈ n.G) (he : k.conj = true ∨ touches n.X k = false) :
      u k.dst = false ∧ u k.a = false ∧ u k.b = false := by
    have ne : k.dst ≠ g.dst := fun e => by
      have := h.chain.same_gate hk hg e
      subst k; simp [hl,ht] at he
    have hd : ¬k.reads g.dst := fun hr => hn ⟨k,hk,hr,he⟩
    obtain ⟨ha,hb⟩ := not_or.mp hd
    simp [u,unitDir,ne,Ne.symm ha,Ne.symm hb]
  let d i := xor (primaryPart n.X a i z) (u i)
  have old (i) (hi : i ∈ n.X) : d i = z (a i) := by
    have ne : i ≠ g.dst := fun e => h.chain.sep hi (mem_ids.mpr ⟨_,hg,e.symm⟩)
    simp [d,primaryPart,hi,u,unitDir,ne,coord]
  have gate (k) (hk : k ∈ n.G) : d k.dst = u k.dst := by
    have hne : k.dst ∉ n.X := fun e => h.chain.sep e (mem_ids.mpr ⟨_,hk,rfl⟩)
    simp [d,primaryPart,hne]
  have flow (k) (hk : k ∈ n.G) : d k.dst = xor (d k.a) (d k.b) ∧
      (k.conj = true → d k.a = false ∧ d k.b = false) := by
    have eq : d k.dst = xor (d k.a) (d k.b) := by
      rw [gate k hk]
      unfold d
      rw [xor_exchange]
      by_cases he : touches n.X k = true
      · change _ = xor (contribution n.X a k z) _
        rw [hz' k hk he]
        simp [w]
      obtain ⟨hd,ha,hb⟩ := none _ hk (.inr (Bool.eq_false_iff.mpr he))
      obtain ⟨na,nb⟩ := not_or.mp (mt touches_iff.mpr he)
      simp [hd,ha,hb,primaryPart,na,nb]
    refine ⟨eq,fun hc => ?_⟩
    obtain ⟨hd,ha,hb⟩ := none _ hk (.inl hc)
    have he := bxor_false145 (eq.symm.trans ((gate _ hk).trans hd))
    have ea : d k.a = false := by
      by_cases hm : k.a ∈ n.X
      · have hb' : k.b ∉ n.X := fun e =>
          h.chain.sep e (List.mem_filter.mp ((h.partner _ hk hc).1 hm)).1
        rw [he];simp [d,hb,hb',primaryPart]
      simp [d,ha,hm,primaryPart]
    exact ⟨ea,he.symm.trans ea⟩
  have hx : z = fun _ => false := Classical.byContradiction fun hn =>
    h.rigid ⟨z,hz,hn,d,⟨by simp [h.rows],flow⟩,old⟩
  obtain ⟨ha,hb⟩ := not_or.mp (h.chain.no_loop hg)
  have := hz' g hg ht
  rw [hx] at this
  have zero (i) : primaryPart n.X a i (fun _ => false) = false := by
    unfold primaryPart;split <;>rfl
  simp [contribution,zero,w,u,unitDir,Ne.symm ha,Ne.symm hb] at this

#print axioms reader

#print axioms prescribe

end FourBad
end KnuthNet
