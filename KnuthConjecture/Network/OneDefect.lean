import KnuthConjecture.Network.PartialLabels

set_option autoImplicit false

/-! # A single odd transmission contradicts optimality -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {G : Program} {U : List Nat} {o c : Nat} {v : Values} {x y w : Bits} {T : Box}

open KnuthEquality

theorem Box.and_phases (h : g.ok D v) (hc : g.conj = true) (hq : g.reads q) (hi : g.reads i)
    (ne : q ≠ i) : ∃ a b d : Bool, ∀ x, D x →
      v x g.dst = xor d (xor a (v x q) && xor b (v x i)) := by
  have op : Op D true (wire v q) (wire v i) (wire v g.dst) := by
    rw [Box.ok,hc] at h
    rcases Box.inputs hq hi ne with ⟨eq,eq'⟩ | ⟨eq,eq'⟩ <;> rw [eq,eq'] at h
    · exact h
    exact h.swap
  obtain ⟨a,b,he⟩ := op
  exact ⟨a,b,he.phase⟩

theorem Opt.no_duplicate {A : Sig → Prop} (h : Opt D t A n) (ho : ¬Fixed D t)
    (hg : g ∈ n.G) (hi : g.reads i)
    (src : ∀ l ∈ n.X, Same D (wire v l) (n.port l)) (rows : Holds D v n.R)
    (out : Same D t (wire v n.o)) (copy : Same D (wire v g.dst) (wire v i))
    (ok : ∀ b ∈ n.G, b ≠ g → b.ok D v) : False := by
  let B : Box := ⟨g.dst,i,i,true⟩
  obtain ⟨G,J,hp,he,hc⟩ := h.run.chain.retarget (r := B) hg rfl (.inr hi) (.inr hi)
  let m := {n with G := G, v := v}
  have good : Runs D t m := by
    refine ⟨h.run.lin.program_ports _ _,rows,h.run.wide,hc,?_,out⟩
    intro l hl
    rcases List.mem_cons.mp (he.mem_iff.mp hl) with eq | hl
    · subst l
      exact ⟨false,false,copy.trans (Same.of_eq (by intro x _;simp [m,B,wire]))⟩
    exact ok _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hl)) fun e =>
      (List.nodup_cons.mp ((hp.map Box.dst).nodup_iff.mp h.run.chain.nd)).1
        (List.mem_map.mpr ⟨_,hl,congrArg Box.dst e⟩)
  have opt : Opt D t A m := by
    refine ⟨good,⟨fun l hl => ?_⟩,fun l hl src => ?_⟩
    · obtain ⟨u,hu,hu'⟩ := h.src.input l hl
      exact ⟨_,hu,(src _ hl).trans hu'⟩
    have eq : m.price = n.price := by simp [m,Net.price,Net.gates,hp.length_eq,he.length_eq]
    rw [eq];exact h.low _ hl src
  exact opt.different ho B (he.mem_iff.mpr List.mem_cons_self) rfl

theorem Opt.one_defect (h : Opt σ.Dom (target σ) (Input σ) n) (inst : Inst37 σ)
    (reads : Reads σ n a) (ho : ¬Fixed σ.Dom (target σ)) (hb : Balanced σ)
    (hw : PartialLabels n w (· = g)) (hg : g ∈ n.G) (hc : g.conj = true)
    (hq : g.reads q) (hi : g.reads i) (eq : w q = false) (ei : w i = true)
    (ed : w g.dst = true) : False := by
  have run := h.run
  obtain ⟨a',b,d,ph⟩ := Box.and_phases (run.sound _ hg) hc hq hi (by intro e;rw [e,ei] at eq;contradiction)
  have ex (x : Bits) : ∃ y c, σ.Dom x → σ.Dom y ∧ target σ x = target σ y ∧
      (∀ j ∈ n.X, xor (n.v y j) (c && w j) = n.v x j) ∧
      xor (n.v y g.dst) c = xor (xor d b) (xor (n.v y i) c) := by
    by_cases hx : σ.Dom x
    · by_cases good : n.v x g.dst = xor (xor d b) (n.v x i)
      · exact ⟨x,false,fun _ => ⟨hx,rfl,by simp,by simpa using good⟩⟩
      obtain ⟨y,hy,ans,change⟩ := complement (inst11_of_inst37 inst) hb hx
      have flip (j) (hj : j ∈ n.X) : xor (n.v x j) (n.v y j) = w j := by
        rw [hw.input _ hj]
        have := (reads _ hj).2.diff hx hy
        apply this.trans
        simp [coord,change _ (real_of_mem inst (reads _ hj).1)]
      have same := run.chain.before_label run.sound hx hy
        (run.lin.unique (x := xorDir (n.v x) (n.v y)) flip
          (fun r hr => (run.holds.diff hx hy hr).trans (hw.rows r hr).symm)) hg hw.valid
      have qy := bxor_false145 ((same _ hq).trans eq)
      have iy := (same _ hi).trans ei
      refine ⟨y,true,fun _ => ⟨hy,ans,fun j hj => by rw [← flip j hj];simp [Bool.xor_left_comm],?_⟩⟩
      have gate : xor a' (n.v x q) = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        apply good
        rw [ph _ hx,he,Bool.true_and,Bool.xor_assoc]
      rw [ph _ hy,← qy,gate,Bool.false_and,Bool.xor_false]
      rw [ph _ hx,gate,Bool.false_and,Bool.xor_false] at good
      have flip' : n.v y i = !(n.v x i) :=
        Bool.eq_not_of_ne (by intro e;simp [e] at iy)
      rw [flip']
      have lemma (d b x : Bool) (h : d ≠ xor (xor d b) x) :
          xor d true = xor (xor d b) (xor (!x) true) := by decide +revert
      exact lemma _ _ _ good
    exact ⟨x,false,fun e => (hx e).elim⟩
  let e x := Classical.choose (ex x)
  let c x := Classical.choose (Classical.choose_spec (ex x))
  have ok (x) (hx : σ.Dom x) := Classical.choose_spec (Classical.choose_spec (ex x)) hx
  have sub (x) (hx : σ.Dom x) : σ.Dom (e x) := (ok x hx).1
  obtain ⟨rows,out⟩ := hw.adjusted (c := c) run sub (fun _ hx => (ok _ hx).2.1)
  apply h.no_duplicate ho hg hi
    (fun j hj => Same.of_eq (fun _ hx => (ok _ hx).2.2.1 j hj)) rows out
  · apply Same.of_phase (b := xor d b)
    intro x hx
    simp only [wire,ed,ei,Bool.and_true]
    exact (ok x hx).2.2.2
  exact fun _ ht ne => (hw.valid _ ht ne).adjusted (run.sound _ ht) sub

theorem Equality.one_defect (h : Equality σ n a) (hb : Balanced σ)
    (hw : PartialLabels n w (· = g)) (hg : g ∈ n.G) (hc : g.conj = true)
    (hq : g.reads q) (hi : g.reads i) (eq : w q = false) (ei : w i = true)
    (ed : w g.dst = true) : False :=
  h.opt.one_defect h.inst h.reads (nonconstant h.inst (by have := h.large;omega))
    hb hw hg hc hq hi eq ei ed
#print axioms Equality.one_defect

end KnuthNet
