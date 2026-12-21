import KnuthConjecture.Network.FiveOddPrice

set_option autoImplicit false

/-! # The relation containing the unused leaf -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {u v : Nat} {W : List Nat}

theorem Relates.move (h : Relates σ W) (hi : Inst37 σ)
    (len : σ.Re.length = σ.Fp.length + 1)
    (hu : u ∈ W) (hv : v ∈ σ.Re) (ne : u ≠ v) :
    ∃ z, Shift σ z ∧ z v = true ∧ z u = W.contains v ∧
      ∀ t ∈ σ.Re, t ≠ u → t ≠ v → z t = false := by
  have pm := List.perm_cons_erase hu
  have rel := h.perm pm
  have perm := List.perm_cons_erase (h.real _ hu)
  have free := rel.basis hi perm (by rw [List.length_erase_of_mem (h.real _ hu)];omega)
  obtain ⟨x,hx,h0⟩ := free (fun _ => false)
  obtain ⟨y,hy,h1⟩ := free (unitDir v)
  let z := xorDir x y
  have hz : Shift σ z := difference_direction hx hy
  have on_erase {t} (ht : t ∈ σ.Re.erase u) : z t = unitDir v t := by
    simp [z,xorDir,h0 _ ht,h1 _ ht]
  refine ⟨z,hz,by rw [on_erase ((List.mem_erase_of_ne ne.symm).mpr hv)];simp [unitDir],?_,?_⟩
  · have eq := rel.direction hz
    change xor (z u) (parityOver (W.erase u) z) = false at eq
    rw [bxor_false145 eq,par_congr (fun t ht => on_erase (t := t) (by
      obtain ⟨ht',ht⟩ := h.nd.mem_erase_iff.mp ht
      exact (List.mem_erase_of_ne ht').mpr (h.real _ ht))),count_unit]
    by_cases mem : v ∈ W
    · rw [count_once (h.nd.erase u) ((List.mem_erase_of_ne ne.symm).mpr mem)]
      simp [mem]
    rw [List.count_eq_zero.mpr (fun e => mem (List.mem_of_mem_erase e))]
    simp [mem]
  intro t ht nt nv
  rw [on_erase ((List.mem_erase_of_ne nt).mpr ht)]
  simp [unitDir,nv]

theorem Relates.all_pairs (h : Relates σ σ.Re) (hi : Inst37 σ)
    (len : σ.Re.length = σ.Fp.length + 1) (hu : u ∈ σ.Re) (hv : v ∈ σ.Re)
    (ne : u ≠ v) : FlipPair σ u v := by
  obtain ⟨z,hz,vz,uz,off⟩ := h.move hi len hu hv ne
  exact ⟨_,hz,uz.trans (List.contains_iff_mem.mpr hv),vz,off⟩

theorem Relates.outside_solo (h : Relates σ W) (hi : Inst37 σ)
    (len : σ.Re.length = σ.Fp.length + 1) (hw : W ≠ []) (hv : v ∈ σ.Re)
    (no : v ∉ W) : ∃ z, Solo σ v z := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hw
  obtain ⟨z,hz,vz,uz,off⟩ := h.move hi len hu hv (fun he => no (he ▸ hu))
  refine ⟨_,hv,hz,vz,?_⟩
  intro t ht ne
  by_cases eq : t = u
  · rw [eq,uz];simp [no]
  exact off t ht eq ne

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n k : Net} {x z : Bits} {r : Row} {q i j p : Nat}
    {g : Box} {e : Nat} {W : List Nat} {s : Sig} {s₁ : Row}

/-! ## The unused leaf belongs to the relation -/

theorem _root_.KnuthChart.Solo.affine_sensitive (h : Solo σ i z) (hi : Inst37 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (hl : Affine σ.Dom s) (hv : ¬Fixed σ.Dom s)
    (hz : ∀ x, σ.Dom x → s x = s (xorDir x z)) (b : Bool) :
    ∃ x, σ.Dom x ∧ s x = b ∧ target σ x ≠ target σ (xorDir x z) := by
  obtain ⟨l,hl,same⟩ := hl
  obtain ⟨d,hd⟩ := same.phase
  obtain ⟨u,hu,odd⟩ := affine_pivot hl (fun e => hv (same.fixed e))
  have even := same.symm.agree (base σ) (dom_translate (base σ) h.shift) (hz _ (base σ))
  rw [hl.map_xor] at even
  obtain ⟨x,hx,he,diff⟩ := h.sensitive hi hk hl hu odd
    (Bool.xor_right_inj.mp (even.symm.trans (Bool.xor_false _).symm)) (xor d b)
  exact ⟨_,hx,by rw [hd x hx,he];simp,diff⟩

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem varies_mate : ¬Fixed σ.Dom (n.port e) := by
  intro fix
  obtain ⟨_,_,_,cmp⟩ := h.comparison
  rcases cmp with cmp|cmp
  · exact (h.passage cmp).1 ((h.passage cmp).2.fixed (fix.restrict cmp.sub.dom))
  exact (h.reverse.passage cmp).1 ((h.reverse.passage cmp).2.fixed (fix.restrict cmp.sub.dom))

theorem off_mate (dj : n.d j = 1) (hz : Shift σ z)
    (rest : ∀ w ∈ n.X, w ≠ j → z (a w) = false) : Steady σ n z e := by
  have stay (w) (hw : w ∈ n.X) (ne : w ≠ j) : Steady σ n z w :=
    fun _ hx => (h.reads _ hw).2.agree hx (dom_translate hx hz)
      (by simp [coord,xorDir,rest w hw ne])
  rcases h.mate with ⟨_,he,_⟩|⟨pe,_⟩
  · exact stay _ he h.je.symm
  obtain ⟨I,J,rows⟩ := h.fit.run.support pe.aux
  have perm := rows.without_end h.exit h.apart
  rw [n.degree (List.mem_append_left _ h.right),perm.flatten.count_eq,
    List.flatten_cons,List.flatten_append,List.count_append,List.count_append] at dj
  have := List.count_pos_iff.mpr h.jr
  have off : j ∉ I.flatten := List.count_eq_zero.mp (by omega)
  intro x hx
  apply (h.fit.run.lin.isolate h.fit.run.holds pe.aux rows.perm rows.iso).agree hx
    (dom_translate hx hz)
  apply par_congr
  intro u hu
  obtain ⟨hi,hx'⟩ := places.mem.mp hu
  exact stay u hx' (fun he => off (he ▸ hi)) _ hx

end ClosePair

namespace PairTail
variable (h : PairTail σ n a q i j r p g e s₁ k)
include h

theorem single_answer (dj : n.d j = 1) (hz : Shift σ z)
    (rest : ∀ w ∈ n.X, w ≠ j → z (a w) = false)
    (hx : σ.Dom x) (eg : n.v x g.dst = n.v (xorDir x z) g.dst) :
    target σ x = target σ (xorDir x z) := by
  have never : j ∉ k.L := List.count_eq_zero.mp (show k.d j = 0 by have := h.right_degree;omega)
  apply (h.run.erase_input h.kj never).agree hx (dom_translate hx hz)
  intro w hw
  obtain ⟨ne,hw⟩ := h.run.lin.inputs.mem_erase_iff.mp (show w ∈ k.X.erase j from hw)
  change k.v x w = k.v (xorDir x z) w
  rw [h.value']
  rw [h.inputs] at hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact eg
  have hX := List.mem_of_mem_erase hw
  exact (h.reads _ hX).2.agree hx (dom_translate hx hz) (by simp [coord,xorDir,rest w hX ne])

end PairTail

namespace RarePair
variable (h : RarePair σ n a q i j r p g e s₁ W)
include h

theorem full (dj : n.d j = 1) : Relates σ σ.Re := by
  rcases h.relation with rel | rel
  · obtain ⟨z,solo⟩ := rel.outside_solo h.inst h.one_more
      (List.ne_nil_of_length_pos (by rw [h.five];decide)) h.pair.right h.right_out
    have rest (w) (hw : w ∈ n.X) (ne : w ≠ j) : z (a w) = false :=
      solo.rest _ (h.read_real (List.mem_map_of_mem hw)) (fun e => ne
        (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hw h.right e))
    obtain ⟨d,block⟩ := Box.blocked_value (h.fit.run.sound _ h.first.gate) h.first.conj h.other
    have stay := h.off_mate dj solo.shift rest
    obtain ⟨x,hx,eq,diff⟩ := solo.affine_sensitive h.inst (by have := h.index;omega)
      (h.opt.affine _ (h.first.mem h.other)) h.varies_mate stay d
    obtain ⟨_,tail⟩ := h.tail
    exact (diff (tail.single_answer dj solo.shift rest hx
      (block.eq ⟨hx,eq⟩ ⟨dom_translate hx solo.shift,(stay _ hx).symm.trans eq⟩))).elim
  exact rel

end RarePair

end KnuthNet
