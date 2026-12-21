import KnuthConjecture.Network.EightAnti
import KnuthConjecture.Network.SixComplement

set_option autoImplicit false

/-! # The complement labelling at index four and potential twenty -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality TableSearch TableSearch.Variation

variable {σ : State145} {n : Net} {a : Nat → Nat}

theorem Fourth.and_ports (h : Fourth σ n a) : AndPorts n := by
  intro g hg hc q hq hq'
  refine ⟨h.and_once hg hc hq hq',?_⟩
  intro j hj hj'
  apply Classical.byContradiction
  intro ne
  have ha := h.and_partner hg hc hq (j := j) (by
    rcases hq' with rfl | rfl <;> rcases hj' with rfl | rfl <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩ | exact (ne rfl).elim)
  exact h.chain.sep hj (List.mem_filter.mp ha).1

theorem Fourth.complement (h : Fourth σ n a) (hb : Balanced σ) : LA n := by
  apply Classical.byContradiction
  intro no
  have hk := h.index
  have ha := (h.symmetry.classify h.fit.run h.reads h.inst (by omega)).resolve_right
    (fun p => no p.2)
  have lt := ha.limit h.inst
  have ge := h.big
  rw [phi11,h.inst.noAux] at lt ge
  have hd : σ.Fp.length = 6 := by omega
  have len : (n.X.map a).length = σ.Fp.length := by rw [List.length_map,h.dimensions.1]
  obtain ⟨T,u,v,k,d,r,p,q,f,hp,hT,la,lc,le,hu,hv,_,_,ft,fe,hr⟩ := Seven.products
    h.inst (by omega) h.reads h.span (h.reads.nd h.opt h.varies) len Eight.inputs
    (by rw [hd]; rfl) false
  have ht := hp.trans ((hT.cons _).cons _)
  have lengths (L) (hl : Relates σ L) : L.length % 2 ≠ 1 := by
    obtain ⟨z,hz,hf⟩ := balanced_flip h.fit.inst hb
    have eq := hl.direction hz
    rw [parityOver_filter145,List.filter_eq_self.mpr (fun k hk => hf k (hl.real _ hk)),
      decide_eq_false_iff_not] at eq
    exact eq
  have hu' := lengths _ hu
  have hv' := lengths _ hv
  have := hT.length_eq
  simp only [List.length_cons,List.length_take,List.length_append,List.length_drop] at hu' hv'
  have test : TableSearch.complement (Eight.signs k d r p q) = true :=
    complement_of_anti ha h.fit.inst hb ht fe hr
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Eight.canonical (by omega) (by omega) (by omega) test
  have hc : Oriented σ false false := hb.1
  have pl : (Eight.signs 0 3 3 true true).Perm (σ.Re.map f) := by
    rw [← show (u :: v :: T).map f = Eight.signs 0 3 3 true true from fe]
    exact (ht.map f).symm
  obtain ⟨e,he⟩ := hc.table h.fit.inst f pl hr
  have disp : Displays e n.v n.X (f ∘ a) := fun i hi =>
    (he _ (h.toEquality.read_real (List.mem_map_of_mem hi))).same (h.reads _ hi).2
  have perm : Eight.inputs.Perm (n.X.map (f ∘ a)) := by
    rw [← ft,← List.map_map]; exact (hT.map f).symm
  have err := h.toEquality.failed_flip hb no disp perm (by decide +kernel)
  have ok := marked (h.toEquality.ordinary h.ordinary).1 disp
    (d := 8) (by rw [h.dimensions.2.1,hd]; decide) perm err h.and_ports h.rows
  exact Bool.false_ne_true (Eight.excluded.symm.trans ok)

end KnuthNet
