import KnuthConjecture.Network.PairBound

set_option autoImplicit false

/-! # Fixing the two terms of a bottom sum together -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {q i j p : Nat}
  {r : Row} {b : Bool}

namespace RowPair

variable (h : RowPair σ n a q i j r p)
include h

theorem cancel :
    ∃ b, ∃ t ∈ (side σ a i j p b).S, t ∉ (side σ a i j p b).Re ∧
      Same (side σ a i j p b).Dom (n.port i) (coord t) := by
  obtain ⟨b,hm,hn,_⟩ := cancelling_phase h.inst h.pivot h.pair.left h.pair.right
    (h.pair.ne h.pivot h.odd) (h.pair.survives h.inst h.pivot h.odd) (h.pair.equal h.pivot h.odd)
  have he := h.reads _ h.left
  exact ⟨b,_,hm,hn,(he.2.restrict (h.sub b).dom).trans
    (same_of_col (h.sub b).inst (rep_colEq145 (sect145 σ _ p b) he.1).2)⟩

theorem fix (hs : Sub (side σ a i j p b) ρ) (hp : 10 < phi11 ρ)
    (hf : Fixed ρ.Dom (n.port i)) :
    ∃ m f, InputTrace ρ.Dom (target ρ) (n.turn q r) m [q,i,j] f ∧ Fit ρ m ∧
      Separates ρ.Dom m ∧ m.price + n.d q + n.d i + n.d j + bonus f n.G n.o ≤ n.price := by
  have ht := h.fit.sub (sub_trans (h.sub b) hs)
  have qa := h.turn.aux
  have nd : [q,i,j].Nodup := h.row.nodup_iff.mp (h.basic.normal.distinct _ h.turn.row)
  have fix (k) (hk : k ∈ [q,i,j]) : Fixed ρ.Dom ((n.turn q r).port k) := by
    change Fixed ρ.Dom (n.port k)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact (h.fixed b).restrict hs.dom
    · exact hf
    exact ((h.clash b).symm.restrict hs.dom).fixed hf
  obtain ⟨m,f,tr⟩ := (h.turn.run ht.run).trace_inputs h.basic.live (varies_large ht.inst hp)
    (M := [q,i,j]) (by simp [List.cons_subset,Net.turn,h.left,h.right]) nd fix
      (h.width _ (fun _ e => e))
  have mem (t) (e : t ∈ m.X) : t ∈ n.X := by
    rw [tr.inputs] at e
    obtain ⟨hu,hn⟩ := mem_omit.mp e
    exact (List.mem_cons.mp hu).resolve_left fun he => hn (by simp [he])
  have hv : m.v = n.v := tr.val
  refine ⟨m,f,tr,⟨hs.inst,tr.run,?_⟩,?_,?_⟩
  · intro t ht'
    rw [hv]
    exact ht.atoms _ (mem _ ht')
  · intro x hx y hy he
    rw [hv] at he
    apply h.applies (sub_trans (h.sub b) hs) _ hx _ hy
    intro t ht
    by_cases hmem : t ∈ [q,i,j]
    · exact (fix _ hmem).eq hx hy
    apply he
    rw [tr.inputs]
    exact mem_omit.mpr ⟨List.mem_cons_of_mem _ ht,hmem⟩
  have hfee : m.price + 3 + ((n.turn q r).d q + ((n.turn q r).d i + (n.turn q r).d j)) +
      bonus f (n.turn q r).G (n.turn q r).o ≤ (n.turn q r).price := by
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.length_cons,List.length_nil] using tr.price
  rw [h.turn_price] at hfee
  change _ + bonus f n.G n.o ≤ n.price at hfee
  rw [h.turn.one h.basic q (List.mem_append_right _ qa) h.qr,
      h.turn.one h.basic i (List.mem_append_left _ h.left) h.ir,
      h.turn.one h.basic j (List.mem_append_left _ h.right) h.jr]
  omega

end RowPair

namespace BranchRow

open RowPair

variable (h : BranchRow σ n a q i j r p)
include h

theorem six (he : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6) :
    n.d q = 3 ∧ n.d i + n.d j = 3 ∧
    ∃ b ρ m f, Sub (side σ a i j p b) ρ ∧ Inst37 ρ ∧ ρ.Fp.length + 2 = σ.Fp.length ∧
      phi11 ρ + 6 = phi11 σ ∧ Fixed ρ.Dom (n.port i) ∧
      InputTrace ρ.Dom (target ρ) (n.turn q r) m [q,i,j] f ∧
      Opt ρ.Dom (target ρ) (Input ρ) m ∧ m.price + 6 = n.price ∧ bonus f n.G n.o = 0 := by
  obtain ⟨b,t,ht,hz,hs⟩ := h.cancel
  have hi := (h.sub b).inst
  have hv := h.price
  have := h.big
  have := h.rank b
  have hc : phi11 σ - phi11 (side σ a i j p b) = 6 := he b
  obtain ⟨ρ,sub,_,hp,hd,hf⟩ := zero_section hi (hi.accepts (by omega)) (by omega) ht hz
  have fixed := (hs.restrict sub.dom).fixed hf
  obtain ⟨m,f,tr,fit,sep,cost⟩ := h.fix sub (by omega) fixed
  have := h.branch
  have := h.degrees h.left
  have := h.degrees h.right
  have := h.repeat_one
  obtain ⟨_,ho⟩ := h.paid fit (by omega) (by omega) (by omega)
  exact ⟨by omega,by omega,b,ρ,m,f,sub,h.lowerIH.clean_of_separates fit (by omega) (by omega)
    (by omega) sep,by omega,by omega,fixed,tr,ho,by omega,by omega⟩

end BranchRow

#print axioms RowPair.fix
#print axioms BranchRow.six

end KnuthNet
