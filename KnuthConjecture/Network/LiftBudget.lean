import KnuthConjecture.Network.LiftSample

set_option autoImplicit false

/-! # The equality budget for a lifted triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

theorem left_out (hq : q ∈ n.X) (qi : q ≠ i) (qj : q ≠ j) : a q ∈ ρ.Re := by
  rw [h.equal.real]
  have hm := h.group.mem_iff.mp (h.read_real (List.mem_map_of_mem hq))
  simp only [List.mem_cons] at hm
  exact ((hm.resolve_left (fun e => h.unread (List.mem_map.mpr ⟨_,hq,e⟩))).resolve_left
    (fun e => qi (h.reads.injective h.opt h.nonzero hq h.input e))).resolve_left
      (fun e => qj (h.reads.injective h.opt h.nonzero hq h.swap.input e))

theorem due (hr : Runs ρ.Dom (target ρ) k) (hg : k.G = H) (ho : k.o = n.o)
    (hx : [g.dst,l₁,l₂] ⊆ k.X) (hn : [g.dst,l₁,l₂].Nodup)
    (hf : ∀ l ∈ [g.dst,l₁,l₂], Fixed ρ.Dom (k.port l))
    (hw : ∀ r ∈ k.R, 2 ≤ (omitNames [g.dst,l₁,l₂] r).length)
    (hs : ∀ l ∈ k.X, l ∉ [g.dst,l₁,l₂] → l ∈ n.X ∧ l ≠ i ∧ l ≠ j ∧
      ∀ z, ρ.Dom z → k.v z l = n.v z l) :
    ∃ b, Fit ρ b ∧ b.price + 3 + k.d g.dst + k.d l₁ + k.d l₂ ≤ k.price := by
  have large := h.large_after
  obtain ⟨m,f,tr⟩ := hr.trace_inputs (by rw [hg,ho]; exact h.live)
    (nonconstant h.equal.clean (by omega)) hx hn hf hw
  have ha : Reads ρ m a := by
    intro l hl
    rw [tr.inputs] at hl
    obtain ⟨hl,ne⟩ := mem_omit.mp hl
    obtain ⟨hm,ei,ej,eq⟩ := hs _ hl ne
    rw [Net.port,tr.val]
    exact ⟨h.equal.clean.normal.realSub _ (h.left_out hm ei ej),
      (Same.of_eq eq).trans ((h.reads _ hm).2.restrict h.equal.sub)⟩
  have fee := tr.price
  simp only [List.map_cons,List.map_nil,List.length_cons,List.length_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero] at fee
  exact ⟨_,ha.fit (inst11_of_inst37 h.equal.clean) tr.run,by omega⟩

theorem afterwards :
    ∃ k, Fit ρ k ∧ k.price + 3 + (refs H n.o).count g.dst +
      n.R.flatten.count i + n.R.flatten.count j + L.length ≤ n.price := by
  obtain ⟨v,run,fix,old⟩ := h.feed
  have eg : g.dst ≠ i := fun e => h.fresh (List.mem_append_left _ (e.symm ▸ h.input))
  have ej : g.dst ≠ j := fun e => h.fresh (List.mem_append_left _ (e.symm ▸ h.swap.input))
  have inx : [g.dst,i,j] ⊆ (n.fed g H v).X := by simp [Net.fed,h.input,h.swap.input]
  obtain ⟨k,fit,fee⟩ := h.due run rfl rfl inx (by simp [eg,ej,h.ne]) fix
    (fun _ hr => h.new_width h.outside h.ne (Same.of_eq (fun _ _ => rfl)) hr) (by
      intro q hq hn
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      have hh := (List.mem_cons.mp hq).resolve_left hn.1
      exact ⟨hh,hn.2.1,hn.2.2,old _ hh hn.2.1 hn.2.2⟩)
  have deg (q) (hq : q ∈ [g.dst,i,j]) :=
    (n.fed g H v).degree (List.mem_append_left _ (inx hq))
  rw [deg g.dst (by simp),deg i (by simp),deg j (by simp)] at fee
  simp only [Net.fed,Net.price,Net.gates,List.length_cons,List.count_eq_zero.mpr h.outside,
    List.count_eq_zero.mpr h.gone,List.count_eq_zero.mpr h.swap.gone] at fee
  refine ⟨_,fit,?_⟩
  simp only [Net.price,Net.gates,h.perm.length_eq,List.length_cons,List.length_append]
  omega

theorem budget : n.d i = 1 ∧ n.d j = 1 ∧ (refs H n.o).count g.dst = 1 ∧
    (arguments L).count i + (arguments L).count j = L.length ∧ Balanced ρ := by
  obtain ⟨k,fit,fee⟩ := h.afterwards
  have high := h.large_after
  have := h.equal.rank
  have := h.price
  have := h.equal.price
  have := h.lowerIH.large fit (by omega) (by omega)
  have := h.lost_le (K := L) (fun _ e => e)
  have := (h.degrees h.input).1
  have := (h.degrees h.swap.input).1
  have := h.degree
  have := h.swap.degree
  have := List.count_pos_iff.mpr h.seen
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  obtain ⟨m,d,he,_⟩ := h.lowerIH.equality h.rankIH h.equal.clean (by omega) high fit (by omega)
  apply (h.below.balance _ h.equal.clean (by omega) _ _ he).balanced h.equal.clean
  have view : View σ ρ W := ⟨fun _ e => h.group.mem_iff.mpr (by simp [e]),
    fun _ e => h.equal.real ▸ e,by simp [h.equal.signs],h.equal.sub,h.equal.extend⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,hr⟩ := exists_triple h.equal.clean no
  exact ((view.relation (fun _ e => h.equal.real ▸ hr.real _ e)).mp hr).not_free h.free

end LiftCore
end KnuthNet
