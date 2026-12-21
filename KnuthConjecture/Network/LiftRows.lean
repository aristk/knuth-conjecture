import KnuthConjecture.Network.LiftControl

set_option autoImplicit false

/-! # Removing the two private rows after exchanging inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

structure LiftRows (σ τ : State145) (n : Net) (a : Nat → Nat) (m : Net) (d : Nat → Nat)
    (f : Wiring) (u i j : Nat) (x y : Bits) (g : Box) (e c : Nat)
    (ρ : State145) (W : List Nat) (H L : Program) (r s : Row) (K : Rows) : Prop
    extends LiftCore σ τ n a m d f u i j x y g e c ρ W H L where
  pack : Packed n
  rows : n.R.Perm (r::s::K)
  ir : i ∈ r
  js : j ∈ s
  ij : i ∉ s
  ji : j ∉ r
  tail : i ∉ K.flatten ∧ j ∉ K.flatten

theorem LiftCore.rows (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
    (pack : Packed n) : ∃ r s K, LiftRows σ τ n a m d f u i j x y g e c ρ W H L r s K := by
  obtain ⟨r,R,hp,hi,hu⟩ := split_single_column (h.once pack).1
  have nj := separate_columns (h.exchange pack) List.mem_cons_self
    (List.mem_cons_of_mem _ List.mem_cons_self) h.ne.symm (h.swap.once pack).1
    (h.once pack).1 (hp.mem_iff.mpr List.mem_cons_self) hi
  have ct := (h.swap.once pack).1
  rw [hp.flatten.count_eq,List.flatten_cons,List.count_append,List.count_eq_zero.mpr nj,
    Nat.zero_add] at ct
  obtain ⟨s,K,hq,hj,hv⟩ := split_single_column ct
  rw [hq.flatten.mem_iff,List.flatten_cons,List.mem_append,not_or] at hu
  exact ⟨_,_,_,h,pack,hp.trans (hq.cons _),hi,hj,hu.1,nj,hu.2,hv⟩

def Net.exchanged (n : Net) (i j e c : Nat) (g : Box) (H : Program) (K : Rows) : Net :=
  {n with X := g.dst::c::e::(n.X.erase i).erase j, Y := (n.Y.erase e).erase c, R := K, G := H}

variable {s : Row} {K : Rows}

namespace LiftRows
variable (h : LiftRows σ τ n a m d f u i j x y g e c ρ W H L r s K)
include h

local notation "N" => n.exchanged i j e c g H K

theorem swap : LiftRows σ τ n a m d f u j i y x g c e ρ W H L s r K :=
  ⟨h.toLiftCore.swap,h.pack,h.rows.trans (List.Perm.swap _ _ _),h.js,h.ir,h.ji,h.ij,h.tail.symm⟩

theorem subK : K ⊆ n.R :=
  fun _ hl => h.rows.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))

theorem row : r ∈ n.R := h.rows.mem_iff.mpr List.mem_cons_self

theorem lin : Lin (c::e::(n.X.erase i).erase j) ((n.Y.erase e).erase c) K [] := by
  have hs := h.exchange h.pack
  have h' : Lin (c::e::(n.X.erase i).erase j) (j::i::(n.Y.erase e).erase c) (r::s::K) [] :=
    ⟨hs.names,fun _ e => hs.rows _ (h.rows.flatten.mem_iff.mpr e),hs.ports,hs.square.perm h.rows⟩
  have h₁ := (h'.drop_private (q := i) (List.mem_cons_of_mem _ List.mem_cons_self)
    (by simp [h.ij,h.tail.1]) (by simp)).1
  rw [List.erase_cons_tail (by simp [h.ne.symm]),List.erase_cons_head] at h₁
  simpa only [List.erase_cons_head] using
    (h₁.drop_private (q := j) List.mem_cons_self h.tail.2 (by simp)).1

theorem names (l) : l ∈ (N).U ↔ l = g.dst ∨ (l ∈ n.U ∧ l ≠ i ∧ l ≠ j) := by
  have hx := h.fit.run.lin.inputs
  have hy := h.fit.run.lin.square.cols
  have vi : l ∈ n.Y → l ≠ i := fun hv eq => h.fit.run.lin.out hv (eq.symm ▸ h.input)
  have vj : l ∈ n.Y → l ≠ j := fun hv eq => h.fit.run.lin.out hv (eq.symm ▸ h.swap.input)
  have he := h.auxiliary h.pack
  have hc := h.swap.auxiliary h.pack
  simp only [Net.exchanged,Net.U,List.cons_append,List.mem_cons,List.mem_append,
    (hx.erase i).mem_erase_iff,hx.mem_erase_iff,(hy.erase e).mem_erase_iff,hy.mem_erase_iff]
  grind

theorem exchanged_run : Runs ρ.Dom (target ρ) N := by
  have sub (l) (hl : l ∈ (N).U) : l ∈ g.dst::n.U :=
    List.mem_cons.mpr (((h.names _).mp hl).imp_right And.left)
  have fresh : g.dst ∉ (c :: e :: (n.X.erase i).erase j) ++ (n.Y.erase e).erase c := by
    intro hh
    simp only [List.cons_append,List.mem_cons,List.mem_append] at hh
    apply h.fresh
    rcases hh with eq | eq | hm | hm
    · exact List.mem_append_right _ (eq.symm ▸ h.swap.auxiliary h.pack)
    · exact List.mem_append_right _ (eq.symm ▸ h.auxiliary h.pack)
    · exact List.mem_append_left _ (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
    exact List.mem_append_right _ (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
  have hr := h.fit.run.restrict h.equal.sub
  refine ⟨⟨List.nodup_cons.mpr ⟨fresh,h.lin.names⟩,fun _ hl =>
    List.mem_cons_of_mem _ (h.lin.rows _ hl),fun _ hl => (mem_ports.mp hl).2,h.lin.square⟩,
    hr.holds.subset h.subK,fun _ hl => hr.wide _ (h.subK hl),
    h.core.change ?_ (fun _ hl => h.core.sep (sub _ hl)),
    fun _ e => hr.sound _ (h.subH e),(Same.of_eq h.equal.answer).trans hr.result⟩
  intro l hl hu
  apply (h.names _).mpr
  exact (List.mem_cons.mp hu).imp_right (fun he =>
    ⟨he,fun eq => h.gone (eq ▸ hl),fun eq => h.swap.gone (eq ▸ hl)⟩)

end LiftRows
end KnuthNet
