import KnuthConjecture.Network.RepeatPaths

set_option autoImplicit false

/-! # Short equations after fixing one input -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {D : Domain} {s : Sig} {L R : Row}

namespace InputTrace
variable (h : InputTrace D s n m [q] f)
include h

theorem pair_of_width
    (width : ∀ L ∈ n.R, (omitNames [q] L).length = 2 → L.length = 3 ∧ q ∈ L) (hp : NoPair n.R) (hx : x ∈ n.U)
    (hy : f x = some y) (hn : x ≠ y) : ∃ L ∈ n.R, L.Perm [q,x,y] := by
  have ne : x ≠ q := by
    intro e
    have := (h.marks x hx).mpr (by simp [e])
    rw [this] at hy
    contradiction
  obtain ⟨z,hz,he⟩ := h.reduction
  rw [he _ hx (by simp [ne])] at hy
  have eq := Option.some.inj hy
  have enter : ∃ L ∈ n.R, (omitNames [q] L).length = 2 ∧ x ∈ L := by
    apply Classical.byContradiction
    intro no
    apply hn
    rw [← eq]
    apply hz.closed (fun t => x = t) _ _ rfl
    intro l hl hl' i hi ex j _
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    exact (no ⟨_,hr,hl',ex.symm ▸ (mem_omit.mp hi).1⟩).elim
  obtain ⟨L,hl,hl',xl⟩ := enter
  obtain ⟨len,ql⟩ := width _ hl hl'
  have member : z x ∈ omitNames [q] L := by
    refine hz.closed (fun i => i ∈ omitNames [q] L) ?_ _ (mem_omit.mpr ⟨xl,by simp [ne]⟩)
    intro l hm ht i hi ie j hj
    obtain ⟨R,hr,rfl⟩ := List.mem_map.mp hm
    have qr := (width _ hr ht).2
    have e : L = R := Classical.byContradiction fun e =>
      (mem_omit.mp hi).2 (List.mem_singleton.mpr (hp L hl R hr e q ql qr i
        (mem_omit.mp ie).1 (mem_omit.mp hi).1).symm)
    exact e.symm ▸ hj
  rw [eq] at member
  obtain ⟨yl,ny⟩ := mem_omit.mp member
  have nd : [q,x,y].Nodup := by simp [Ne.symm ne,Ne.symm (show y ≠ q by simpa using ny),hn]
  exact ⟨L,hl,(perm_of_nodup_subset145 _ L nd (by simp [ql,xl,yl]) (by simp [len])).symm⟩

theorem pair_orig (hb : Basic n) (hp : NoPair n.R) (hx : x ∈ n.U)
    (hy : f x = some y) (hn : x ≠ y) : ∃ L ∈ n.R, L.Perm [q,x,y] :=
  h.pair_of_width (fun L hl => (single_width hb q L hl).2) hp hx hy hn

theorem on_pair_of_nodup (run : Lin n.X n.Y n.R n.P) (nd : L.Nodup) (hl : L ∈ n.R)
    (he : L.Perm [q,x,y]) (hy : y ∈ m.X) : f x = some y := by
  obtain ⟨z,hz,eq⟩ := h.reduction
  have ix : x ∈ L := he.mem_iff.mpr (by simp)
  have iy : y ∈ L := he.mem_iff.mpr (by simp)
  have eu : x ∈ n.U := run.rows _ (by exact List.mem_flatten.mpr ⟨_,hl,ix⟩)
  have nodup := nd
  have nd := he.nodup_iff.mp nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,and_true,not_false_eq_true] at nd
  have hx : x ∉ [q] := by simp [Ne.symm nd.1.1]
  have hy' : y ∉ [q] := by simp [Ne.symm nd.1.2]
  have yold : y ∈ n.X := (mem_omit.mp (h.inputs ▸ hy)).1
  have width : (omitNames [q] L).length = 2 := by
    have hh := length_omit [q] L (by simp)
    simp [he.length_eq,nodup.count,show q ∈ L from he.mem_iff.mpr (by simp)] at hh
    omega
  have co := hz.collapsed _ (List.mem_map_of_mem (f := omitNames [q]) hl) width
    _ (mem_omit.mpr ⟨ix,hx⟩) _ (mem_omit.mpr ⟨iy,hy'⟩)
  rw [eq _ eu hx,co,← eq _ (List.mem_append_left _ yold) hy',h.identity _ hy]

theorem on_pair (run : Lin n.X n.Y n.R n.P) (hb : Basic n) (hl : L ∈ n.R)
    (he : L.Perm [q,x,y]) (hy : y ∈ m.X) : f x = some y :=
  h.on_pair_of_nodup run (hb.normal.distinct _ hl) hl he hy

end InputTrace
end KnuthNet
