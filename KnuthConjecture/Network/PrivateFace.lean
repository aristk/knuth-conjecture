import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.BottomCollapse

set_option autoImplicit false

/-! # Prices and supports of private AND operands -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

structure PaidDuo (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig)
    (g : Box) (i j : Nat) (r s : Row) (K : Rows) : Prop extends PaidFront σ n a q l where
  ends : Duo n g i j r s K

structure PrivateFace (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig)
    (g : Box) (i j : Nat) (r s : Row) (K : Rows) (t : Sig) (p : Nat) (b : Bool)
    (I J : Rows) : Prop extends PaidDuo σ n a q l g i j r s K where
  cut : AndFace σ n g i t p b
  rows : SupportRows n i I J

namespace PaidDuo
variable (h : PaidDuo σ n a q l g i j r s K)
include h

theorem swap : PaidDuo σ n a q l g j i s r K := ⟨h.toPaidFront,h.ends.swap⟩

theorem private_face : ∃ t p b I J, PrivateFace σ n a q l g i j r s K t p b I J := by
  obtain ⟨_,_,_,hf⟩ := h.face h.ends.gate h.ends.one
  obtain ⟨_,_,hs⟩ := h.opt.run.support h.ends.left.aux
  exact ⟨_,_,_,_,_,h,hf,hs⟩

theorem clear (ht : Sub σ τ) (hp : 10 < phi11 τ)
    (fi : Fixed τ.Dom (n.port i)) (fg : Fixed τ.Dom (n.port g.dst))
    (hm : M ⊆ n.X) (nd : M.Nodup)
    (hf : ∀ t ∈ M, t ∈ Duo.rest n i j K → Fixed τ.Dom (n.port t))
    (hw : ∀ t ∈ M, t ∈ K.flatten → t ∈ r) :
    ∃ m, Grant τ m l ∧ m.X = omitNames M n.X ∧ m.v = n.v ∧
      m.price + r.length + s.length + M.length +
        (M.map (Duo.rest n i j K).count).sum ≤ n.price + 2 := by
  have gr := h.grant.sub ht
  obtain ⟨m,run,hx,hv,fee⟩ := h.ends.clear gr.run h.basic (varies_large ht.inst hp) fi fg hm nd hf
    (fun a ha => h.ends.in_rows gr.run h.basic (h.opt.no_pair h.varies h.basic.normal) a ha
      (fun t e he => hw t e (List.mem_flatten.mpr ⟨_,ha,he⟩)))
  exact ⟨m,gr.keep run (fun _ e => (mem_omit.mp (hx ▸ e)).1)
    (by intro t _;rw [Net.port,hv]; rfl),hx,hv,fee⟩

theorem due (ht : Sub σ τ) (hp : 10 < phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (fi : Fixed τ.Dom (n.port i)) (fg : Fixed τ.Dom (n.port g.dst))
    (hm : M ⊆ n.X) (nd : M.Nodup)
    (hf : ∀ t ∈ M, t ∈ Duo.rest n i j K → Fixed τ.Dom (n.port t))
    (hw : ∀ t ∈ M, t ∈ K.flatten → t ∈ r) :
    (r.length : Int) + s.length + M.length + (M.map (Duo.rest n i j K).count).sum <
      bill σ τ + 2 := by
  obtain ⟨_,gr,_,_,fee⟩ := h.clear ht hp fi fg hm nd hf hw
  have := h.limit gr hp hd
  omega

end PaidDuo

namespace PrivateFace
variable (h : PrivateFace σ n a q l g i j r s K t p b I J)
include h

theorem inside : r ∈ I := by
  obtain ⟨w,hw,hm⟩ := List.mem_flatten.mp (h.rows.iso.mem h.rows.aux)
  exact (h.ends.left.only (h.rows.row hw) hm) ▸ hw

theorem out : j ∉ I.flatten := by
  intro hj
  have := h.rows.iso.two h.ends.right.aux hj h.ends.ne
  have hh := h.ends.right.single
  rw [h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append] at hh
  omega

theorem cheap {u : Row} (hr : u ∈ I) : saving n i u ≤ 3 := by
  apply Nat.le_of_not_gt
  intro hn
  have hc := h.cut.six h.toExtra h.rows hr hn b
  have hp := h.big
  have hd := h.cut.rank b
  unfold cost11 at hc
  have ht := h.grant.sub (h.cut.sub b)
  have he := h.ends.right
  have ready := ht.run.ready_pivot h.basic h.rows.aux
    (fun w hw jw iw => (separate_columns h.opt.run.lin h.rows.aux he.aux h.ends.ne
      h.ends.left.single he.single hw jw iw).elim) (h.cut.fixed b) he.aux he.single he.port
    h.ends.ne h.rows.perm h.rows.iso hr
  obtain ⟨m,run,hx,hv,fee⟩ := h.ends.gate.skip_private ht.run h.basic (varies_large ht.inst (by omega))
    h.ends.one h.ends.two h.ends.ne (h.cut.fixed b) h.cut.blocked he.port ready
  have := h.limit (ht.keep run hx (by intro t _;rw [Net.port,hv];rfl)) (by omega) (by omega)
  unfold saving at hn
  unfold bill at this
  omega

theorem four : rowWeight n r ≤ 4 := by
  have := h.rows.count h.basic h.inside
  have := h.ends.left.degree
  have := count_once (h.basic.normal.distinct _ h.ends.left.row) h.ends.left.mem
  have := h.cheap h.inside
  omega

theorem thin {u : Row} (hu : u ∈ I) (ne : u ≠ r) :
    u.length = 3 ∧ rowWeight n u = 3 ∧ i ∉ u := by
  have ni : i ∉ u := fun e => ne (h.ends.left.only (h.rows.row hu) e)
  have := List.count_eq_zero.mpr ni
  have := h.rows.count h.basic hu
  have := h.ends.left.degree
  have := h.cheap hu
  have := h.opt.run.wide _ (h.rows.row hu)
  unfold rowWeight at *
  exact ⟨by omega,by omega,ni⟩

theorem no_pair_aux (hy : y ∈ n.Y) (ne : i ≠ y) (yr : y ∈ r)
    (only : ∀ u ∈ r, u ≠ i → u ≠ y → u ∈ n.X) : False := by
  have hr := h.ends.left
  have ir := hr.mem
  let L := (r.erase i).erase y
  have hL : r.Perm (i::y::L) := (List.perm_cons_erase ir).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr yr)).cons i)
  have pe := List.perm_cons_erase h.inside
  have nd := (List.nodup_append.mp (h.rows.perm.nodup_iff.mp h.opt.run.lin.square.rows)).1
  have hs : SupportRows n y (I.erase r) (r::J) := by
    refine ⟨hy,h.rows.perm.trans ((pe.append_right J).trans List.perm_middle.symm),?_⟩
    intro z hz
    have zero : parityOver L z = false := by
      apply par_zero
      intro u hu
      obtain ⟨ne',hm⟩ := ((h.basic.normal.distinct _ hr.row).erase i).mem_erase_iff.mp hu
      obtain ⟨ne'',he⟩ := (h.basic.normal.distinct _ hr.row).mem_erase_iff.mp hm
      exact hz u (h.opt.run.lin.avoid (only _ he ne'' ne'))
    have eq := h.rows.iso z hz
    rw [par_perm pe.flatten,List.flatten_cons,par_append,par_perm hL] at eq
    change ((z i ^^ (z y ^^ parityOver L z)) ^^ parityOver (I.erase r).flatten z) = z i at eq
    rw [zero] at eq
    simp only [Bool.xor_false] at eq
    exact xor_residual eq
  have hd : 3 ≤ n.d y := by
    apply h.basic.normal.branch _ hy
    rw [h.rows.perm.flatten.count_eq,List.flatten_append,List.count_append]
    exact Nat.le_add_right_of_le (h.rows.iso.two hy (List.mem_flatten.mpr ⟨_,h.inside,yr⟩) ne)
  obtain ⟨u,hu,le⟩ := h.selected hs hd
  have := (h.thin (nd.mem_erase_iff.mp hu).2 (nd.mem_erase_iff.mp hu).1).2
  omega

#print axioms cheap
#print axioms no_pair_aux

end PrivateFace
end KnuthNet
