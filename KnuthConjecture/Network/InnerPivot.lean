import KnuthConjecture.Network.InnerFace

set_option autoImplicit false

/-! # Blocking an internal comparison through a different equation -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {u : Sig} {s : Row} {K : Rows} {M : List Nat} {x y : Nat}

namespace InnerFace
variable (h : InnerFace σ n a q l g i j r s K t p b I J)
include h

theorem pivot_away (hx : x ∈ n.X.erase q) :
    ∃ L, Lin n.X (Duo.names n i j) L (Duo.external n i j) ∧
      (∀ D, Holds D n.v n.R → Fixed D (n.port i) → Holds D n.v L) ∧
      L.length + 2 = n.R.length ∧ L.flatten.length + (s.length + 4) = n.R.flatten.length ∧
      (∀ a ∈ L, 2 ≤ (omitNames [x] a).length) ∧
      (Duo.rest n i j L).count x + s.count x = n.d x := by
  obtain ⟨w,hw,ne,xw⟩ := h.alternative hx
  obtain ⟨len,_,iw⟩ := h.thin hw ne
  have we := h.rows.row hw
  have jw : j ∉ w := fun e => h.out (List.mem_flatten.mpr ⟨_,hw,e⟩)
  have he := h.ends.right
  have ns : s ≠ w := fun e => jw (e ▸ he.mem)
  let A := (n.R.erase w).erase s
  have p1 := List.perm_cons_erase we
  have p2 : (n.R.erase w).Perm (s :: A) := List.perm_cons_erase ((List.mem_erase_of_ne ns).mpr he.row)
  have hp := p1.trans (p2.cons w)
  have ni := h.ends.right.separate h.opt.run h.rows.aux h.ends.left.single h.ends.ne.symm
  have xh := List.mem_of_mem_erase hx
  have xi := h.opt.run.lin.sep xh h.rows.aux
  have xj := h.opt.run.lin.sep xh he.aux
  have rs (a) (ha : a ∈ A) := hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  have hl := (Simplifies.refl h.opt.run.lin h.opt.run.holds).perm hp
  have sq := (h.rows.pivot h.opt.run hw).minor.perm p2
  obtain ⟨lin,_,_⟩ := hl.lin.direct (h.basic.normal.perm hp) h.rows.aux sq
  let L := A.map (fun v => without i v)
  have lin' : Lin n.X (n.Y.erase i) (without i s :: L) (without i n.P) := lin
  have nj : j ∉ L.flatten := by
    have hu := he.single
    rw [hp.flatten.count_eq,List.flatten_cons,List.flatten_cons,
      List.count_append,List.count_append] at hu
    have := List.count_pos_iff.mpr he.mem
    unfold L without
    rw [flat_filter_names]
    exact fun e => (List.count_eq_zero.mp (by omega : A.flatten.count j = 0)) (List.mem_filter.mp e).1
  have le : (Duo.external n i j).Sublist (without i n.P) := List.erase_sublist.filter _
  have sub := (lin'.fewer_ports le).1
  have je : j ∉ Duo.external n i j := fun e =>
    h.opt.run.lin.out he.aux (by
      rcases List.mem_append.mp ((h.ends.lin h.opt.run).ports _ e) with e | e
      · exact e
      exact ((h.opt.run.lin.square.cols.erase i).not_mem_erase e).elim)
  refine ⟨L,(sub.drop_private ((List.mem_erase_of_ne h.ends.ne.symm).mpr he.aux) nj je).1,
    fun D hD fi => (hD.subset rs).fix fi,?_,?_,?_,?_⟩
  · have := hp.length_eq
    simp only [L,List.length_cons,List.length_map] at this ⊢
    omega
  · have hi := h.ends.left.single
    rw [hp.flatten.count_eq,List.flatten_cons,List.flatten_cons,
      List.count_append,List.count_append,List.count_eq_zero.mpr iw,List.count_eq_zero.mpr ni] at hi
    have := hp.flatten.length_eq
    simp only [List.flatten_cons,List.length_append] at this
    unfold L without
    rw [flat_filter_names]
    have := filter_ne_len A.flatten i
    omega
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    have hw := h.opt.run.wide _ (rs v hv)
    by_cases iv : i ∈ v
    · have eq := h.ends.left.only (rs v hv) iv
      subst v
      have nv : x ∉ without i r := fun e => h.opt.run.lin.sep xh (h.inner (List.mem_filter.mp e).1) rfl
      have om : omitNames [x] (without i r) = without i r :=
        List.filter_eq_self.mpr fun t ht => by simp [show t ≠ x from fun e => nv (e ▸ ht)]
      rw [om]
      have hc := filter_ne_len r i
      rw [count_once (h.basic.normal.distinct _ h.ends.left.row) iv] at hc
      unfold without
      omega
    have eq : without i v = v := List.filter_eq_self.mpr fun t ht => by
      simp [show t ≠ i from fun e => iv (e ▸ ht)]
    rw [eq]
    exact (single_width h.basic x v (rs v hv)).1
  rw [Net.d,Net.L,List.count_append,List.count_append,hp.flatten.count_eq,List.flatten_cons,List.flatten_cons,
    List.count_append,List.count_append,List.count_eq_zero.mpr xw,h.ends.ports.count_eq,
    List.count_cons,List.count_cons]
  unfold L without
  rw [flat_filter_names,count_filter_keep (by simpa using xi)]
  simp only [ite_eq_right (by simp [xi.symm] : ¬(i == x) = true),
    ite_eq_right (by simp [xj.symm] : ¬(j == x) = true)]
  unfold Duo.external without
  omega

#print axioms pivot_away

theorem toll (hx : x ∈ n.X.erase q) (ht : Sub σ τ) (hd : τ.Fp.length < σ.Fp.length)
    (hp : 10 < phi11 τ) (fi : Fixed τ.Dom (n.port i)) (fg : Fixed τ.Dom (n.port g.dst)) :
    s.length + (2 : Int) < bill σ τ ∧
    (Fixed τ.Dom (n.port x) → (s.length : Int) + 3 + n.d x < bill σ τ + s.count x) := by
  obtain ⟨L,lin,hold,len,size,wide,cnt⟩ := h.pivot_away hx
  have gr := h.grant.sub ht
  have use (M : List Nat) (sub : M ⊆ n.X) (nd : M.Nodup)
      (fix : ∀ t ∈ M, Fixed τ.Dom (n.port t))
      (hw : ∀ a ∈ L, 2 ≤ (omitNames M a).length) :
      s.length + (2 : Int) + M.length + (M.map (Duo.rest n i j L).count).sum < bill σ τ := by
    obtain ⟨m,run,mx,mv,fee⟩ := h.ends.clear_aux lin (hold _ gr.run.holds fi) len size
      gr.run h.basic (varies_large ht.inst hp) fi fg sub nd (fun _ e _ => fix _ e) hw
    have := h.limit (gr.keep run (fun _ e => (mem_omit.mp (mx ▸ e)).1)
      (by intro u _;rw [Net.port,mv];rfl)) hp hd
    omega
  constructor
  · have := use [] (by simp) (by simp) (by simp) (fun u e =>
      by
        rw [show omitNames [] u = u from List.filter_eq_self.mpr (by simp)]
        exact Nat.le_trans (wide u e) (List.length_filter_le _ _))
    omega
  intro fx
  have := use [x] (by simp [List.mem_of_mem_erase hx]) (by simp) (by simpa) wide
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at this
  omega

theorem partner_short : s.length = 3 := by
  by_cases hs : s.length = 3
  · exact hs
  have len := h.widths
  have hr : s.length = 4 := by omega
  have big := h.big
  have hd := h.cut.rank b
  have sub := h.cut.sub b
  rcases h.prices with ⟨hc,_⟩ | ⟨hc,_⟩
  · obtain ⟨x,hx⟩ := h.has_input
    obtain ⟨hm,hh⟩ := places.mem.mp hx
    have ex : x ∈ n.X.erase q :=
      (List.mem_erase_of_ne (show x ≠ q from fun e => h.external (e ▸ h.rows.sub hm))).mpr hh
    have := (h.toll ex sub (by omega) (by unfold cost11 at hc;omega)
      (h.cut.fixed b) h.cut.blocked).1
    unfold bill at this
    unfold cost11 at hc
    omega
  obtain ⟨x,hx,u,pair,hz⟩ := h.read_pair (by omega) hc
  obtain ⟨hm,hn⟩ := (mem_cancel_iff h.inst h.cut.pivot).mp hz
  unfold cost11 at hc
  obtain ⟨τ,ht,_,fee,dim,hf⟩ := zero_section sub.inst (sub.inst.accepts (by omega))
    (by omega) hm hn
  have val := ((h.reads _ hx).2.restrict sub.dom).trans (same_of_col sub.inst
    (rep_colEq145 (sect145 σ t p b) (h.primary hx)).2)
  have fx := (val.restrict ht.dom).fixed hf
  have extra := (h.toll hx (sub_trans sub ht) (by omega) (by omega)
    ((h.cut.fixed b).restrict ht.dom) (h.cut.blocked.restrict ht.dom)).2 fx
  have more : s.count x < n.d x := by
    by_cases xs : x ∈ s
    · have eq := count_once (h.basic.normal.distinct _ h.ends.right.row) xs
      have := (h.degree hx).1
      by_cases e : n.d x = 1
      · have mem : x ∈ privateInputs n.X n.R n.P s :=
          privateInputs.mem.mpr ⟨xs,List.mem_of_mem_erase hx,e⟩
        obtain ⟨_,_,_,_,_,f⟩ := h.swap.private_face
        have := f.four
        unfold rowWeight at this
        have := List.length_pos_of_mem mem
        omega
      omega
    rw [List.count_eq_zero.mpr xs]
    exact (h.degree hx).1
  unfold bill at extra
  omega

#print axioms partner_short

end InnerFace
end KnuthNet
